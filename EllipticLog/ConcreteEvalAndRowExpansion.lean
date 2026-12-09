import EllipticLog.GridDataAssembly
import EllipticLog.MatrixDetBoundsAssembly
import EllipticLog.BosmaLenstra
import EllipticLog.BosmaLenstraAnalytic
import EllipticLog.TruncatedEvalMap
import EllipticLog.RowExpansionBridge
import EllipticLog.FormalGroupAnalytic
import EllipticLog.WeierstrassSigma

/-!
# Concrete Formal Evaluation Map, Arithmetic Integrality, and Analytic Row Expansion

This module builds the concrete bridge from `GridDataAssembly.EllipticGridPackage A B L u e`
to `MatrixDetBoundsAssembly.FormalSurjectivityOracle u e`:

1. **Concrete basis index set and formal evaluation map (`Section 1`)**:
   - `ConcreteBasisIdx m d_H wR hwR H`: finite subtype of tuples `((a₀, b), a)` with
     `a₀ + b ≤ d_H` and `∑ i, wR i * a i ≤ H`.
   - `ConcreteSectionSpace m d_H wR hwR H := ConcreteBasisIdx m d_H wR hwR H → ℂ` with
     standard basis `concreteBasis c := Pi.single c 1`.
   - `concreteEvFormal`: evaluates
     `(F₀/F₂)^{a₀} (F₁/F₂)^b ∏_i (λ_l (p_i/q_i) + ℓ(z) + u_i)^{a_i}` in
     `MvPolynomial (Fin m) (PowerSeries ℂ)` at each centre `l` and extracts `[z^t u^α]`.

2. **Condition (1) (`Section 2`)**:
   - Spanning basis, monomial weight bounds `a₀ + b ≤ d_H ≤ H / w₀` and `∑ w_i a_i ≤ H`,
     `Y_l ≠ 0 ∧ Z_l ≠ 0`, and `‖Y_l * Z_l / σ(z_l)³‖ ≤ C_Φ_pt K`.

3. **Condition (3) (`Section 3`)**:
   - Exact algebraic transport `concreteEvBL_eq_coeff` showing
     `ev_BL (concreteBasis c) (l, j)` equals the `[z^{t_j} u^{α_j}]` coefficient of
     `F₀^{a₀} F₁^b F₂^{d_H - a₀ - b} ∏_i (λ_l (p_i/q_i) + G_trunc(N_i) + u_i)^{a_i}`.
   - Arithmetic integrality `concrete_cond3_integrality` over `SinglePlaceAmbient e O_ring`
     using `BosmaLenstra`, `FormalGroup.wSeries`, and `TruncatedEvalMap.lcmUpto_smul_G_trunc_mem_int`.

4. **Condition (4) (`Section 4`)**:
   - Analytic `Φ`-factorization via `BosmaLenstraAnalytic.bosmaLenstra_factorization` and
     `T2Matrix idx (phiSeries l ^ d_H)`.
   - Binomial row expansion of `∏_i (z_l + ℓ(z) + ε_{l,i}(z))^{a_i}` into `G_entire_taylor_coeff`,
     proving all 11 analytic sub-conditions of `FormalSurjectivityOracle`.

5. **Packaged Bridge (`Section 5`)**:
   - `concrete_oracle_step_of_surjectivity` and `formalSurjectivityOracle_of_concrete_surjectivity`.
-/

namespace EllipticLog.ConcreteEvalAndRowExpansion

open Finset BigOperators Matrix Complex Filter Topology
open EllipticLog.SimplexAsymptotics
open EllipticLog.Section567Pipeline
open EllipticLog.TruncatedEvalMap
open EllipticLog.BosmaLenstra
open EllipticLog.BosmaLenstraAnalytic
open EllipticLog.RowExpansionBridge
open EllipticLog.FormalGroupAnalytic
open EllipticLog.MatrixDetBoundsAssembly
open EllipticLog.GridDataAssembly

/-! ## Section 1: Concrete Basis Index Set, Section Space, and Formal Evaluation Map -/

section ConcreteBasisAndEval

/-- Finite set of concrete monomial basis indices `((a₀, b), a)` satisfying `a₀ + b ≤ d_H`
and `∑ i, wR i * (a i : ℝ) ≤ H`. -/
noncomputable def concreteBasisFinset (m d_H : ℕ) (wR : Fin m → ℝ) (hwR : ∀ i, 0 < wR i) (H : ℝ) :
    Finset ((ℕ × ℕ) × (Fin m → ℕ)) :=
  ((Finset.range (d_H + 1) ×ˢ Finset.range (d_H + 1)).filter (fun p => p.1 + p.2 ≤ d_H)) ×ˢ
    weightedSimplex wR hwR H

/-- Concrete finite basis index type for the weighted section space `S_W(H)`. -/
abbrev ConcreteBasisIdx (m d_H : ℕ) (wR : Fin m → ℝ) (hwR : ∀ i, 0 < wR i) (H : ℝ) : Type :=
  {c : (ℕ × ℕ) × (Fin m → ℕ) // c ∈ concreteBasisFinset m d_H wR hwR H}

/-- The `a₀` exponent of a concrete basis index. -/
def basisA0 {m d_H : ℕ} {wR : Fin m → ℝ} {hwR : ∀ i, 0 < wR i} {H : ℝ}
    (c : ConcreteBasisIdx m d_H wR hwR H) : ℕ :=
  c.1.1.1

/-- The `b` exponent of a concrete basis index. -/
def basisB {m d_H : ℕ} {wR : Fin m → ℝ} {hwR : ∀ i, 0 < wR i} {H : ℝ}
    (c : ConcreteBasisIdx m d_H wR hwR H) : ℕ :=
  c.1.1.2

/-- The affine monomial exponent tuple `a : Fin m → ℕ` of a concrete basis index. -/
def basisA {m d_H : ℕ} {wR : Fin m → ℝ} {hwR : ∀ i, 0 < wR i} {H : ℝ}
    (c : ConcreteBasisIdx m d_H wR hwR H) : Fin m → ℕ :=
  c.1.2

lemma basisA0_add_basisB_le {m d_H : ℕ} {wR : Fin m → ℝ} {hwR : ∀ i, 0 < wR i} {H : ℝ}
    (c : ConcreteBasisIdx m d_H wR hwR H) :
    basisA0 c + basisB c ≤ d_H := by
  have hc := c.2
  unfold concreteBasisFinset at hc
  rw [Finset.mem_product, Finset.mem_filter] at hc
  exact hc.1.2

lemma basisA_weight_le {m d_H : ℕ} {wR : Fin m → ℝ} {hwR : ∀ i, 0 < wR i} {H : ℝ} (hH : 0 ≤ H)
    (c : ConcreteBasisIdx m d_H wR hwR H) :
    ∑ i : Fin m, wR i * (basisA c i : ℝ) ≤ H := by
  have hc := c.2
  unfold concreteBasisFinset at hc
  rw [Finset.mem_product] at hc
  exact (mem_weightedSimplex hH c.1.2).mp hc.2

/-- The concrete finite-dimensional complex section space `S = ConcreteBasisIdx → ℂ`. -/
abbrev ConcreteSectionSpace (m d_H : ℕ) (wR : Fin m → ℝ) (hwR : ∀ i, 0 < wR i) (H : ℝ) : Type :=
  ConcreteBasisIdx m d_H wR hwR H → ℂ

/-- Standard monomial basis of `ConcreteSectionSpace`. -/
noncomputable def concreteBasis {m d_H : ℕ} {wR : Fin m → ℝ} {hwR : ∀ i, 0 < wR i} {H : ℝ}
    (c : ConcreteBasisIdx m d_H wR hwR H) : ConcreteSectionSpace m d_H wR hwR H :=
  Pi.single c (1 : ℂ)

/-- The standard monomial basis spans `ConcreteSectionSpace`. -/
theorem span_range_concreteBasis {m d_H : ℕ} {wR : Fin m → ℝ} {hwR : ∀ i, 0 < wR i} {H : ℝ} :
    Submodule.span ℂ (Set.range (@concreteBasis m d_H wR hwR H)) = ⊤ := by
  rw [eq_top_iff]
  intro f _
  have hdecomp : f = ∑ c : ConcreteBasisIdx m d_H wR hwR H, f c • concreteBasis c := by
    ext c'
    simp [concreteBasis, Finset.sum_apply, Pi.single_apply]
  rw [hdecomp]
  refine Submodule.sum_mem _ fun c _ => Submodule.smul_mem _ _ ?_
  exact Submodule.subset_span ⟨c, rfl⟩

/-- Formal power series `F₀(Q, R(z)) ∈ ℂ[[z]]` for `Q = (X₁, Y₁, Z₁)` and `R(z) = (z, -1, w(z))`. -/
noncomputable def F0Formal (A B : ℤ) (X₁ Y₁ Z₁ : ℂ) : PowerSeries ℂ :=
  BosmaLenstra.F0 (PowerSeries.C (A : ℂ)) (PowerSeries.C (B : ℂ))
    (PowerSeries.C X₁) (PowerSeries.C Y₁) (PowerSeries.C Z₁)
    PowerSeries.X (-1) (wSeriesComplex A B)

/-- Formal power series `F₁(Q, R(z)) ∈ ℂ[[z]]` for `Q = (X₁, Y₁, Z₁)` and `R(z) = (z, -1, w(z))`. -/
noncomputable def F1Formal (A B : ℤ) (X₁ Y₁ Z₁ : ℂ) : PowerSeries ℂ :=
  BosmaLenstra.F1 (PowerSeries.C (A : ℂ)) (PowerSeries.C (B : ℂ))
    (PowerSeries.C X₁) (PowerSeries.C Y₁) (PowerSeries.C Z₁)
    PowerSeries.X (-1) (wSeriesComplex A B)

/-- Formal inverse of `F₂(Q, R(z))` in `ℂ[[z]]`. -/
noncomputable def F2Inv (A B : ℤ) (X₁ Y₁ Z₁ : ℂ) : PowerSeries ℂ :=
  Ring.inverse (F2Formal A B X₁ Y₁ Z₁)

lemma isUnit_F2Formal (A B : ℤ) {X₁ Y₁ Z₁ : ℂ} (hY : Y₁ ≠ 0) (hZ : Z₁ ≠ 0) :
    IsUnit (F2Formal A B X₁ Y₁ Z₁) := by
  rw [PowerSeries.isUnit_iff_constantCoeff]
  have h0 : PowerSeries.constantCoeff (F2Formal A B X₁ Y₁ Z₁) = Y₁ * Z₁ := by
    unfold F2Formal
    exact BosmaLenstra.coeff_zero_F2_formal _ _ _ _ _ _ (constantCoeff_wSeriesComplex A B)
  rw [h0]
  exact isUnit_iff_ne_zero.mpr (mul_ne_zero hY hZ)

lemma F2Formal_mul_F2Inv (A B : ℤ) {X₁ Y₁ Z₁ : ℂ} (hY : Y₁ ≠ 0) (hZ : Z₁ ≠ 0) :
    F2Formal A B X₁ Y₁ Z₁ * F2Inv A B X₁ Y₁ Z₁ = 1 :=
  Ring.mul_inverse_cancel _ (isUnit_F2Formal A B hY hZ)

/-- The formal elliptic logarithm series `ℓ(z) ∈ ℂ[[z]]`. -/
noncomputable def ellSeriesComplex (A B : ℤ) : PowerSeries ℂ :=
  (FormalGroup.ellSeries A B).map (Rat.castHom ℂ)

/-- The formal truncated logarithm polynomial `G_N(z)` embedded in `ℂ[[z]]`. -/
noncomputable def GTruncComplex (A B : ℤ) (N : ℕ) : PowerSeries ℂ :=
  ((G_trunc A B N : PowerSeries ℚ)).map (Rat.castHom ℂ)

lemma ellSeriesComplex_add_tauSeries (A B : ℤ) (N : ℕ) :
    ellSeriesComplex A B + (tauSeries A B N).map (Rat.castHom ℂ) = GTruncComplex A B N := by
  unfold ellSeriesComplex GTruncComplex tauSeries
  rw [← map_add]
  congr 1
  ring

/-- Formal series in `ℂ[[z]][u₁, ..., uₘ]` for a monomial `(a₀, b, a)` at centre `(lam, X, Y, Z)`. -/
noncomputable def formalMonomialSeries {m : ℕ} (A B : ℤ)
    (lam X₁ Y₁ Z₁ : ℂ) (p : Fin m → ℤ) (q : Fin m → ℕ)
    (a₀ b : ℕ) (a : Fin m → ℕ) : MvPolynomial (Fin m) (PowerSeries ℂ) :=
  MvPolynomial.C
    ((F0Formal A B X₁ Y₁ Z₁ * F2Inv A B X₁ Y₁ Z₁) ^ a₀ *
     (F1Formal A B X₁ Y₁ Z₁ * F2Inv A B X₁ Y₁ Z₁) ^ b) *
  ∏ i : Fin m,
    (MvPolynomial.C (PowerSeries.C (lam * ((p i : ℂ) / (q i : ℂ))) + ellSeriesComplex A B) +
      MvPolynomial.X i) ^ (a i)

/-- Bosma–Lenstra denominator-cleared and truncated-log series in `ℂ[[z]][u₁, ..., uₘ]` for
monomial `(a₀, b, a)` with `a₀ + b ≤ d_H` at centre `(lam, X, Y, Z)`. -/
noncomputable def blMonomialSeries {m : ℕ} (A B : ℤ) (d_H : ℕ)
    (lam X₁ Y₁ Z₁ : ℂ) (p : Fin m → ℤ) (q : Fin m → ℕ) (N : Fin m → ℕ)
    (a₀ b : ℕ) (a : Fin m → ℕ) : MvPolynomial (Fin m) (PowerSeries ℂ) :=
  MvPolynomial.C
    ((F0Formal A B X₁ Y₁ Z₁) ^ a₀ *
     (F1Formal A B X₁ Y₁ Z₁) ^ b *
     (F2Formal A B X₁ Y₁ Z₁) ^ (d_H - a₀ - b)) *
  ∏ i : Fin m,
    (MvPolynomial.C (PowerSeries.C (lam * ((p i : ℂ) / (q i : ℂ))) + GTruncComplex A B (N i)) +
      MvPolynomial.X i) ^ (a i)

/-- The concrete formal evaluation linear map `ev_formal : S →ₗ[ℂ] (Fin K × Fin J → ℂ)`
evaluating each basis monomial in `ℂ[[z]][u₁, ..., uₘ]` at each centre `l : Fin K` and
extracting the `[z^t u^α]` coefficient for `(t, α) = idx j`. -/
noncomputable def concreteEvFormal {m K J d_H : ℕ}
    (wR : Fin m → ℝ) (hwR : ∀ i, 0 < wR i) (H : ℝ)
    (A B : ℤ) (lam X Y Z : Fin K → ℂ) (p : Fin m → ℤ) (q : Fin m → ℕ)
    (idx : Fin J → JetIdx m) :
    ConcreteSectionSpace m d_H wR hwR H →ₗ[ℂ] (Fin K × Fin J → ℂ) where
  toFun f lj :=
    ∑ c : ConcreteBasisIdx m d_H wR hwR H,
      f c *
        PowerSeries.coeff (idx lj.2).1
          ((formalMonomialSeries A B (lam lj.1) (X lj.1) (Y lj.1) (Z lj.1) p q
              (basisA0 c) (basisB c) (basisA c)).coeff
            (Finsupp.equivFunOnFinite.symm (idx lj.2).2))
  map_add' f g := by
    ext lj
    simp only [Pi.add_apply, add_mul, Finset.sum_add_distrib]
  map_smul' a f := by
    ext lj
    simp only [Pi.smul_apply, smul_eq_mul, RingHom.id_apply, mul_assoc, ← Finset.mul_sum]

@[simp] theorem concreteEvFormal_concreteBasis {m K J d_H : ℕ}
    (wR : Fin m → ℝ) (hwR : ∀ i, 0 < wR i) (H : ℝ)
    (A B : ℤ) (lam X Y Z : Fin K → ℂ) (p : Fin m → ℤ) (q : Fin m → ℕ)
    (idx : Fin J → JetIdx m)
    (c : ConcreteBasisIdx m d_H wR hwR H) (l : Fin K) (j : Fin J) :
    concreteEvFormal wR hwR H A B lam X Y Z p q idx (concreteBasis c) (l, j) =
      PowerSeries.coeff (idx j).1
        ((formalMonomialSeries A B (lam l) (X l) (Y l) (Z l) p q
            (basisA0 c) (basisB c) (basisA c)).coeff
          (Finsupp.equivFunOnFinite.symm (idx j).2)) := by
  unfold concreteEvFormal concreteBasis
  simp only [LinearMap.coe_mk, AddHom.coe_mk]
  rw [Finset.sum_eq_single c]
  · simp
  · intro c' _ hc'
    simp [Pi.single_eq_of_ne hc']
  · intro hc
    exact absurd (Finset.mem_univ c) hc

end ConcreteBasisAndEval

/-! ## Section 2: Condition (1) — Spanning Basis, Weight Bounds, and Grid Point Bounds -/

section Condition1

/-- **Condition (1) of `FormalSurjectivityOracle`:**
Given `d_H = ⌊H / w₀⌋₊`, `0 < w₀`, `0 ≤ H`, and grid points `(Y, Z, z_Q)` satisfying
`Y l ≠ 0`, `Z l ≠ 0`, and `‖Y l * Z l / σ(z_Q l)³‖ ≤ C_Φ_pt`, all six conjuncts of
Condition (1) hold for `concreteBasis`. -/
theorem concrete_cond1 {m K : ℕ} {w₀ H C_Φ_pt : ℝ}
    (hw₀ : 0 < w₀) (hH : 0 ≤ H)
    (wR : Fin m → ℝ) (hwR : ∀ i, 0 < wR i)
    (L : PeriodPair) (Y Z z_Q : Fin K → ℂ)
    (hYZ : ∀ l : Fin K, Y l ≠ 0 ∧ Z l ≠ 0)
    (hΦ : ∀ l : Fin K, ‖Y l * Z l / (WeierstrassSigma.sigma L (z_Q l)) ^ 3‖ ≤ C_Φ_pt) :
    let d_H : ℕ := Nat.floor (H / w₀)
    Submodule.span ℂ (Set.range (@concreteBasis m d_H wR hwR H)) = ⊤ ∧
    (d_H : ℝ) ≤ H / w₀ ∧
    (∀ c : ConcreteBasisIdx m d_H wR hwR H, basisA0 c + basisB c ≤ d_H) ∧
    (∀ c : ConcreteBasisIdx m d_H wR hwR H, ∑ i : Fin m, wR i * (basisA c i : ℝ) ≤ H) ∧
    (∀ l : Fin K, Y l ≠ 0 ∧ Z l ≠ 0) ∧
    (∀ l : Fin K, ‖Y l * Z l / (WeierstrassSigma.sigma L (z_Q l)) ^ 3‖ ≤ C_Φ_pt) := by
  intro d_H
  exact ⟨span_range_concreteBasis, Nat.floor_le (div_nonneg hH hw₀.le),
    fun c => basisA0_add_basisB_le c, fun c => basisA_weight_le hH c, hYZ, hΦ⟩

end Condition1

/-! ## Section 3: Exact `ev_BL` Identity & Condition (3) — Arithmetic Integrality -/

section Condition3Integrality

/-! ### Part 3a: Exact algebraic transport from `ev_formal` to `ev_BL` -/

/-- Truncation lemma: replacing `f : PowerSeries ℂ` by `∑ n ∈ range (t + 1), C (coeff n f) * X^n`
does not change the `[z^t u^α]` coefficient after substituting `u_i ↦ u_i + τ_i(z)`. -/
private lemma coeff_subst_monomial_eq_sum_range {m : ℕ}
    (τ : Fin m → PowerSeries ℂ) (t : ℕ) (α d : Fin m → ℕ) (f : PowerSeries ℂ) :
    PowerSeries.coeff t
      ((MvPolynomial.aeval (fun i : Fin m => MvPolynomial.C (τ i) + MvPolynomial.X i)
          (MvPolynomial.monomial (Finsupp.equivFunOnFinite.symm d) f)).coeff
        (Finsupp.equivFunOnFinite.symm α)) =
      ∑ n ∈ Finset.range (t + 1),
        T1Entry τ (t, α) (n, d) * PowerSeries.coeff n f := by
  have haeval :
      MvPolynomial.aeval (fun i : Fin m => MvPolynomial.C (τ i) + MvPolynomial.X i)
        (MvPolynomial.monomial (Finsupp.equivFunOnFinite.symm d) f) =
      MvPolynomial.C f *
        ∏ i : Fin m, (MvPolynomial.C (τ i) + MvPolynomial.X i) ^ (d i) := by
    rw [MvPolynomial.aeval_monomial]
    simp only [MvPolynomial.algebraMap_eq]
    congr 1
    rw [Finsupp.prod_fintype _ _ (fun _ => pow_zero _)]
    rfl
  rw [haeval, MvPolynomial.coeff_C_mul, PowerSeries.coeff_mul]
  let g : PowerSeries ℂ :=
    (∏ i : Fin m, (MvPolynomial.C (τ i) + MvPolynomial.X i) ^ (d i)).coeff
      (Finsupp.equivFunOnFinite.symm α)
  change ∑ p ∈ Finset.antidiagonal t, PowerSeries.coeff p.1 f * PowerSeries.coeff p.2 g =
    ∑ n ∈ Finset.range (t + 1), T1Entry τ (t, α) (n, d) * PowerSeries.coeff n f
  rw [Finset.Nat.sum_antidiagonal_eq_sum_range_succ (fun n k => PowerSeries.coeff n f * PowerSeries.coeff k g)]
  refine Finset.sum_congr rfl fun n hn => ?_
  have hnt : n ≤ t := Nat.le_of_lt_succ (Finset.mem_range.mp hn)
  rw [mul_comm]
  congr 1
  have hT1 := mvPoly_subst_coeff_eq_T1Entry τ (t, α) (n, d)
  rw [← hT1]
  have haeval_X :
      MvPolynomial.aeval (fun i : Fin m => MvPolynomial.C (τ i) + MvPolynomial.X i)
        (MvPolynomial.monomial (Finsupp.equivFunOnFinite.symm d)
          (PowerSeries.X ^ n : PowerSeries ℂ)) =
      MvPolynomial.C (PowerSeries.X ^ n : PowerSeries ℂ) *
        ∏ i : Fin m, (MvPolynomial.C (τ i) + MvPolynomial.X i) ^ (d i) := by
    rw [MvPolynomial.aeval_monomial]
    simp only [MvPolynomial.algebraMap_eq]
    congr 1
    rw [Finsupp.prod_fintype _ _ (fun _ => pow_zero _)]
    rfl
  rw [haeval_X, MvPolynomial.coeff_C_mul]
  change PowerSeries.coeff (t - n) g = PowerSeries.coeff t (PowerSeries.X ^ n * g)
  rw [PowerSeries.coeff_X_pow_mul']
  simp [hnt]

/-- Exact `T^{(1)}` transport on `I_V`: for any `P ∈ ℂ[[z]][u₁, ..., uₘ]` and any `j : Fin I_V.card`,
the `[z^{t_j} u^{α_j}]` coefficient of `aeval (u_i ↦ u_i + τ_i(z)) P` equals the matrix-vector
product of `T1Matrix idx τ` with the `I_V`-jet vector of `P`. -/
theorem coeff_mvPoly_aeval_subst_eq_sum_T1 {m : ℕ}
    {v₀ θ H : ℝ} (hv₀ : 0 < v₀) (hθ : 0 < θ) (hH : 0 ≤ H)
    (wR : Fin m → ℝ) (hwR : ∀ i, 0 < wR i)
    (N : Fin m → ℕ) (hN : ∀ i : Fin m, wR i / θ < v₀ * ((N i + 1 : ℕ) : ℝ))
    (τ : Fin m → PowerSeries ℂ)
    (hτ : ∀ i n, n ≤ N i → PowerSeries.coeff n (τ i) = 0)
    (P : MvPolynomial (Fin m) (PowerSeries ℂ))
    (j : Fin (weightedSimplex (Fin.cons v₀ (fun i => wR i / θ))
      (Fin.cases hv₀ (fun i => div_pos (hwR i) hθ)) H).card) :
    let I_V := weightedSimplex (Fin.cons v₀ (fun i => wR i / θ))
      (Fin.cases hv₀ (fun i => div_pos (hwR i) hθ)) H
    let idx := ivJetIdx v₀ θ wR I_V
    PowerSeries.coeff (idx j).1
      ((MvPolynomial.aeval (fun i : Fin m => MvPolynomial.C (τ i) + MvPolynomial.X i) P).coeff
        (Finsupp.equivFunOnFinite.symm (idx j).2)) =
      ∑ k : Fin I_V.card,
        T1Matrix idx τ j k *
          PowerSeries.coeff (idx k).1 (P.coeff (Finsupp.equivFunOnFinite.symm (idx k).2)) := by
  dsimp only
  let I_V := weightedSimplex (Fin.cons v₀ (fun i => wR i / θ))
    (Fin.cases hv₀ (fun i => div_pos (hwR i) hθ)) H
  let idx := ivJetIdx v₀ θ wR I_V
  have hj_mem : (ivWeightOrderEquiv v₀ θ wR I_V j).1 ∈
      weightedSimplex (Fin.cons v₀ (fun i => wR i / θ))
        (Fin.cases hv₀ (fun i => div_pos (hwR i) hθ)) H := (ivWeightOrderEquiv v₀ θ wR I_V j).2
  have hj_wt : VWeight v₀ θ wR (idx j) ≤ H := by
    have hmem := (mem_weightedSimplex hH _).mp hj_mem
    rw [Fin.sum_univ_succ] at hmem
    simp only [Fin.cons_zero, Fin.cons_succ] at hmem
    unfold VWeight idx ivJetIdx toJetIdx
    have hsum : θ⁻¹ * ∑ i : Fin m, wR i * ((ivWeightOrderEquiv v₀ θ wR I_V j).1 i.succ : ℝ) =
        ∑ i : Fin m, wR i / θ * ((ivWeightOrderEquiv v₀ θ wR I_V j).1 i.succ : ℝ) := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun i _ => ?_
      ring
    rw [hsum]
    exact hmem
  conv_lhs => rw [P.as_sum]
  rw [map_sum, MvPolynomial.coeff_sum, map_sum]
  have hterm : ∀ d ∈ P.support,
      PowerSeries.coeff (idx j).1
        ((MvPolynomial.aeval (fun i : Fin m => MvPolynomial.C (τ i) + MvPolynomial.X i)
            (MvPolynomial.monomial d (P.coeff d))).coeff
          (Finsupp.equivFunOnFinite.symm (idx j).2)) =
        ∑ n ∈ Finset.range ((idx j).1 + 1),
          T1Entry τ (idx j) (n, Finsupp.equivFunOnFinite d) *
            PowerSeries.coeff n (P.coeff d) := by
    intro d _
    have hd : d = Finsupp.equivFunOnFinite.symm (Finsupp.equivFunOnFinite d) :=
      (Equiv.symm_apply_apply _ _).symm
    conv_lhs => rw [hd]
    simpa [← hd] using coeff_subst_monomial_eq_sum_range τ (idx j).1 (idx j).2
      (Finsupp.equivFunOnFinite d) (P.coeff d)
  rw [Finset.sum_congr rfl hterm]
  let e_IV := ivWeightOrderEquiv v₀ θ wR I_V
  have hrhs :
      (∑ k : Fin I_V.card,
        T1Matrix idx τ j k *
          PowerSeries.coeff (idx k).1 (P.coeff (Finsupp.equivFunOnFinite.symm (idx k).2))) =
      ∑ p ∈ I_V,
        T1Entry τ (idx j) (toJetIdx p) *
          PowerSeries.coeff (toJetIdx p).1 (P.coeff (Finsupp.equivFunOnFinite.symm (toJetIdx p).2)) := by
    have h1 :
        (∑ k : Fin I_V.card,
          T1Matrix idx τ j k *
            PowerSeries.coeff (idx k).1 (P.coeff (Finsupp.equivFunOnFinite.symm (idx k).2))) =
        ∑ p : {p // p ∈ I_V},
          T1Entry τ (idx j) (toJetIdx p.1) *
            PowerSeries.coeff (toJetIdx p.1).1 (P.coeff (Finsupp.equivFunOnFinite.symm (toJetIdx p.1).2)) :=
      Fintype.sum_equiv e_IV _ _ fun k => by
        simp [T1Matrix, idx, ivJetIdx, e_IV]
    rw [h1]
    exact Finset.sum_coe_sort I_V (fun p => T1Entry τ (idx j) (toJetIdx p) * PowerSeries.coeff (toJetIdx p).1 (P.coeff (Finsupp.equivFunOnFinite.symm (toJetIdx p).2)))
  rw [hrhs]
  let D : Finset (Fin m → ℕ) :=
    P.support.image Finsupp.equivFunOnFinite ∪ I_V.image (fun p i => p i.succ)
  let N_max : ℕ := max (idx j).1 (I_V.sup (fun p => p 0))
  have hlhs_eq :
      (∑ d ∈ P.support, ∑ n ∈ Finset.range ((idx j).1 + 1),
        T1Entry τ (idx j) (n, Finsupp.equivFunOnFinite d) * PowerSeries.coeff n (P.coeff d)) =
      ∑ x ∈ Finset.range (N_max + 1) ×ˢ D,
        T1Entry τ (idx j) x * PowerSeries.coeff x.1 (P.coeff (Finsupp.equivFunOnFinite.symm x.2)) := by
    rw [Finset.sum_product_right]
    symm
    rw [← Finset.sum_subset (Finset.subset_union_left : P.support.image Finsupp.equivFunOnFinite ⊆ D)]
    · rw [Finset.sum_image (fun a _ b _ h => Finsupp.equivFunOnFinite.injective h)]
      refine Finset.sum_congr rfl fun d _ => ?_
      have hd_inv : Finsupp.equivFunOnFinite.symm (Finsupp.equivFunOnFinite d) = d :=
        Equiv.symm_apply_apply _ _
      simp only [hd_inv]
      symm
      rw [← Finset.sum_subset (Finset.range_mono (Nat.succ_le_succ (le_max_left _ _)))]
      intro n _ hn
      have hgt : (idx j).1 < n := by
        simp only [Finset.mem_range, not_lt] at hn
        omega
      have h0 : T1Entry τ (idx j) (n, Finsupp.equivFunOnFinite d) = 0 := by
        unfold T1Entry
        have hnot : ¬ n ≤ (idx j).1 := not_le.mpr hgt
        simp [hnot]
      rw [h0, zero_mul]
    · intro d _ hd
      refine Finset.sum_eq_zero fun n _ => ?_
      have hnot : Finsupp.equivFunOnFinite.symm d ∉ P.support := by
        intro hmem
        apply hd
        refine Finset.mem_image.mpr ⟨Finsupp.equivFunOnFinite.symm d, hmem, ?_⟩
        exact Equiv.apply_symm_apply _ _
      rw [MvPolynomial.notMem_support_iff.mp hnot, map_zero, mul_zero]
  have hrhs_eq :
      (∑ p ∈ I_V,
        T1Entry τ (idx j) (toJetIdx p) *
          PowerSeries.coeff (toJetIdx p).1 (P.coeff (Finsupp.equivFunOnFinite.symm (toJetIdx p).2))) =
      ∑ x ∈ Finset.range (N_max + 1) ×ˢ D,
        T1Entry τ (idx j) x * PowerSeries.coeff x.1 (P.coeff (Finsupp.equivFunOnFinite.symm x.2)) := by
    have hinj : Set.InjOn toJetIdx (I_V : Set (Fin (m + 1) → ℕ)) :=
      fun _ _ _ _ h => toJetIdx_injective h
    rw [← Finset.sum_image (f := fun x =>
      T1Entry τ (idx j) x * PowerSeries.coeff x.1 (P.coeff (Finsupp.equivFunOnFinite.symm x.2))) hinj]
    refine Finset.sum_subset ?_ ?_
    · intro x hx
      rcases Finset.mem_image.mp hx with ⟨p, hp, rfl⟩
      rw [Finset.mem_product, Finset.mem_range]
      refine ⟨?_, Finset.mem_union_right _ (Finset.mem_image.mpr ⟨p, hp, rfl⟩)⟩
      have hle : p 0 ≤ I_V.sup (fun p => p 0) := Finset.le_sup (f := fun p => p 0) hp
      exact Nat.lt_succ_of_le (le_trans hle (le_max_right _ _))
    · intro x _ hx_not
      let p : Fin (m + 1) → ℕ := Fin.cons x.1 x.2
      have hp_jet : toJetIdx p = x := by ext <;> rfl
      have hp_not : p ∉ weightedSimplex (Fin.cons v₀ (fun i => wR i / θ))
          (Fin.cases hv₀ (fun i => div_pos (hwR i) hθ)) H := by
        intro hmem
        exact hx_not (Finset.mem_image.mpr ⟨p, hmem, hp_jet⟩)
      have hgt : H < VWeight v₀ θ wR x := by
        have hnot_le := (mem_weightedSimplex hH p).not.mp hp_not
        push Not at hnot_le
        rw [Fin.sum_univ_succ] at hnot_le
        simp only [p, Fin.cons_zero, Fin.cons_succ] at hnot_le
        unfold VWeight
        have hsum : θ⁻¹ * ∑ i : Fin m, wR i * (x.2 i : ℝ) =
            ∑ i : Fin m, wR i / θ * (x.2 i : ℝ) := by
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun i _ => ?_
          ring
        rw [hsum]
        exact hnot_le
      rw [T1Entry_eq_zero_of_outside_IV v₀ θ H hv₀ hθ wR N hN τ hτ (idx j) x hj_wt hgt, zero_mul]
  rw [hlhs_eq, ← hrhs_eq]

/-- Exact `T^{(2)}` transport on `I_V`: for any `ψ ∈ ℂ[[z]]`, `Q ∈ ℂ[[z]][u₁, ..., uₘ]`, and
`j : Fin I_V.card`, the `[z^{t_j} u^{α_j}]` coefficient of `C ψ * Q` equals the matrix-vector
product of `T2Matrix idx ψ` with the `I_V`-jet vector of `Q`. -/
theorem coeff_C_mul_eq_sum_T2 {m : ℕ}
    {v₀ θ H : ℝ} (hv₀ : 0 < v₀) (hθ : 0 < θ) (hH : 0 ≤ H)
    (wR : Fin m → ℝ) (hwR : ∀ i, 0 < wR i)
    (ψ : PowerSeries ℂ) (Q : MvPolynomial (Fin m) (PowerSeries ℂ))
    (j : Fin (weightedSimplex (Fin.cons v₀ (fun i => wR i / θ))
      (Fin.cases hv₀ (fun i => div_pos (hwR i) hθ)) H).card) :
    let I_V := weightedSimplex (Fin.cons v₀ (fun i => wR i / θ))
      (Fin.cases hv₀ (fun i => div_pos (hwR i) hθ)) H
    let idx := ivJetIdx v₀ θ wR I_V
    PowerSeries.coeff (idx j).1
      ((MvPolynomial.C ψ * Q).coeff (Finsupp.equivFunOnFinite.symm (idx j).2)) =
      ∑ k : Fin I_V.card,
        T2Matrix idx ψ j k *
          PowerSeries.coeff (idx k).1 (Q.coeff (Finsupp.equivFunOnFinite.symm (idx k).2)) := by
  dsimp only
  let v : Fin (m + 1) → ℝ := Fin.cons v₀ (fun i => wR i / θ)
  let hv : ∀ i, 0 < v i := Fin.cases hv₀ (fun i => div_pos (hwR i) hθ)
  let I_V := weightedSimplex v hv H
  let idx := ivJetIdx v₀ θ wR I_V
  let e_IV := ivWeightOrderEquiv v₀ θ wR I_V
  have hj_mem : (e_IV j).1 ∈ weightedSimplex v hv H := (e_IV j).2
  have hj_wt : (∑ i : Fin (m + 1), v i * ((e_IV j).1 i : ℝ)) ≤ H :=
    (mem_weightedSimplex hH _).mp hj_mem
  rw [MvPolynomial.coeff_C_mul, PowerSeries.coeff_mul,
    Finset.Nat.sum_antidiagonal_eq_sum_range_succ (fun n k => PowerSeries.coeff n ψ * PowerSeries.coeff k (Q.coeff (Finsupp.equivFunOnFinite.symm (idx j).2)))]
  have hrhs :
      (∑ k : Fin I_V.card,
        T2Matrix idx ψ j k *
          PowerSeries.coeff (idx k).1 (Q.coeff (Finsupp.equivFunOnFinite.symm (idx k).2))) =
      ∑ p ∈ I_V,
        T2Entry ψ (idx j) (toJetIdx p) *
          PowerSeries.coeff (toJetIdx p).1 (Q.coeff (Finsupp.equivFunOnFinite.symm (toJetIdx p).2)) := by
    have h1 :
        (∑ k : Fin I_V.card,
          T2Matrix idx ψ j k *
            PowerSeries.coeff (idx k).1 (Q.coeff (Finsupp.equivFunOnFinite.symm (idx k).2))) =
        ∑ p : {p // p ∈ I_V},
          T2Entry ψ (idx j) (toJetIdx p.1) *
            PowerSeries.coeff (toJetIdx p.1).1 (Q.coeff (Finsupp.equivFunOnFinite.symm (toJetIdx p.1).2)) :=
      Fintype.sum_equiv e_IV _ _ fun k => by
        simp [T2Matrix, idx, ivJetIdx, e_IV]
    rw [h1]
    exact Finset.sum_coe_sort I_V (fun p => T2Entry ψ (idx j) (toJetIdx p) * PowerSeries.coeff (toJetIdx p).1 (Q.coeff (Finsupp.equivFunOnFinite.symm (toJetIdx p).2)))
  rw [hrhs]
  let emb : ℕ → (Fin (m + 1) → ℕ) := fun n => Fin.cons n (idx j).2
  have hemb_inj : Set.InjOn emb (Finset.range ((idx j).1 + 1) : Set ℕ) := by
    intro a _ b _ h
    have := congrFun h 0
    simpa [emb] using this
  have hemb_sub : (Finset.range ((idx j).1 + 1)).image emb ⊆ I_V := by
    intro p hp
    rcases Finset.mem_image.mp hp with ⟨n, hn, rfl⟩
    have hnt : n ≤ (idx j).1 := Nat.le_of_lt_succ (Finset.mem_range.mp hn)
    change emb n ∈ weightedSimplex v hv H
    rw [mem_weightedSimplex hH]
    rw [Fin.sum_univ_succ] at hj_wt ⊢
    simp only [emb, v, Fin.cons_zero, Fin.cons_succ] at hj_wt ⊢
    have hle : v₀ * (n : ℝ) ≤ v₀ * ((idx j).1 : ℝ) :=
      mul_le_mul_of_nonneg_left (Nat.cast_le.mpr hnt) hv₀.le
    have hEq : (e_IV j).1 0 = (idx j).1 := rfl
    have hEq2 : ∀ i : Fin m, (idx j).2 i = (e_IV j).1 i.succ := fun _ => rfl
    simp_rw [hEq2]
    rw [hEq] at hj_wt; linarith
  symm
  rw [← Finset.sum_subset hemb_sub]
  · rw [Finset.sum_image hemb_inj]
    have hrev :
        (∑ n ∈ Finset.range ((idx j).1 + 1),
          PowerSeries.coeff n ψ *
            PowerSeries.coeff ((idx j).1 - n) (Q.coeff (Finsupp.equivFunOnFinite.symm (idx j).2))) =
        ∑ n ∈ Finset.range ((idx j).1 + 1),
          PowerSeries.coeff ((idx j).1 - n) ψ *
            PowerSeries.coeff n (Q.coeff (Finsupp.equivFunOnFinite.symm (idx j).2)) := by
      rw [← Finset.sum_range_reflect (fun n =>
        PowerSeries.coeff ((idx j).1 - n) ψ *
          PowerSeries.coeff n (Q.coeff (Finsupp.equivFunOnFinite.symm (idx j).2))) ((idx j).1 + 1)]
      refine Finset.sum_congr rfl fun n hn => ?_
      have hnt : n ≤ (idx j).1 := Nat.le_of_lt_succ (Finset.mem_range.mp hn)
      have h1 : (idx j).1 + 1 - 1 - n = (idx j).1 - n := by omega
      have h2 : (idx j).1 - ((idx j).1 - n) = n := by omega
      rw [h1, h2]
    rw [hrev]
    refine Finset.sum_congr rfl fun n hn => ?_
    have hnt : n ≤ (idx j).1 := Nat.le_of_lt_succ (Finset.mem_range.mp hn)
    have hjet : toJetIdx (emb n) = (n, (idx j).2) := by ext <;> rfl
    rw [hjet]
    unfold T2Entry
    simp [hnt]
  · intro p hp hp_not
    unfold T2Entry
    split_ifs with hcond
    · exfalso
      apply hp_not
      refine Finset.mem_image.mpr ⟨p 0, Finset.mem_range.mpr (Nat.lt_succ_of_le hcond.2), ?_⟩
      ext i
      refine Fin.cases rfl (fun k => ?_) i
      have := congrFun hcond.1 k
      simpa [emb, toJetIdx] using this
    · simp

/-- **Exact Bosma–Lenstra evaluation identity (`concreteEvBL_eq_coeff`):**
Applying `globalJetAuto idx τ psiSeries` to `concreteEvFormal (concreteBasis c)` produces
the exact `[z^{t_j} u^{α_j}]` coefficient of `blMonomialSeries`. -/
theorem concreteEvBL_eq_coeff {m K d_H : ℕ}
    {v₀ θ H : ℝ} (hv₀ : 0 < v₀) (hθ : 0 < θ) (hH : 0 ≤ H)
    (wR : Fin m → ℝ) (hwR : ∀ i, 0 < wR i)
    (A B : ℤ) (lam X Y Z : Fin K → ℂ)
    (hYZ : ∀ l : Fin K, Y l ≠ 0 ∧ Z l ≠ 0)
    (p : Fin m → ℤ) (q : Fin m → ℕ)
    (N : Fin m → ℕ) (hN : ∀ i : Fin m, wR i / θ < v₀ * ((N i + 1 : ℕ) : ℝ))
    (c : ConcreteBasisIdx m d_H wR hwR H) (l : Fin K)
    (j : Fin (weightedSimplex (Fin.cons v₀ (fun i => wR i / θ))
      (Fin.cases hv₀ (fun i => div_pos (hwR i) hθ)) H).card) :
    let I_V := weightedSimplex (Fin.cons v₀ (fun i => wR i / θ))
      (Fin.cases hv₀ (fun i => div_pos (hwR i) hθ)) H
    let idx := ivJetIdx v₀ θ wR I_V
    let τ : Fin m → PowerSeries ℂ := fun i => (tauSeries A B (N i)).map (Rat.castHom ℂ)
    ((globalJetAuto idx τ (fun l => psiSeries A B (X l) (Y l) (Z l) d_H)).mulVecLin.comp
        (concreteEvFormal wR hwR H A B lam X Y Z p q idx)) (concreteBasis c) (l, j) =
      PowerSeries.coeff (idx j).1
        ((blMonomialSeries A B d_H (lam l) (X l) (Y l) (Z l) p q N
            (basisA0 c) (basisB c) (basisA c)).coeff
          (Finsupp.equivFunOnFinite.symm (idx j).2)) := by
  dsimp only
  let I_V := weightedSimplex (Fin.cons v₀ (fun i => wR i / θ))
    (Fin.cases hv₀ (fun i => div_pos (hwR i) hθ)) H
  let idx := ivJetIdx v₀ θ wR I_V
  let τ : Fin m → PowerSeries ℂ := fun i => (tauSeries A B (N i)).map (Rat.castHom ℂ)
  have hτ : ∀ i n, n ≤ N i → PowerSeries.coeff n (τ i) = 0 := by
    intro i n hn
    dsimp only [τ]
    rw [PowerSeries.coeff_map, coeff_tauSeries_eq_zero A B (N i) n hn, map_zero]
  change ∑ lk : Fin K × Fin I_V.card,
      globalJetAuto idx τ (fun l => psiSeries A B (X l) (Y l) (Z l) d_H) (l, j) lk *
        concreteEvFormal wR hwR H A B lam X Y Z p q idx (concreteBasis c) lk = _
  rw [Fintype.sum_prod_type, Finset.sum_eq_single l]
  · simp only [globalJetAuto, Matrix.of_apply, ↓reduceIte, blockJetAuto, Matrix.mul_apply]
    simp_rw [concreteEvFormal_concreteBasis, Finset.sum_mul]
    rw [Finset.sum_comm]
    simp_rw [mul_assoc, ← Finset.mul_sum]
    let P_form := formalMonomialSeries A B (lam l) (X l) (Y l) (Z l) p q
      (basisA0 c) (basisB c) (basisA c)
    let P_sub := MvPolynomial.aeval (fun i : Fin m => MvPolynomial.C (τ i) + MvPolynomial.X i) P_form
    have hinner : ∀ k₂ : Fin I_V.card,
        (∑ k₁ : Fin I_V.card,
          T1Matrix idx τ k₂ k₁ *
            PowerSeries.coeff (idx k₁).1 (P_form.coeff (Finsupp.equivFunOnFinite.symm (idx k₁).2))) =
        PowerSeries.coeff (idx k₂).1 (P_sub.coeff (Finsupp.equivFunOnFinite.symm (idx k₂).2)) :=
      fun k₂ => (coeff_mvPoly_aeval_subst_eq_sum_T1 hv₀ hθ hH wR hwR N hN τ hτ P_form k₂).symm
    have hstep :
        (∑ k₂ : Fin I_V.card,
          T2Matrix idx (psiSeries A B (X l) (Y l) (Z l) d_H) j k₂ *
            ∑ k₁ : Fin I_V.card,
              T1Matrix idx τ k₂ k₁ *
                PowerSeries.coeff (idx k₁).1 (P_form.coeff (Finsupp.equivFunOnFinite.symm (idx k₁).2))) =
        ∑ k₂ : Fin I_V.card,
          T2Matrix idx (psiSeries A B (X l) (Y l) (Z l) d_H) j k₂ *
            PowerSeries.coeff (idx k₂).1 (P_sub.coeff (Finsupp.equivFunOnFinite.symm (idx k₂).2)) :=
      Finset.sum_congr rfl fun k₂ _ => by rw [hinner k₂]
    rw [hstep]
    rw [← coeff_C_mul_eq_sum_T2 hv₀ hθ hH wR hwR (psiSeries A B (X l) (Y l) (Z l) d_H) P_sub j]
    congr 2
    dsimp only [P_sub, P_form, formalMonomialSeries, blMonomialSeries]
    rw [map_mul, MvPolynomial.aeval_C, MvPolynomial.algebraMap_eq, ← mul_assoc, ← map_mul]
    congr 1
    refine congrArg₂ (fun x y : MvPolynomial (Fin m) (PowerSeries ℂ) => x * y) ?_ ?_
    · apply congrArg MvPolynomial.C
      have hinv : F2Formal A B (X l) (Y l) (Z l) * F2Inv A B (X l) (Y l) (Z l) = 1 :=
        F2Formal_mul_F2Inv A B (hYZ l).1 (hYZ l).2
      have hab : basisA0 c + basisB c ≤ d_H := basisA0_add_basisB_le c
      have hpow_split : F2Formal A B (X l) (Y l) (Z l) ^ d_H =
          F2Formal A B (X l) (Y l) (Z l) ^ basisA0 c *
          F2Formal A B (X l) (Y l) (Z l) ^ basisB c *
          F2Formal A B (X l) (Y l) (Z l) ^ (d_H - basisA0 c - basisB c) := by
        rw [← pow_add, ← pow_add]
        congr 1; omega
      unfold psiSeries
      rw [hpow_split, mul_pow, mul_pow]
      calc F2Formal A B (X l) (Y l) (Z l) ^ basisA0 c *
            F2Formal A B (X l) (Y l) (Z l) ^ basisB c *
            F2Formal A B (X l) (Y l) (Z l) ^ (d_H - basisA0 c - basisB c) *
            (F0Formal A B (X l) (Y l) (Z l) ^ basisA0 c * F2Inv A B (X l) (Y l) (Z l) ^ basisA0 c *
             (F1Formal A B (X l) (Y l) (Z l) ^ basisB c * F2Inv A B (X l) (Y l) (Z l) ^ basisB c))
          = F0Formal A B (X l) (Y l) (Z l) ^ basisA0 c *
            F1Formal A B (X l) (Y l) (Z l) ^ basisB c *
            F2Formal A B (X l) (Y l) (Z l) ^ (d_H - basisA0 c - basisB c) *
            ((F2Formal A B (X l) (Y l) (Z l) * F2Inv A B (X l) (Y l) (Z l)) ^ basisA0 c *
             (F2Formal A B (X l) (Y l) (Z l) * F2Inv A B (X l) (Y l) (Z l)) ^ basisB c) := by
              rw [mul_pow, mul_pow]; ring
        _ = F0Formal A B (X l) (Y l) (Z l) ^ basisA0 c *
            F1Formal A B (X l) (Y l) (Z l) ^ basisB c *
            F2Formal A B (X l) (Y l) (Z l) ^ (d_H - basisA0 c - basisB c) := by
              rw [hinv, one_pow, one_pow, mul_one, mul_one]
    · rw [map_prod]
      refine Finset.prod_congr rfl fun i _ => ?_
      rw [map_pow, map_add, MvPolynomial.aeval_C, MvPolynomial.algebraMap_eq, MvPolynomial.aeval_X]
      congr 1
      rw [← add_assoc, ← map_add, add_assoc]
      dsimp only [τ]
      rw [ellSeriesComplex_add_tauSeries]
  · intro l' _ hl'
    refine Finset.sum_eq_zero fun k _ => ?_
    have hne : l ≠ l' := Ne.symm hl'
    simp [globalJetAuto, hne]
  · intro hl
    exact absurd (Finset.mem_univ l) hl

/-! ### Part 3b: Ring closure of `SinglePlaceAmbient e O_ring` and Condition (3) integrality -/

lemma singlePlace_zero {e : ℕ} {O_ring : ℂ → Prop} (hamb : SinglePlaceAmbient e O_ring) :
    O_ring 0 := by
  cases hamb with
  | cm F _ => exact ⟨F.zero_mem, isIntegral_zero⟩
  | general => exact ⟨0, by simp⟩

lemma singlePlace_one {e : ℕ} {O_ring : ℂ → Prop} (hamb : SinglePlaceAmbient e O_ring) :
    O_ring 1 := by
  cases hamb with
  | cm F _ => exact ⟨F.one_mem, isIntegral_one⟩
  | general => exact ⟨1, by simp⟩

lemma singlePlace_intCast {e : ℕ} {O_ring : ℂ → Prop} (hamb : SinglePlaceAmbient e O_ring) (n : ℤ) :
    O_ring (n : ℂ) := by
  cases hamb with
  | cm F _ => exact ⟨F.intCast_mem n, isIntegral_intCast n⟩
  | general => exact ⟨n, rfl⟩

lemma singlePlace_natCast {e : ℕ} {O_ring : ℂ → Prop} (hamb : SinglePlaceAmbient e O_ring) (n : ℕ) :
    O_ring (n : ℂ) := by
  simpa using singlePlace_intCast hamb (n : ℤ)

lemma singlePlace_add {e : ℕ} {O_ring : ℂ → Prop} (hamb : SinglePlaceAmbient e O_ring)
    {x y : ℂ} (hx : O_ring x) (hy : O_ring y) : O_ring (x + y) := by
  cases hamb with
  | cm F _ => exact ⟨F.add_mem hx.1 hy.1, IsIntegral.add hx.2 hy.2⟩
  | general =>
    rcases hx with ⟨a, rfl⟩
    rcases hy with ⟨b, rfl⟩
    exact ⟨a + b, by push_cast; rfl⟩

lemma singlePlace_neg {e : ℕ} {O_ring : ℂ → Prop} (hamb : SinglePlaceAmbient e O_ring)
    {x : ℂ} (hx : O_ring x) : O_ring (-x) := by
  cases hamb with
  | cm F _ => exact ⟨F.neg_mem hx.1, IsIntegral.neg hx.2⟩
  | general =>
    rcases hx with ⟨a, rfl⟩
    exact ⟨-a, by push_cast; rfl⟩

lemma singlePlace_sub {e : ℕ} {O_ring : ℂ → Prop} (hamb : SinglePlaceAmbient e O_ring)
    {x y : ℂ} (hx : O_ring x) (hy : O_ring y) : O_ring (x - y) := by
  rw [sub_eq_add_neg]
  exact singlePlace_add hamb hx (singlePlace_neg hamb hy)

lemma singlePlace_mul {e : ℕ} {O_ring : ℂ → Prop} (hamb : SinglePlaceAmbient e O_ring)
    {x y : ℂ} (hx : O_ring x) (hy : O_ring y) : O_ring (x * y) := by
  cases hamb with
  | cm F _ => exact ⟨F.mul_mem hx.1 hy.1, IsIntegral.mul hx.2 hy.2⟩
  | general =>
    rcases hx with ⟨a, rfl⟩
    rcases hy with ⟨b, rfl⟩
    exact ⟨a * b, by push_cast; rfl⟩

lemma singlePlace_pow {e : ℕ} {O_ring : ℂ → Prop} (hamb : SinglePlaceAmbient e O_ring)
    {x : ℂ} (hx : O_ring x) (n : ℕ) : O_ring (x ^ n) := by
  induction n with
  | zero => simpa using singlePlace_one hamb
  | succ k ih => rw [pow_succ]; exact singlePlace_mul hamb ih hx

lemma singlePlace_sum {e : ℕ} {O_ring : ℂ → Prop} (hamb : SinglePlaceAmbient e O_ring)
    {ι : Type*} (s : Finset ι) (f : ι → ℂ) (hf : ∀ i ∈ s, O_ring (f i)) :
    O_ring (∑ i ∈ s, f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using singlePlace_zero hamb
  | insert a s ha ih =>
    rw [Finset.sum_insert ha]
    exact singlePlace_add hamb (hf a (Finset.mem_insert_self _ _))
      (ih fun i hi => hf i (Finset.mem_insert_of_mem hi))

lemma singlePlace_prod {e : ℕ} {O_ring : ℂ → Prop} (hamb : SinglePlaceAmbient e O_ring)
    {ι : Type*} (s : Finset ι) (f : ι → ℂ) (hf : ∀ i ∈ s, O_ring (f i)) :
    O_ring (∏ i ∈ s, f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using singlePlace_one hamb
  | insert a s ha ih =>
    rw [Finset.prod_insert ha]
    exact singlePlace_mul hamb (hf a (Finset.mem_insert_self _ _))
      (ih fun i hi => hf i (Finset.mem_insert_of_mem hi))

/-- Closure of power-series coefficients under `SinglePlaceAmbient e O_ring`. -/
private lemma singlePlace_coeff_add {e : ℕ} {O_ring : ℂ → Prop} (hamb : SinglePlaceAmbient e O_ring)
    {f g : PowerSeries ℂ} (hf : ∀ n, O_ring (PowerSeries.coeff n f))
    (hg : ∀ n, O_ring (PowerSeries.coeff n g)) (n : ℕ) :
    O_ring (PowerSeries.coeff n (f + g)) := by
  rw [map_add]; exact singlePlace_add hamb (hf n) (hg n)

private lemma singlePlace_coeff_sub {e : ℕ} {O_ring : ℂ → Prop} (hamb : SinglePlaceAmbient e O_ring)
    {f g : PowerSeries ℂ} (hf : ∀ n, O_ring (PowerSeries.coeff n f))
    (hg : ∀ n, O_ring (PowerSeries.coeff n g)) (n : ℕ) :
    O_ring (PowerSeries.coeff n (f - g)) := by
  rw [map_sub]; exact singlePlace_sub hamb (hf n) (hg n)

private lemma singlePlace_coeff_mul {e : ℕ} {O_ring : ℂ → Prop} (hamb : SinglePlaceAmbient e O_ring)
    {f g : PowerSeries ℂ} (hf : ∀ n, O_ring (PowerSeries.coeff n f))
    (hg : ∀ n, O_ring (PowerSeries.coeff n g)) (n : ℕ) :
    O_ring (PowerSeries.coeff n (f * g)) := by
  rw [PowerSeries.coeff_mul]
  exact singlePlace_sum hamb _ _ fun p _ => singlePlace_mul hamb (hf p.1) (hg p.2)

private lemma singlePlace_coeff_pow {e : ℕ} {O_ring : ℂ → Prop} (hamb : SinglePlaceAmbient e O_ring)
    {f : PowerSeries ℂ} (hf : ∀ n, O_ring (PowerSeries.coeff n f)) (k n : ℕ) :
    O_ring (PowerSeries.coeff n (f ^ k)) := by
  induction k generalizing n with
  | zero =>
    rw [pow_zero, PowerSeries.coeff_one]
    split_ifs
    · exact singlePlace_one hamb
    · exact singlePlace_zero hamb
  | succ k ih =>
    rw [pow_succ]
    exact singlePlace_coeff_mul hamb ih hf n

private lemma singlePlace_coeff_prod {e : ℕ} {O_ring : ℂ → Prop} (hamb : SinglePlaceAmbient e O_ring)
    {ι : Type*} (s : Finset ι) (f : ι → PowerSeries ℂ)
    (hf : ∀ i ∈ s, ∀ n, O_ring (PowerSeries.coeff n (f i))) (n : ℕ) :
    O_ring (PowerSeries.coeff n (∏ i ∈ s, f i)) := by
  classical
  induction s using Finset.induction_on generalizing n with
  | empty =>
    rw [Finset.prod_empty, PowerSeries.coeff_one]
    split_ifs
    · exact singlePlace_one hamb
    · exact singlePlace_zero hamb
  | insert a s ha ih =>
    rw [Finset.prod_insert ha]
    exact singlePlace_coeff_mul hamb (hf a (Finset.mem_insert_self _ _))
      (ih fun i hi => hf i (Finset.mem_insert_of_mem hi)) n

private lemma singlePlace_coeff_C {e : ℕ} {O_ring : ℂ → Prop} (hamb : SinglePlaceAmbient e O_ring)
    {c : ℂ} (hc : O_ring c) (n : ℕ) :
    O_ring (PowerSeries.coeff n (PowerSeries.C c)) := by
  rw [PowerSeries.coeff_C]
  split_ifs
  · exact hc
  · exact singlePlace_zero hamb

private lemma singlePlace_coeff_X {e : ℕ} {O_ring : ℂ → Prop} (hamb : SinglePlaceAmbient e O_ring)
    (n : ℕ) : O_ring (PowerSeries.coeff n (PowerSeries.X : PowerSeries ℂ)) := by
  rw [PowerSeries.coeff_X]
  split_ifs
  · exact singlePlace_one hamb
  · exact singlePlace_zero hamb

private lemma singlePlace_coeff_neg_one {e : ℕ} {O_ring : ℂ → Prop}
    (hamb : SinglePlaceAmbient e O_ring) (k : ℕ) :
    O_ring (PowerSeries.coeff k (-1 : PowerSeries ℂ)) := by
  have : (-1 : PowerSeries ℂ) = PowerSeries.C ((-1 : ℤ) : ℂ) := by simp
  rw [this]
  exact singlePlace_coeff_C hamb (singlePlace_intCast hamb (-1)) k

private lemma singlePlace_coeff_three {e : ℕ} {O_ring : ℂ → Prop}
    (hamb : SinglePlaceAmbient e O_ring) (k : ℕ) :
    O_ring (PowerSeries.coeff k (3 : PowerSeries ℂ)) := by
  have : (3 : PowerSeries ℂ) = PowerSeries.C ((3 : ℤ) : ℂ) := by
    rw [Int.cast_ofNat, map_ofNat]
  rw [this]
  exact singlePlace_coeff_C hamb (singlePlace_intCast hamb 3) k

private lemma singlePlace_coeff_wSeriesComplex {e : ℕ} {O_ring : ℂ → Prop}
    (hamb : SinglePlaceAmbient e O_ring) (A B : ℤ) (n : ℕ) :
    O_ring (PowerSeries.coeff n (wSeriesComplex A B)) := by
  unfold wSeriesComplex
  rw [PowerSeries.coeff_map]
  exact singlePlace_intCast hamb _

private lemma singlePlace_coeff_F0Formal {e : ℕ} {O_ring : ℂ → Prop}
    (hamb : SinglePlaceAmbient e O_ring) (A B : ℤ) {X₁ Y₁ Z₁ : ℂ}
    (hX : O_ring X₁) (hY : O_ring Y₁) (hZ : O_ring Z₁) (n : ℕ) :
    O_ring (PowerSeries.coeff n (F0Formal A B X₁ Y₁ Z₁)) := by
  have hA : ∀ k, O_ring (PowerSeries.coeff k (PowerSeries.C (A : ℂ))) :=
    singlePlace_coeff_C hamb (singlePlace_intCast hamb A)
  have hB : ∀ k, O_ring (PowerSeries.coeff k (PowerSeries.C (B : ℂ))) :=
    singlePlace_coeff_C hamb (singlePlace_intCast hamb B)
  have hXc : ∀ k, O_ring (PowerSeries.coeff k (PowerSeries.C X₁)) := singlePlace_coeff_C hamb hX
  have hYc : ∀ k, O_ring (PowerSeries.coeff k (PowerSeries.C Y₁)) := singlePlace_coeff_C hamb hY
  have hZc : ∀ k, O_ring (PowerSeries.coeff k (PowerSeries.C Z₁)) := singlePlace_coeff_C hamb hZ
  have hXser : ∀ k, O_ring (PowerSeries.coeff k (PowerSeries.X : PowerSeries ℂ)) :=
    singlePlace_coeff_X hamb
  have hneg1 := singlePlace_coeff_neg_one hamb
  have h3 := singlePlace_coeff_three hamb
  have hw := singlePlace_coeff_wSeriesComplex hamb A B
  unfold F0Formal BosmaLenstra.F0
  refine singlePlace_coeff_sub hamb ?_ ?_ n
  · refine singlePlace_coeff_mul hamb
      (singlePlace_coeff_add hamb (singlePlace_coeff_mul hamb hXc hneg1) (singlePlace_coeff_mul hamb hXser hYc))
      (singlePlace_coeff_sub hamb
        (singlePlace_coeff_sub hamb (singlePlace_coeff_mul hamb hYc hneg1)
          (singlePlace_coeff_mul hamb hA
            (singlePlace_coeff_add hamb (singlePlace_coeff_mul hamb hXc hw) (singlePlace_coeff_mul hamb hXser hZc))))
        (singlePlace_coeff_mul hamb (singlePlace_coeff_mul hamb (singlePlace_coeff_mul hamb h3 hB) hZc) hw))
  · refine singlePlace_coeff_mul hamb
      (singlePlace_coeff_add hamb (singlePlace_coeff_mul hamb hYc hw) (singlePlace_coeff_mul hamb hneg1 hZc))
      (singlePlace_coeff_sub hamb
        (singlePlace_coeff_add hamb
          (singlePlace_coeff_mul hamb (singlePlace_coeff_mul hamb hA hXc) hXser)
          (singlePlace_coeff_mul hamb (singlePlace_coeff_mul hamb h3 hB)
            (singlePlace_coeff_add hamb (singlePlace_coeff_mul hamb hXc hw) (singlePlace_coeff_mul hamb hXser hZc))))
        (singlePlace_coeff_mul hamb (singlePlace_coeff_mul hamb (singlePlace_coeff_pow hamb hA 2) hZc) hw))

private lemma singlePlace_coeff_F1Formal {e : ℕ} {O_ring : ℂ → Prop}
    (hamb : SinglePlaceAmbient e O_ring) (A B : ℤ) {X₁ Y₁ Z₁ : ℂ}
    (hX : O_ring X₁) (hY : O_ring Y₁) (hZ : O_ring Z₁) (n : ℕ) :
    O_ring (PowerSeries.coeff n (F1Formal A B X₁ Y₁ Z₁)) := by
  have hA : ∀ k, O_ring (PowerSeries.coeff k (PowerSeries.C (A : ℂ))) :=
    singlePlace_coeff_C hamb (singlePlace_intCast hamb A)
  have hB : ∀ k, O_ring (PowerSeries.coeff k (PowerSeries.C (B : ℂ))) :=
    singlePlace_coeff_C hamb (singlePlace_intCast hamb B)
  have hXc : ∀ k, O_ring (PowerSeries.coeff k (PowerSeries.C X₁)) := singlePlace_coeff_C hamb hX
  have hYc : ∀ k, O_ring (PowerSeries.coeff k (PowerSeries.C Y₁)) := singlePlace_coeff_C hamb hY
  have hZc : ∀ k, O_ring (PowerSeries.coeff k (PowerSeries.C Z₁)) := singlePlace_coeff_C hamb hZ
  have hXser : ∀ k, O_ring (PowerSeries.coeff k (PowerSeries.X : PowerSeries ℂ)) :=
    singlePlace_coeff_X hamb
  have hneg1 := singlePlace_coeff_neg_one hamb
  have h3 := singlePlace_coeff_three hamb
  have hw := singlePlace_coeff_wSeriesComplex hamb A B
  unfold F1Formal BosmaLenstra.F1
  refine singlePlace_coeff_add hamb ?_ ?_ n
  · refine singlePlace_coeff_mul hamb
      (singlePlace_coeff_add hamb
        (singlePlace_coeff_mul hamb (singlePlace_coeff_mul hamb h3 hXc) hXser)
        (singlePlace_coeff_mul hamb (singlePlace_coeff_mul hamb hA hZc) hw))
      (singlePlace_coeff_sub hamb
        (singlePlace_coeff_add hamb
          (singlePlace_coeff_mul hamb (singlePlace_coeff_mul hamb hA hXc) hXser)
          (singlePlace_coeff_mul hamb (singlePlace_coeff_mul hamb h3 hB)
            (singlePlace_coeff_add hamb (singlePlace_coeff_mul hamb hXc hw) (singlePlace_coeff_mul hamb hXser hZc))))
        (singlePlace_coeff_mul hamb (singlePlace_coeff_mul hamb (singlePlace_coeff_pow hamb hA 2) hZc) hw))
  · refine singlePlace_coeff_mul hamb
      (singlePlace_coeff_add hamb
        (singlePlace_coeff_add hamb (singlePlace_coeff_mul hamb hYc hneg1)
          (singlePlace_coeff_mul hamb hA
            (singlePlace_coeff_add hamb (singlePlace_coeff_mul hamb hXc hw) (singlePlace_coeff_mul hamb hXser hZc))))
        (singlePlace_coeff_mul hamb (singlePlace_coeff_mul hamb (singlePlace_coeff_mul hamb h3 hB) hZc) hw))
      (singlePlace_coeff_sub hamb
        (singlePlace_coeff_sub hamb (singlePlace_coeff_mul hamb hYc hneg1)
          (singlePlace_coeff_mul hamb hA
            (singlePlace_coeff_add hamb (singlePlace_coeff_mul hamb hXc hw) (singlePlace_coeff_mul hamb hXser hZc))))
        (singlePlace_coeff_mul hamb (singlePlace_coeff_mul hamb (singlePlace_coeff_mul hamb h3 hB) hZc) hw))

private lemma singlePlace_coeff_F2Formal {e : ℕ} {O_ring : ℂ → Prop}
    (hamb : SinglePlaceAmbient e O_ring) (A B : ℤ) {X₁ Y₁ Z₁ : ℂ}
    (hX : O_ring X₁) (hY : O_ring Y₁) (hZ : O_ring Z₁) (n : ℕ) :
    O_ring (PowerSeries.coeff n (F2Formal A B X₁ Y₁ Z₁)) := by
  have hA : ∀ k, O_ring (PowerSeries.coeff k (PowerSeries.C (A : ℂ))) :=
    singlePlace_coeff_C hamb (singlePlace_intCast hamb A)
  have hB : ∀ k, O_ring (PowerSeries.coeff k (PowerSeries.C (B : ℂ))) :=
    singlePlace_coeff_C hamb (singlePlace_intCast hamb B)
  have hXc : ∀ k, O_ring (PowerSeries.coeff k (PowerSeries.C X₁)) := singlePlace_coeff_C hamb hX
  have hYc : ∀ k, O_ring (PowerSeries.coeff k (PowerSeries.C Y₁)) := singlePlace_coeff_C hamb hY
  have hZc : ∀ k, O_ring (PowerSeries.coeff k (PowerSeries.C Z₁)) := singlePlace_coeff_C hamb hZ
  have hXser : ∀ k, O_ring (PowerSeries.coeff k (PowerSeries.X : PowerSeries ℂ)) :=
    singlePlace_coeff_X hamb
  have hneg1 := singlePlace_coeff_neg_one hamb
  have h3 := singlePlace_coeff_three hamb
  have hw := singlePlace_coeff_wSeriesComplex hamb A B
  unfold F2Formal BosmaLenstra.F2
  refine singlePlace_coeff_add hamb ?_ ?_ n
  · refine singlePlace_coeff_mul hamb
      (singlePlace_coeff_add hamb (singlePlace_coeff_mul hamb hYc hw) (singlePlace_coeff_mul hamb hneg1 hZc))
      (singlePlace_coeff_add hamb
        (singlePlace_coeff_add hamb (singlePlace_coeff_mul hamb hYc hneg1)
          (singlePlace_coeff_mul hamb hA
            (singlePlace_coeff_add hamb (singlePlace_coeff_mul hamb hXc hw) (singlePlace_coeff_mul hamb hXser hZc))))
        (singlePlace_coeff_mul hamb (singlePlace_coeff_mul hamb (singlePlace_coeff_mul hamb h3 hB) hZc) hw))
  · refine singlePlace_coeff_mul hamb
      (singlePlace_coeff_add hamb (singlePlace_coeff_mul hamb hXc hneg1) (singlePlace_coeff_mul hamb hXser hYc))
      (singlePlace_coeff_add hamb
        (singlePlace_coeff_mul hamb (singlePlace_coeff_mul hamb h3 hXc) hXser)
        (singlePlace_coeff_mul hamb (singlePlace_coeff_mul hamb hA hZc) hw))

private lemma singlePlace_coeff_lcmUpto_mul_GTrunc {e : ℕ} {O_ring : ℂ → Prop}
    (hamb : SinglePlaceAmbient e O_ring) (A B : ℤ) (N n : ℕ) :
    O_ring (PowerSeries.coeff n (PowerSeries.C (Nat.lcmUpto N : ℂ) * GTruncComplex A B N)) := by
  obtain ⟨P, hP⟩ := lcmUpto_smul_G_trunc_mem_int A B N
  have hEq : PowerSeries.coeff n (PowerSeries.C (Nat.lcmUpto N : ℂ) * GTruncComplex A B N) =
      ((P.coeff n : ℤ) : ℂ) := by
    rw [PowerSeries.coeff_C_mul]
    unfold GTruncComplex
    rw [PowerSeries.coeff_map, Polynomial.coeff_coe]
    have hcoeff := congrArg (fun f : Polynomial ℚ => f.coeff n) hP
    simp only [Polynomial.coeff_map, Int.coe_castRingHom, Polynomial.coeff_smul, smul_eq_mul] at hcoeff
    have hcast : (((P.coeff n : ℤ) : ℚ) : ℂ) = ((P.coeff n : ℤ) : ℂ) := by push_cast; rfl
    rw [← hcast, hcoeff]
    push_cast
    rfl
  rw [hEq]
  exact singlePlace_intCast hamb _

/-- **Condition (3) of `FormalSurjectivityOracle` (Arithmetic Integrality):**
If `lam l, X l, Y l, Z l` all lie in the single-place integral ring `O_ring` (`O_F` for `e = 1`,
`ℤ` for `e = 2`), then every scaled entry of `ev_BL` lies in `O_ring`. -/
theorem concrete_cond3_integrality {e m K d_H : ℕ} {O_ring : ℂ → Prop}
    (hamb : SinglePlaceAmbient e O_ring)
    {v₀ θ H : ℝ} (hv₀ : 0 < v₀) (hθ : 0 < θ) (hH : 0 ≤ H)
    (wR : Fin m → ℝ) (hwR : ∀ i, 0 < wR i)
    (A B : ℤ) (lam X Y Z : Fin K → ℂ)
    (hYZ : ∀ l : Fin K, Y l ≠ 0 ∧ Z l ≠ 0)
    (hlam_O : ∀ l : Fin K, O_ring (lam l))
    (hX_O : ∀ l : Fin K, O_ring (X l))
    (hY_O : ∀ l : Fin K, O_ring (Y l))
    (hZ_O : ∀ l : Fin K, O_ring (Z l))
    (p : Fin m → ℤ) (q : Fin m → ℕ) (hq : ∀ i : Fin m, 0 < q i)
    (N : Fin m → ℕ) (hN : ∀ i : Fin m, wR i / θ < v₀ * ((N i + 1 : ℕ) : ℝ))
    (l : Fin K)
    (j : Fin (weightedSimplex (Fin.cons v₀ (fun i => wR i / θ))
      (Fin.cases hv₀ (fun i => div_pos (hwR i) hθ)) H).card)
    (c : ConcreteBasisIdx m d_H wR hwR H) :
    let I_V := weightedSimplex (Fin.cons v₀ (fun i => wR i / θ))
      (Fin.cases hv₀ (fun i => div_pos (hwR i) hθ)) H
    let e_IV := ivWeightOrderEquiv v₀ θ wR I_V
    let idx := ivJetIdx v₀ θ wR I_V
    let τ : Fin m → PowerSeries ℂ := fun i => (tauSeries A B (N i)).map (Rat.castHom ℂ)
    let ev_BL :=
      (globalJetAuto idx τ (fun l => psiSeries A B (X l) (Y l) (Z l) d_H)).mulVecLin.comp
        (concreteEvFormal wR hwR H A B lam X Y Z p q idx)
    O_ring ((∏ i : Fin m, (q i : ℂ) ^ ((e_IV j).1 i.succ))⁻¹ *
      ev_BL (concreteBasis c) (l, j) *
      (∏ i : Fin m, ((q i : ℂ) * (Nat.lcmUpto (N i) : ℂ)) ^ (basisA c i))) := by
  dsimp only
  let I_V := weightedSimplex (Fin.cons v₀ (fun i => wR i / θ))
    (Fin.cases hv₀ (fun i => div_pos (hwR i) hθ)) H
  let e_IV := ivWeightOrderEquiv v₀ θ wR I_V
  let idx := ivJetIdx v₀ θ wR I_V
  rw [concreteEvBL_eq_coeff hv₀ hθ hH wR hwR A B lam X Y Z hYZ p q N hN c l j]
  unfold blMonomialSeries
  rw [MvPolynomial.coeff_C_mul]
  let α : Fin m → ℕ := (idx j).2
  change O_ring ((∏ i : Fin m, (q i : ℂ) ^ (α i))⁻¹ * _ * _)
  by_cases hle : ∀ i : Fin m, α i ≤ basisA c i
  · rw [ArithmeticLower.mvPoly_coeff_prod_C_add_X_pow _ (basisA c) α hle]
    let scale_c : ℂ :=
      (∏ i : Fin m, (q i : ℂ) ^ (α i))⁻¹ *
      (∏ i : Fin m, ((q i : ℂ) * (Nat.lcmUpto (N i) : ℂ)) ^ (basisA c i))
    have hscale_factor :
        scale_c =
          (∏ i : Fin m, (Nat.lcmUpto (N i) : ℂ) ^ (α i)) *
          (∏ i : Fin m, ((q i : ℂ) * (Nat.lcmUpto (N i) : ℂ)) ^ (basisA c i - α i)) := by
      dsimp only [scale_c]
      rw [← Finset.prod_inv_distrib, ← Finset.prod_mul_distrib, ← Finset.prod_mul_distrib]
      refine Finset.prod_congr rfl fun i _ => ?_
      have hqi : (q i : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (hq i).ne'
      have hsplit : basisA c i = α i + (basisA c i - α i) := (Nat.add_sub_of_le (hle i)).symm
      conv_lhs => rw [hsplit, pow_add, mul_pow]
      field_simp [hqi]
    have hmul_eq :
        (∏ i : Fin m, (q i : ℂ) ^ (α i))⁻¹ *
          PowerSeries.coeff (idx j).1
            (((F0Formal A B (X l) (Y l) (Z l)) ^ basisA0 c *
              (F1Formal A B (X l) (Y l) (Z l)) ^ basisB c *
              (F2Formal A B (X l) (Y l) (Z l)) ^ (d_H - basisA0 c - basisB c)) *
             ∏ i : Fin m,
               ((basisA c i).choose (α i) : PowerSeries ℂ) *
                 (PowerSeries.C (lam l * ((p i : ℂ) / (q i : ℂ))) + GTruncComplex A B (N i)) ^
                   (basisA c i - α i)) *
          (∏ i : Fin m, ((q i : ℂ) * (Nat.lcmUpto (N i) : ℂ)) ^ (basisA c i)) =
        (∏ i : Fin m, (Nat.lcmUpto (N i) : ℂ) ^ (α i)) *
          PowerSeries.coeff (idx j).1
            (((F0Formal A B (X l) (Y l) (Z l)) ^ basisA0 c *
              (F1Formal A B (X l) (Y l) (Z l)) ^ basisB c *
              (F2Formal A B (X l) (Y l) (Z l)) ^ (d_H - basisA0 c - basisB c)) *
             ∏ i : Fin m,
               ((basisA c i).choose (α i) : PowerSeries ℂ) *
                 (PowerSeries.C (lam l * (p i : ℂ) * (Nat.lcmUpto (N i) : ℂ)) +
                   PowerSeries.C (q i : ℂ) *
                     (PowerSeries.C (Nat.lcmUpto (N i) : ℂ) * GTruncComplex A B (N i))) ^
                   (basisA c i - α i)) := by
      have hpull :
          (∏ i : Fin m, (q i : ℂ) ^ (α i))⁻¹ *
            PowerSeries.coeff (idx j).1
              (((F0Formal A B (X l) (Y l) (Z l)) ^ basisA0 c *
                (F1Formal A B (X l) (Y l) (Z l)) ^ basisB c *
                (F2Formal A B (X l) (Y l) (Z l)) ^ (d_H - basisA0 c - basisB c)) *
               ∏ i : Fin m,
                 ((basisA c i).choose (α i) : PowerSeries ℂ) *
                   (PowerSeries.C (lam l * ((p i : ℂ) / (q i : ℂ))) + GTruncComplex A B (N i)) ^
                     (basisA c i - α i)) *
            (∏ i : Fin m, ((q i : ℂ) * (Nat.lcmUpto (N i) : ℂ)) ^ (basisA c i)) =
          (∏ i : Fin m, (Nat.lcmUpto (N i) : ℂ) ^ (α i)) *
            ((∏ i : Fin m, ((q i : ℂ) * (Nat.lcmUpto (N i) : ℂ)) ^ (basisA c i - α i)) *
              PowerSeries.coeff (idx j).1
                (((F0Formal A B (X l) (Y l) (Z l)) ^ basisA0 c *
                  (F1Formal A B (X l) (Y l) (Z l)) ^ basisB c *
                  (F2Formal A B (X l) (Y l) (Z l)) ^ (d_H - basisA0 c - basisB c)) *
                 ∏ i : Fin m,
                   ((basisA c i).choose (α i) : PowerSeries ℂ) *
                     (PowerSeries.C (lam l * ((p i : ℂ) / (q i : ℂ))) + GTruncComplex A B (N i)) ^
                       (basisA c i - α i))) := by
        rw [mul_right_comm, show (∏ i : Fin m, (q i : ℂ) ^ (α i))⁻¹ *
            (∏ i : Fin m, ((q i : ℂ) * (Nat.lcmUpto (N i) : ℂ)) ^ (basisA c i)) = scale_c from rfl,
          hscale_factor, mul_assoc]
      rw [hpull]
      congr 1
      rw [← PowerSeries.coeff_C_mul]
      congr 1
      rw [mul_left_comm]
      congr 1
      rw [map_prod, ← Finset.prod_mul_distrib]
      refine Finset.prod_congr rfl fun i _ => ?_
      have hqi : (q i : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (hq i).ne'
      rw [mul_left_comm]
      congr 1
      rw [map_pow, ← mul_pow]
      congr 1
      rw [mul_add, ← map_mul, map_mul PowerSeries.C (q i : ℂ)]
      refine congr_arg₂ (· + ·) ?_ (mul_assoc _ _ _)
      congr 1
      field_simp [hqi]
    rw [hmul_eq]
    refine singlePlace_mul hamb ?_ ?_
    · exact singlePlace_prod hamb Finset.univ _ fun i _ =>
        singlePlace_pow hamb (singlePlace_natCast hamb _) _
    · refine singlePlace_coeff_mul hamb ?_ ?_ (idx j).1
      · refine singlePlace_coeff_mul hamb
          (singlePlace_coeff_mul hamb
            (singlePlace_coeff_pow hamb (singlePlace_coeff_F0Formal hamb A B (hX_O l) (hY_O l) (hZ_O l)) _)
            (singlePlace_coeff_pow hamb (singlePlace_coeff_F1Formal hamb A B (hX_O l) (hY_O l) (hZ_O l)) _))
          (singlePlace_coeff_pow hamb (singlePlace_coeff_F2Formal hamb A B (hX_O l) (hY_O l) (hZ_O l)) _)
      · refine singlePlace_coeff_prod hamb Finset.univ _ fun i _ => ?_
        refine singlePlace_coeff_mul hamb ?_ ?_
        · intro n
          have : (((basisA c i).choose (α i) : ℕ) : PowerSeries ℂ) =
              PowerSeries.C (((basisA c i).choose (α i) : ℕ) : ℂ) := by simp
          rw [this]
          exact singlePlace_coeff_C hamb (singlePlace_natCast hamb _) n
        · refine singlePlace_coeff_pow hamb ?_ _
          refine singlePlace_coeff_add hamb
            (singlePlace_coeff_C hamb
              (singlePlace_mul hamb (singlePlace_mul hamb (hlam_O l) (singlePlace_intCast hamb (p i)))
                (singlePlace_natCast hamb _)))
            (singlePlace_coeff_mul hamb
              (singlePlace_coeff_C hamb (singlePlace_natCast hamb (q i)))
              (singlePlace_coeff_lcmUpto_mul_GTrunc hamb A B (N i)))
  · rw [mvPoly_coeff_prod_C_add_X_pow_eq_zero _ (basisA c) α hle, mul_zero, map_zero,
      mul_zero, zero_mul]
    exact singlePlace_zero hamb

end Condition3Integrality

/-! ## Section 4: Condition (4) — Analytic `Φ`-Factorization and `G_entire` Row Expansion -/

section AnalyticTaylorAndFactorization

/-- The `n`-th Taylor coefficient of `f : ℂ → ℂ` at `0`: `f^{(n)}(0) / n!`. -/
noncomputable def taylorCoeff (n : ℕ) (f : ℂ → ℂ) : ℂ :=
  iteratedDeriv n f 0 / (Nat.factorial n : ℂ)

/-- The formal Taylor power series of `f : ℂ → ℂ` at `0`. -/
noncomputable def taylorSeriesAtZero (f : ℂ → ℂ) : PowerSeries ℂ :=
  PowerSeries.mk fun n => taylorCoeff n f

@[simp] lemma coeff_taylorSeriesAtZero (n : ℕ) (f : ℂ → ℂ) :
    PowerSeries.coeff n (taylorSeriesAtZero f) = taylorCoeff n f := by
  unfold taylorSeriesAtZero
  exact PowerSeries.coeff_mk n _

@[simp] lemma constantCoeff_taylorSeriesAtZero (f : ℂ → ℂ) :
    PowerSeries.constantCoeff (taylorSeriesAtZero f) = f 0 := by
  rw [← PowerSeries.coeff_zero_eq_constantCoeff, coeff_taylorSeriesAtZero]
  unfold taylorCoeff
  simp

lemma taylorSeriesAtZero_eq_of_eventuallyEq {f g : ℂ → ℂ} (h : f =ᶠ[𝓝 0] g) :
    taylorSeriesAtZero f = taylorSeriesAtZero g := by
  ext n
  simp only [coeff_taylorSeriesAtZero, taylorCoeff]
  rw [h.iteratedDeriv_eq n]

lemma taylorSeriesAtZero_const (c : ℂ) :
    taylorSeriesAtZero (fun _ : ℂ => c) = PowerSeries.C c := by
  ext n
  rw [coeff_taylorSeriesAtZero, PowerSeries.coeff_C]
  unfold taylorCoeff
  cases n with
  | zero => simp
  | succ k => simp [iteratedDeriv_const]

lemma taylorSeriesAtZero_id :
    taylorSeriesAtZero (fun z : ℂ => z) = PowerSeries.X := by
  ext n
  rw [coeff_taylorSeriesAtZero, PowerSeries.coeff_X]
  unfold taylorCoeff
  match n with
  | 0 => simp
  | 1 => simp
  | k + 2 =>
    have h1 : iteratedDeriv (k + 2) (fun z : ℂ => z) 0 = 0 := by
      rw [iteratedDeriv_succ']
      have hd : deriv (fun z : ℂ => z) = fun _ => (1 : ℂ) := deriv_id'
      rw [hd, iteratedDeriv_const]
      simp
    simp [h1]

lemma taylorSeriesAtZero_add {f g : ℂ → ℂ} (hf : AnalyticAt ℂ f 0) (hg : AnalyticAt ℂ g 0) :
    taylorSeriesAtZero (fun z => f z + g z) = taylorSeriesAtZero f + taylorSeriesAtZero g := by
  ext n
  rw [map_add, coeff_taylorSeriesAtZero, coeff_taylorSeriesAtZero, coeff_taylorSeriesAtZero]
  unfold taylorCoeff
  have hcf : ContDiffAt ℂ n f 0 := hf.contDiffAt.of_le le_top
  have hcg : ContDiffAt ℂ n g 0 := hg.contDiffAt.of_le le_top
  change iteratedDeriv n (f + g) 0 / (Nat.factorial n : ℂ) = _
  rw [iteratedDeriv_add hcf hcg, add_div]

lemma taylorSeriesAtZero_neg {f : ℂ → ℂ} :
    taylorSeriesAtZero (fun z => -f z) = -taylorSeriesAtZero f := by
  ext n
  rw [map_neg, coeff_taylorSeriesAtZero, coeff_taylorSeriesAtZero]
  unfold taylorCoeff
  change iteratedDeriv n (-f) 0 / (Nat.factorial n : ℂ) = _
  rw [iteratedDeriv_neg, neg_div]

lemma taylorSeriesAtZero_sub {f g : ℂ → ℂ} (hf : AnalyticAt ℂ f 0) (hg : AnalyticAt ℂ g 0) :
    taylorSeriesAtZero (fun z => f z - g z) = taylorSeriesAtZero f - taylorSeriesAtZero g := by
  have h : (fun z => f z - g z) = (fun z => f z + -g z) := by ext z; ring
  change taylorSeriesAtZero (fun z => f z + (-g) z) = _
  rw [taylorSeriesAtZero_add hf hg.neg]
  change taylorSeriesAtZero f + taylorSeriesAtZero (fun z => -g z) = _
  rw [taylorSeriesAtZero_neg, sub_eq_add_neg]

lemma taylorSeriesAtZero_mul {f g : ℂ → ℂ} (hf : AnalyticAt ℂ f 0) (hg : AnalyticAt ℂ g 0) :
    taylorSeriesAtZero (fun z => f z * g z) = taylorSeriesAtZero f * taylorSeriesAtZero g := by
  ext n
  rw [coeff_taylorSeriesAtZero, PowerSeries.coeff_mul,
    Finset.Nat.sum_antidiagonal_eq_sum_range_succ (fun k l =>
      PowerSeries.coeff k (taylorSeriesAtZero f) * PowerSeries.coeff l (taylorSeriesAtZero g))]
  unfold taylorCoeff
  have hcf : ContDiffAt ℂ n f 0 := hf.contDiffAt.of_le le_top
  have hcg : ContDiffAt ℂ n g 0 := hg.contDiffAt.of_le le_top
  change iteratedDeriv n (f * g) 0 / (Nat.factorial n : ℂ) = _
  rw [iteratedDeriv_mul hcf hcg, Finset.sum_div]
  refine Finset.sum_congr rfl fun k hk => ?_
  have hkn : k ≤ n := Nat.le_of_lt_succ (Finset.mem_range.mp hk)
  simp only [coeff_taylorSeriesAtZero, taylorCoeff]
  have hchoose : (Nat.choose n k : ℂ) * (Nat.factorial k : ℂ) * (Nat.factorial (n - k) : ℂ) =
      (Nat.factorial n : ℂ) := by
    exact_mod_cast Nat.choose_mul_factorial_mul_factorial hkn
  have hfk : (Nat.factorial k : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero k)
  have hfnk : (Nat.factorial (n - k) : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero (n - k))
  have hfn : (Nat.factorial n : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero n)
  have hch : (Nat.choose n k : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.choose_pos hkn).ne'
  rw [← hchoose]
  field_simp [hfk, hfnk, hfn, hch]

lemma taylorSeriesAtZero_pow {f : ℂ → ℂ} (hf : AnalyticAt ℂ f 0) (k : ℕ) :
    taylorSeriesAtZero (fun z => (f z) ^ k) = (taylorSeriesAtZero f) ^ k := by
  induction k with
  | zero =>
    simpa using taylorSeriesAtZero_const 1
  | succ k ih =>
    have hpow : (fun z => (f z) ^ (k + 1)) = fun z => (f z) ^ k * f z := by
      ext z; exact pow_succ (f z) k
    have hfk : AnalyticAt ℂ (fun z => (f z) ^ k) 0 := hf.pow k
    rw [hpow, pow_succ, taylorSeriesAtZero_mul hfk hf, ih]

lemma taylorSeriesAtZero_finset_sum {ι : Type*} (s : Finset ι) (f : ι → ℂ → ℂ)
    (hf : ∀ i ∈ s, AnalyticAt ℂ (f i) 0) :
    taylorSeriesAtZero (fun z => ∑ i ∈ s, f i z) = ∑ i ∈ s, taylorSeriesAtZero (f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using taylorSeriesAtZero_const 0
  | insert a s ha ih =>
    have h1 : (fun z => ∑ i ∈ insert a s, f i z) = fun z => f a z + ∑ i ∈ s, f i z := by
      ext z; exact Finset.sum_insert ha
    have hsum_an : AnalyticAt ℂ (fun z => ∑ i ∈ s, f i z) 0 := by
      have : (fun z => ∑ i ∈ s, f i z) = ∑ i ∈ s, f i := by ext z; simp
      rw [this]
      exact Finset.analyticAt_sum s (fun i hi => hf i (Finset.mem_insert_of_mem hi))
    rw [h1, Finset.sum_insert ha, taylorSeriesAtZero_add (hf a (Finset.mem_insert_self _ _)) hsum_an,
      ih (fun i hi => hf i (Finset.mem_insert_of_mem hi))]

lemma taylorSeriesAtZero_finset_prod {ι : Type*} (s : Finset ι) (f : ι → ℂ → ℂ)
    (hf : ∀ i ∈ s, AnalyticAt ℂ (f i) 0) :
    taylorSeriesAtZero (fun z => ∏ i ∈ s, f i z) = ∏ i ∈ s, taylorSeriesAtZero (f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using taylorSeriesAtZero_const 1
  | insert a s ha ih =>
    have h1 : (fun z => ∏ i ∈ insert a s, f i z) = fun z => f a z * ∏ i ∈ s, f i z := by
      ext z; exact Finset.prod_insert ha
    have hprod_an : AnalyticAt ℂ (fun z => ∏ i ∈ s, f i z) 0 := by
      have : (fun z => ∏ i ∈ s, f i z) = ∏ i ∈ s, f i := by ext z; simp
      rw [this]
      exact Finset.analyticAt_prod s (fun i hi => hf i (Finset.mem_insert_of_mem hi))
    rw [h1, Finset.prod_insert ha, taylorSeriesAtZero_mul (hf a (Finset.mem_insert_self _ _)) hprod_an,
      ih (fun i hi => hf i (Finset.mem_insert_of_mem hi))]

lemma taylorSeriesAtZero_eq_of_hasFPowerSeriesOnBall {f : ℂ → ℂ} {c : ℕ → ℂ} {r : ENNReal}
    (hfp : HasFPowerSeriesOnBall f (FormalMultilinearSeries.ofScalars ℂ c) 0 r) :
    taylorSeriesAtZero f = PowerSeries.mk c := by
  ext n
  rw [coeff_taylorSeriesAtZero, PowerSeries.coeff_mk]
  unfold taylorCoeff
  have hfac := hfp.factorial_smul 1 n
  simp only [iteratedFDeriv_apply_eq_iteratedDeriv_mul_prod, Finset.prod_const_one,
    FormalMultilinearSeries.ofScalars_apply_eq, one_pow, smul_eq_mul, mul_one, one_mul] at hfac
  have hfn : (Nat.factorial n : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero n)
  rw [← hfac, nsmul_eq_mul, mul_div_cancel_left₀ _ hfn]

lemma taylorSeriesAtZero_wFun (A B : ℤ) :
    taylorSeriesAtZero (wFun A B) = wSeriesComplex A B := by
  rw [taylorSeriesAtZero_eq_of_hasFPowerSeriesOnBall (hasFPowerSeriesOnBall_wFun A B)]
  ext n
  rw [PowerSeries.coeff_mk]
  unfold wSeriesComplex
  rw [PowerSeries.coeff_map, FormalGroup.coeff_wSeries]
  rfl

lemma taylorSeriesAtZero_ellFun (A B : ℤ) :
    taylorSeriesAtZero (ellFun A B) = ellSeriesComplex A B := by
  rw [taylorSeriesAtZero_eq_of_hasFPowerSeriesOnBall (hasFPowerSeriesOnBall_ellFun A B)]
  ext n
  rw [PowerSeries.coeff_mk]
  unfold ellSeriesComplex
  rw [PowerSeries.coeff_map]
  rfl

lemma hasFPowerSeriesOnBall_tauFun (A B : ℤ) (N : ℕ) :
    HasFPowerSeriesOnBall (tauFun A B N)
      (FormalMultilinearSeries.ofScalars ℂ fun n =>
        ((PowerSeries.coeff n (tauSeries A B N) : ℚ) : ℂ))
      0 (ENNReal.ofReal (rE A B)) := by
  have hcoeff_eq : ∀ n : ℕ,
      ((PowerSeries.coeff n (tauSeries A B N) : ℚ) : ℂ) =
        if n ≤ N then 0 else -((PowerSeries.coeff n (FormalGroup.ellSeries A B) : ℚ) : ℂ) := by
    intro n
    by_cases hn : n ≤ N
    · simp [hn, coeff_tauSeries_eq_zero A B N n hn]
    · simp only [hn, ↓reduceIte]
      unfold tauSeries
      rw [map_sub, Polynomial.coeff_coe]
      have h0 : (G_trunc A B N).coeff n = 0 := by
        rw [coeff_G_trunc]
        have hnot : ¬ (1 ≤ n ∧ n ≤ N) := by omega
        simp [hnot]
      rw [h0, zero_sub, Rat.cast_neg]
  have hbound : ∀ n : ℕ, ‖((PowerSeries.coeff n (tauSeries A B N) : ℚ) : ℂ)‖ ≤ (ellMajorant A B) ^ n := by
    intro n
    rw [hcoeff_eq n]
    split_ifs
    · simp [pow_nonneg (ellMajorant_pos A B).le]
    · rw [norm_neg, Complex.norm_ratCast]
      exact abs_coeff_ellSeries_le A B n
  have hfp := hasFPowerSeriesOnBall_of_geom_bound (ellMajorant_pos A B) hbound (rE_pos A B)
    (by rw [rE_mul_ellMajorant]; norm_num)
  refine hfp.congr fun z hz => ?_
  have hz_ball : z ∈ Metric.ball (0 : ℂ) (rE A B) := by rwa [Metric.eball_ofReal] at hz
  have hsum_ell := (summable_norm_ellFun A B hz_ball).of_norm
  unfold tauFun
  have hsplit := hsum_ell.sum_add_tsum_nat_add (N + 1)
  have hsum_tau : Summable (fun n : ℕ => ((PowerSeries.coeff n (tauSeries A B N) : ℚ) : ℂ) * z ^ n) := by
    have hnorm := summable_norm_of_geom_bound (ellMajorant_pos A B) hbound (by
      rw [Metric.mem_ball, dist_zero_right] at hz_ball
      calc ‖z‖ * ellMajorant A B < rE A B * ellMajorant A B :=
            mul_lt_mul_of_pos_right hz_ball (ellMajorant_pos A B)
        _ = 1 / 2 := rE_mul_ellMajorant A B
        _ < 1 := by norm_num)
    exact hnorm.of_norm
  have hsplit_tau := hsum_tau.sum_add_tsum_nat_add (N + 1)
  have hhead : ∑ i ∈ Finset.range (N + 1),
      ((PowerSeries.coeff i (tauSeries A B N) : ℚ) : ℂ) * z ^ i = 0 := by
    refine Finset.sum_eq_zero fun i hi => ?_
    have hi_le : i ≤ N := Nat.le_of_lt_succ (Finset.mem_range.mp hi)
    simp [hcoeff_eq i, hi_le]
  rw [hhead, zero_add] at hsplit_tau
  dsimp only
  rw [← hsplit_tau, ← tsum_neg]
  congr 1; ext n
  have hgt : ¬ (n + (N + 1) ≤ N) := by omega
  simp only [hcoeff_eq (n + (N + 1)), hgt, ↓reduceIte]
  have hadd : n + (N + 1) = n + N + 1 := by omega
  rw [hadd]
  ring

lemma analyticOnNhd_tauFun (A B : ℤ) (N : ℕ) :
    AnalyticOnNhd ℂ (tauFun A B N) (Metric.ball 0 (rE A B)) := by
  have h := (hasFPowerSeriesOnBall_tauFun A B N).analyticOnNhd
  rwa [Metric.eball_ofReal] at h

lemma taylorSeriesAtZero_tauFun (A B : ℤ) (N : ℕ) :
    taylorSeriesAtZero (tauFun A B N) = (tauSeries A B N).map (Rat.castHom ℂ) := by
  rw [taylorSeriesAtZero_eq_of_hasFPowerSeriesOnBall (hasFPowerSeriesOnBall_tauFun A B N)]
  ext n
  rw [PowerSeries.coeff_mk, PowerSeries.coeff_map]
  rfl

lemma taylorSeriesAtZero_F0_fun (A B : ℤ) (X₁ Y₁ Z₁ : ℂ) :
    taylorSeriesAtZero (F0_fun A B X₁ Y₁ Z₁) = F0Formal A B X₁ Y₁ Z₁ := by
  have hw : AnalyticAt ℂ (wFun A B) 0 := analyticOnNhd_wFun A B 0 (Metric.mem_ball_self (rE_pos A B))
  have hid : AnalyticAt ℂ (fun z : ℂ => z) 0 := analyticAt_id
  have hc : ∀ c : ℂ, AnalyticAt ℂ (fun _ : ℂ => c) 0 := fun _ => analyticAt_const
  unfold F0_fun F0Formal BosmaLenstra.F0
  have h_sub : ∀ {f g : ℂ → ℂ}, AnalyticAt ℂ f 0 → AnalyticAt ℂ g 0 →
      taylorSeriesAtZero (fun z => f z - g z) = taylorSeriesAtZero f - taylorSeriesAtZero g :=
    fun hf hg => taylorSeriesAtZero_sub hf hg
  have h_add : ∀ {f g : ℂ → ℂ}, AnalyticAt ℂ f 0 → AnalyticAt ℂ g 0 →
      taylorSeriesAtZero (fun z => f z + g z) = taylorSeriesAtZero f + taylorSeriesAtZero g :=
    fun hf hg => taylorSeriesAtZero_add hf hg
  have h_mul : ∀ {f g : ℂ → ℂ}, AnalyticAt ℂ f 0 → AnalyticAt ℂ g 0 →
      taylorSeriesAtZero (fun z => f z * g z) = taylorSeriesAtZero f * taylorSeriesAtZero g :=
    fun hf hg => taylorSeriesAtZero_mul hf hg
  repeat (first
    | rw [h_add (by fun_prop) (by fun_prop)]
    | rw [h_sub (by fun_prop) (by fun_prop)]
    | rw [h_mul (by fun_prop) (by fun_prop)])
  simp only [taylorSeriesAtZero_const, taylorSeriesAtZero_id, taylorSeriesAtZero_wFun,
    map_neg, map_one, map_ofNat, map_pow]

lemma taylorSeriesAtZero_F1_fun (A B : ℤ) (X₁ Y₁ Z₁ : ℂ) :
    taylorSeriesAtZero (F1_fun A B X₁ Y₁ Z₁) = F1Formal A B X₁ Y₁ Z₁ := by
  have hw : AnalyticAt ℂ (wFun A B) 0 := analyticOnNhd_wFun A B 0 (Metric.mem_ball_self (rE_pos A B))
  unfold F1_fun F1Formal BosmaLenstra.F1
  have h_sub : ∀ {f g : ℂ → ℂ}, AnalyticAt ℂ f 0 → AnalyticAt ℂ g 0 →
      taylorSeriesAtZero (fun z => f z - g z) = taylorSeriesAtZero f - taylorSeriesAtZero g :=
    fun hf hg => taylorSeriesAtZero_sub hf hg
  have h_add : ∀ {f g : ℂ → ℂ}, AnalyticAt ℂ f 0 → AnalyticAt ℂ g 0 →
      taylorSeriesAtZero (fun z => f z + g z) = taylorSeriesAtZero f + taylorSeriesAtZero g :=
    fun hf hg => taylorSeriesAtZero_add hf hg
  have h_mul : ∀ {f g : ℂ → ℂ}, AnalyticAt ℂ f 0 → AnalyticAt ℂ g 0 →
      taylorSeriesAtZero (fun z => f z * g z) = taylorSeriesAtZero f * taylorSeriesAtZero g :=
    fun hf hg => taylorSeriesAtZero_mul hf hg
  repeat (first
    | rw [h_add (by fun_prop) (by fun_prop)]
    | rw [h_sub (by fun_prop) (by fun_prop)]
    | rw [h_mul (by fun_prop) (by fun_prop)])
  simp only [taylorSeriesAtZero_const, taylorSeriesAtZero_id, taylorSeriesAtZero_wFun,
    map_neg, map_one, map_ofNat, map_pow]

lemma taylorSeriesAtZero_F2_fun (A B : ℤ) (X₁ Y₁ Z₁ : ℂ) :
    taylorSeriesAtZero (F2_fun A B X₁ Y₁ Z₁) = F2Formal A B X₁ Y₁ Z₁ := by
  have hw : AnalyticAt ℂ (wFun A B) 0 := analyticOnNhd_wFun A B 0 (Metric.mem_ball_self (rE_pos A B))
  unfold F2_fun F2Formal BosmaLenstra.F2
  have h_add : ∀ {f g : ℂ → ℂ}, AnalyticAt ℂ f 0 → AnalyticAt ℂ g 0 →
      taylorSeriesAtZero (fun z => f z + g z) = taylorSeriesAtZero f + taylorSeriesAtZero g :=
    fun hf hg => taylorSeriesAtZero_add hf hg
  have h_mul : ∀ {f g : ℂ → ℂ}, AnalyticAt ℂ f 0 → AnalyticAt ℂ g 0 →
      taylorSeriesAtZero (fun z => f z * g z) = taylorSeriesAtZero f * taylorSeriesAtZero g :=
    fun hf hg => taylorSeriesAtZero_mul hf hg
  repeat (first
    | rw [h_add (by fun_prop) (by fun_prop)]
    | rw [h_mul (by fun_prop) (by fun_prop)])
  simp only [taylorSeriesAtZero_const, taylorSeriesAtZero_id, taylorSeriesAtZero_wFun,
    map_neg, map_one, map_ofNat]

/-- Uniform bound `‖ellFun A B z‖ ≤ 2` on `‖z‖ ≤ rE A B`. -/
theorem norm_ellFun_le_two (A B : ℤ) {z : ℂ} (hz : ‖z‖ ≤ rE A B) :
    ‖ellFun A B z‖ ≤ 2 := by
  unfold ellFun
  have hgeom : Summable fun n : ℕ => ((1 / 2 : ℝ)) ^ n :=
    summable_geometric_of_lt_one (by positivity) (by norm_num)
  have hle : ∀ n : ℕ,
      ‖((PowerSeries.coeff n (FormalGroup.ellSeries A B) : ℚ) : ℂ) * z ^ n‖ ≤ ((1 / 2 : ℝ)) ^ n := by
    intro n
    rw [norm_mul, Complex.norm_ratCast, norm_pow]
    calc |((PowerSeries.coeff n (FormalGroup.ellSeries A B) : ℚ) : ℝ)| * ‖z‖ ^ n
        ≤ (ellMajorant A B) ^ n * (rE A B) ^ n :=
          mul_le_mul (abs_coeff_ellSeries_le A B n) (pow_le_pow_left₀ (norm_nonneg z) hz n)
            (pow_nonneg (norm_nonneg z) n) (pow_nonneg (ellMajorant_pos A B).le n)
      _ = (rE A B * ellMajorant A B) ^ n := by rw [← mul_pow, mul_comm]
      _ = ((1 / 2 : ℝ)) ^ n := by rw [rE_mul_ellMajorant A B]
  have hsum : Summable fun n : ℕ =>
      ‖((PowerSeries.coeff n (FormalGroup.ellSeries A B) : ℚ) : ℂ) * z ^ n‖ :=
    Summable.of_nonneg_of_le (fun _ => norm_nonneg _) hle hgeom
  calc ‖∑' n : ℕ, ((PowerSeries.coeff n (FormalGroup.ellSeries A B) : ℚ) : ℂ) * z ^ n‖
      ≤ ∑' n : ℕ, ‖((PowerSeries.coeff n (FormalGroup.ellSeries A B) : ℚ) : ℂ) * z ^ n‖ :=
        norm_tsum_le_tsum_norm hsum
    _ ≤ ∑' n : ℕ, ((1 / 2 : ℝ)) ^ n := hsum.tsum_le_tsum hle hgeom
    _ = (1 - (1 / 2 : ℝ))⁻¹ := tsum_geometric_of_lt_one (by positivity) (by norm_num)
    _ = 2 := by norm_num

/-- **Exact `tsum` Taylor expansion of `G ∘ w` at `0`** for any entire function `G : ℂ → ℂ`
and any `w : ℂ → ℂ` analytic on `Metric.ball 0 r` (`0 < r`). -/
theorem taylorCoeff_comp_entire {G w : ℂ → ℂ} {ρ M : ℝ}
    (hG : Differentiable ℂ G)
    (hρ : 0 < ρ) (hM : 1 ≤ M)
    (hw_diff : DiffContOnCl ℂ w (Metric.ball 0 ρ))
    (hw_bound : ∀ z ∈ Metric.sphere (0 : ℂ) ρ, ‖w z‖ ≤ M)
    (n : ℕ) :
    taylorCoeff n (fun z => G (w z)) =
      ∑' k : ℕ, taylorCoeff n (fun z => (w z) ^ k) * taylorCoeff k G := by
  -- Step 1: Bound G on the sphere of radius 4 * M
  have h4M_pos : 0 < 4 * M := by positivity
  have hcomp : IsCompact (Metric.sphere (0 : ℂ) (4 * M)) := isCompact_sphere 0 (4 * M)
  obtain ⟨C_G, hC_G⟩ := hcomp.exists_bound_of_continuousOn hG.continuous.continuousOn
  let C_G' : ℝ := max 1 C_G
  have hC_G'_pos : 0 < C_G' := lt_of_lt_of_le zero_lt_one (le_max_left _ _)
  have hG_coeff : ∀ k : ℕ, ‖taylorCoeff k G‖ ≤ C_G' * (4 * M) ^ (-(k : ℤ)) := by
    intro k
    have hdiff : DiffContOnCl ℂ G (Metric.ball 0 (4 * M)) := hG.diffContOnCl
    exact norm_iteratedDeriv_div_factorial_le h4M_pos hdiff
      (fun z hz => (hC_G z hz).trans (le_max_right _ _)) k
  -- Step 2: Global Taylor series of G: G(u) = ∑' k, taylorCoeff k G * u ^ k
  have hG_tsum : ∀ u : ℂ, HasSum (fun k : ℕ => taylorCoeff k G * u ^ k) (G u) := by
    intro u
    let Rnn : NNReal := ⟨‖u‖ + 1, by positivity⟩
    have hR : (0 : ℝ) < (Rnn : ℝ) := by change 0 < ‖u‖ + 1; positivity
    have hfp := hG.hasFPowerSeriesOnBall (z := 0) (R := Rnn) hR
    have hcoeff_eq : ∀ k : ℕ,
        (cauchyPowerSeries G 0 Rnn k (fun _ => 1)) = taylorCoeff k G := by
      intro k
      have hfac := hfp.factorial_smul 1 k
      rw [iteratedFDeriv_apply_eq_iteratedDeriv_mul_prod, Finset.prod_const_one, one_smul] at hfac
      have hfk : (Nat.factorial k : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero k)
      unfold taylorCoeff
      rw [← hfac, nsmul_eq_mul, mul_div_cancel_left₀ _ hfk]
    have hsum : HasSum (fun k => cauchyPowerSeries G 0 Rnn k fun _ => u) (G u) := by simpa [zero_add] using hfp.hasSum (y := u) (by simp)
    refine hsum.congr_fun fun k => ?_
    have h1 : cauchyPowerSeries G 0 Rnn k (fun _ => u) =
        u ^ k * cauchyPowerSeries G 0 Rnn k (fun _ => 1) := by
      simp [Finset.prod_const, Finset.card_univ, Fintype.card_fin]
    rw [h1, hcoeff_eq k, mul_comm]
  -- Step 3: Bound the tail ‖G(w z) - ∑ k < N, taylorCoeff k G * (w z)^k‖ on sphere 0 ρ
  have hw_coeff : ∀ k : ℕ, ‖taylorCoeff n (fun z => (w z) ^ k)‖ ≤ M ^ k * ρ ^ (-(n : ℤ)) := by
    intro k
    refine norm_iteratedDeriv_div_factorial_le hρ ⟨hw_diff.differentiableOn.pow k, hw_diff.continuousOn.pow k⟩ (fun z hz => ?_) n
    change ‖(w z) ^ k‖ ≤ M ^ k
    rw [norm_pow]
    exact pow_le_pow_left₀ (norm_nonneg _) (hw_bound z hz) k
  have hterm_norm : ∀ k : ℕ,
      ‖taylorCoeff n (fun z => (w z) ^ k) * taylorCoeff k G‖ ≤
        (C_G' * ρ ^ (-(n : ℤ))) * (1 / 4 : ℝ) ^ k := by
    intro k
    rw [norm_mul]
    calc ‖taylorCoeff n (fun z => (w z) ^ k)‖ * ‖taylorCoeff k G‖
        ≤ (M ^ k * ρ ^ (-(n : ℤ))) * (C_G' * (4 * M) ^ (-(k : ℤ))) :=
          mul_le_mul (hw_coeff k) (hG_coeff k) (norm_nonneg _) (by positivity)
      _ = (C_G' * ρ ^ (-(n : ℤ))) * (M ^ k * (4 * M) ^ (-(k : ℤ))) := by ring
      _ = (C_G' * ρ ^ (-(n : ℤ))) * (1 / 4 : ℝ) ^ k := by
          congr 1
          rw [zpow_neg, zpow_natCast, mul_pow, one_div_pow]
          have hMne : M ≠ 0 := by linarith
          field_simp [hMne]
  have hsummable : Summable fun k : ℕ => taylorCoeff n (fun z => (w z) ^ k) * taylorCoeff k G := by
    refine Summable.of_norm ?_
    exact Summable.of_nonneg_of_le (fun _ => norm_nonneg _) hterm_norm
      ((summable_geometric_of_lt_one (by positivity) (by norm_num)).mul_left _)
  -- Step 4: Show partial sums converge to taylorCoeff n (G ∘ w)
  have htend : Tendsto (fun N : ℕ => ∑ k ∈ Finset.range N,
      taylorCoeff n (fun z => (w z) ^ k) * taylorCoeff k G)
      atTop (𝓝 (taylorCoeff n (fun z => G (w z)))) := by
    rw [Metric.tendsto_atTop]
    intro ε hε
    have hconst_pos : 0 < C_G' * (4 / 3 : ℝ) * ρ ^ (-(n : ℤ)) := by positivity
    have hgeom_tend : Tendsto (fun N : ℕ => (C_G' * (4 / 3 : ℝ) * ρ ^ (-(n : ℤ))) * (1 / 4 : ℝ) ^ N)
        atTop (𝓝 0) := by
      simpa using (tendsto_pow_atTop_nhds_zero_of_lt_one (by positivity : (0 : ℝ) ≤ 1 / 4)
        (by norm_num : (1 / 4 : ℝ) < 1)).const_mul (C_G' * (4 / 3 : ℝ) * ρ ^ (-(n : ℤ)))
    rw [Metric.tendsto_atTop] at hgeom_tend
    obtain ⟨N₀, hN₀⟩ := hgeom_tend ε hε
    refine ⟨N₀, fun N hN => ?_⟩
    rw [dist_eq_norm, norm_sub_rev]
    let rem : ℂ → ℂ := fun z => G (w z) - ∑ k ∈ Finset.range N, taylorCoeff k G * (w z) ^ k
    have hrem_diff : DiffContOnCl ℂ rem (Metric.ball 0 ρ) := by
      refine (hG.comp_diffContOnCl hw_diff).sub ?_
      refine ⟨DifferentiableOn.fun_sum fun k _ => (hw_diff.differentiableOn.pow k).const_mul _,
        continuousOn_finsetSum _ fun k _ => (hw_diff.continuousOn.pow k).const_mul _⟩
    have hrem_coeff : taylorCoeff n rem =
        taylorCoeff n (fun z => G (w z)) -
          ∑ k ∈ Finset.range N, taylorCoeff n (fun z => (w z) ^ k) * taylorCoeff k G := by
      have hw_an : AnalyticAt ℂ w 0 :=
        hw_diff.differentiableOn.analyticAt (Metric.isOpen_ball.mem_nhds (Metric.mem_ball_self hρ))
      have hGw_an : AnalyticAt ℂ (fun z => G (w z)) 0 := (hG.analyticAt (w 0)).comp hw_an
      have hsum_an : AnalyticAt ℂ (fun z => ∑ k ∈ Finset.range N, taylorCoeff k G * (w z) ^ k) 0 := by
        have hfin : (fun z => ∑ k ∈ Finset.range N, taylorCoeff k G * (w z) ^ k) =
            ∑ k ∈ Finset.range N, fun z => taylorCoeff k G * (w z) ^ k := by ext z; simp
        rw [hfin]
        exact Finset.analyticAt_sum _ fun k _ => analyticAt_const.mul (hw_an.pow k)
      have hts : taylorSeriesAtZero rem =
          taylorSeriesAtZero (fun z => G (w z)) -
            ∑ k ∈ Finset.range N, PowerSeries.C (taylorCoeff k G) * taylorSeriesAtZero (fun z => (w z) ^ k) := by
        unfold rem
        rw [taylorSeriesAtZero_sub hGw_an hsum_an,
          taylorSeriesAtZero_finset_sum (Finset.range N)
            (fun k z => taylorCoeff k G * (w z) ^ k)
            (fun k _ => analyticAt_const.mul (hw_an.pow k))]
        congr 1
        refine Finset.sum_congr rfl fun k _ => ?_
        have hwk : AnalyticAt ℂ (fun z => (w z) ^ k) 0 := hw_an.pow k
        rw [taylorSeriesAtZero_mul analyticAt_const hwk, taylorSeriesAtZero_const]
      have hcoeff := congrArg (PowerSeries.coeff n) hts
      simp only [coeff_taylorSeriesAtZero, map_sub, map_sum, PowerSeries.coeff_C_mul] at hcoeff
      rw [hcoeff]
      congr 1
      refine Finset.sum_congr rfl fun k _ => mul_comm _ _
    have hrem_sphere : ∀ z ∈ Metric.sphere (0 : ℂ) ρ,
        ‖rem z‖ ≤ (C_G' * (4 / 3 : ℝ)) * (1 / 4 : ℝ) ^ N := by
      intro z hz
      have hz_M : ‖w z‖ ≤ M := hw_bound z hz
      have hsum_z := hG_tsum (w z)
      have hterm_z : ∀ k : ℕ, ‖taylorCoeff k G * (w z) ^ k‖ ≤ C_G' * (1 / 4 : ℝ) ^ k := by
        intro k
        rw [norm_mul, norm_pow]
        calc ‖taylorCoeff k G‖ * ‖w z‖ ^ k
            ≤ (C_G' * (4 * M) ^ (-(k : ℤ))) * M ^ k :=
              mul_le_mul (hG_coeff k) (pow_le_pow_left₀ (norm_nonneg _) hz_M k)
                (pow_nonneg (norm_nonneg _) k) (by positivity)
          _ = C_G' * (M ^ k * (4 * M) ^ (-(k : ℤ))) := by ring
          _ = C_G' * (1 / 4 : ℝ) ^ k := by
              congr 1
              rw [zpow_neg, zpow_natCast, mul_pow, one_div_pow]
              have hMne : M ≠ 0 := by linarith
              field_simp [hMne]
      have hnorm_sum_z : Summable fun k : ℕ => ‖taylorCoeff k G * (w z) ^ k‖ :=
        Summable.of_nonneg_of_le (fun _ => norm_nonneg _) hterm_z
          ((summable_geometric_of_lt_one (by positivity) (by norm_num)).mul_left C_G')
      have htail_eq : rem z = ∑' k : ℕ, taylorCoeff (k + N) G * (w z) ^ (k + N) := by
        have hsplit := hsum_z.summable.sum_add_tsum_nat_add N
        rw [hsum_z.tsum_eq] at hsplit
        unfold rem
        linear_combination -hsplit
      rw [htail_eq]
      have htail_norm : Summable fun k : ℕ => ‖taylorCoeff (k + N) G * (w z) ^ (k + N)‖ :=
        (summable_nat_add_iff N).mpr hnorm_sum_z
      have htail_geom : Summable fun k : ℕ => (C_G' * (1 / 4 : ℝ) ^ N) * (1 / 4 : ℝ) ^ k :=
        (summable_geometric_of_lt_one (by positivity) (by norm_num)).mul_left _
      calc ‖∑' k : ℕ, taylorCoeff (k + N) G * (w z) ^ (k + N)‖
          ≤ ∑' k : ℕ, ‖taylorCoeff (k + N) G * (w z) ^ (k + N)‖ := norm_tsum_le_tsum_norm htail_norm
        _ ≤ ∑' k : ℕ, (C_G' * (1 / 4 : ℝ) ^ N) * (1 / 4 : ℝ) ^ k := by
            refine htail_norm.tsum_le_tsum (fun k => ?_) htail_geom
            calc ‖taylorCoeff (k + N) G * (w z) ^ (k + N)‖
                ≤ C_G' * (1 / 4 : ℝ) ^ (k + N) := hterm_z (k + N)
              _ = (C_G' * (1 / 4 : ℝ) ^ N) * (1 / 4 : ℝ) ^ k := by rw [pow_add]; ring
        _ = (C_G' * (1 / 4 : ℝ) ^ N) * ∑' k : ℕ, (1 / 4 : ℝ) ^ k := tsum_mul_left
        _ = (C_G' * (1 / 4 : ℝ) ^ N) * (1 - (1 / 4 : ℝ))⁻¹ := by
            rw [tsum_geometric_of_lt_one (by positivity) (by norm_num)]
        _ = (C_G' * (4 / 3 : ℝ)) * (1 / 4 : ℝ) ^ N := by ring
    have hbd := norm_iteratedDeriv_div_factorial_le hρ hrem_diff hrem_sphere n
    rw [← hrem_coeff]
    have hlt := hN₀ N hN
    rw [Real.dist_eq, sub_zero, abs_of_nonneg (by positivity)] at hlt
    calc ‖taylorCoeff n rem‖
        ≤ (C_G' * (4 / 3 : ℝ)) * (1 / 4 : ℝ) ^ N * ρ ^ (-(n : ℤ)) := hbd
      _ = (C_G' * (4 / 3 : ℝ) * ρ ^ (-(n : ℤ))) * (1 / 4 : ℝ) ^ N := by ring
      _ < ε := hlt
  exact (hsummable.hasSum_iff_tendsto_nat.mpr htend).tsum_eq.symm

end AnalyticTaylorAndFactorization

section AnalyticRowExpansion

/-! ### Part 4b: Binomial Expansion of `∏_i C(a_i, α_i) (w + ε_i)^{a_i - α_i}` -/

/-- Single-variable trinomial/Vandermonde binomial expansion:
`C(a, α) * (w + ε)^{a - α} = ∑ s ∈ range (M + 1), (C(α + s, α) * ε^s) * (C(a, α + s) * w^{a - (α + s)})`
for any `M ≥ a`. Works uniformly for both `α ≤ a` and `a < α`. -/
lemma choose_mul_add_pow_eq_sum (a α M : ℕ) (haM : a ≤ M) (w ε : ℂ) :
    (Nat.choose a α : ℂ) * (w + ε) ^ (a - α) =
      ∑ s ∈ Finset.range (M + 1),
        ((Nat.choose (α + s) α : ℂ) * ε ^ s) *
        ((Nat.choose a (α + s) : ℂ) * w ^ (a - (α + s))) := by
  by_cases hle : α ≤ a
  · rw [add_comm w ε, add_pow, Finset.mul_sum]
    have hsub : Finset.range (a - α + 1) ⊆ Finset.range (M + 1) :=
      Finset.range_mono (by omega)
    rw [← Finset.sum_subset hsub]
    · refine Finset.sum_congr rfl fun s hs => ?_
      have hs_le : s ≤ a - α := Nat.le_of_lt_succ (Finset.mem_range.mp hs)
      have hchoose_nat : Nat.choose a α * Nat.choose (a - α) s =
          Nat.choose (α + s) α * Nat.choose a (α + s) := by
        have h1 := Nat.choose_mul (n := a) (k := α + s) (s := α) (by omega)
        have h2 : α + s - α = s := Nat.add_sub_cancel_left α s
        rw [h2] at h1
        linarith
      have hchoose_C : (Nat.choose a α : ℂ) * (Nat.choose (a - α) s : ℂ) =
          (Nat.choose (α + s) α : ℂ) * (Nat.choose a (α + s) : ℂ) := by
        exact_mod_cast hchoose_nat
      have hexp : a - α - s = a - (α + s) := by omega
      rw [hexp]
      calc (Nat.choose a α : ℂ) * (ε ^ s * w ^ (a - (α + s)) * (Nat.choose (a - α) s : ℂ))
          = ((Nat.choose a α : ℂ) * (Nat.choose (a - α) s : ℂ)) * ε ^ s * w ^ (a - (α + s)) := by ring
        _ = ((Nat.choose (α + s) α : ℂ) * (Nat.choose a (α + s) : ℂ)) * ε ^ s * w ^ (a - (α + s)) := by
            rw [hchoose_C]
        _ = ((Nat.choose (α + s) α : ℂ) * ε ^ s) * ((Nat.choose a (α + s) : ℂ) * w ^ (a - (α + s))) := by
            ring
    · intro s _ hs_not
      have hgt : a < α + s := by
        simp only [Finset.mem_range, not_lt] at hs_not
        omega
      rw [Nat.choose_eq_zero_of_lt hgt]
      simp
  · have hgt : a < α := Nat.lt_of_not_ge hle
    rw [Nat.choose_eq_zero_of_lt hgt, Nat.cast_zero, zero_mul]
    symm
    refine Finset.sum_eq_zero fun s _ => ?_
    rw [Nat.choose_eq_zero_of_lt (by omega : a < α + s)]
    simp

/-- Multi-variable product binomial expansion over `weightedSimplex wR hwR H`:
whenever `∑ i, wR i * (a i : ℝ) ≤ H`,
`∏ i, C(a i, α i) * (w + ε i)^{a i - α i}` expands as a sum over `s ∈ weightedSimplex wR hwR H`. -/
lemma prod_choose_mul_add_pow_eq_sum_simplex {m : ℕ}
    (wR : Fin m → ℝ) (hwR : ∀ i, 0 < wR i) {H : ℝ} (hH : 0 ≤ H)
    (a α : Fin m → ℕ) (ha : ∑ i : Fin m, wR i * (a i : ℝ) ≤ H)
    (w : ℂ) (ε : Fin m → ℂ) :
    (∏ i : Fin m, (Nat.choose (a i) (α i) : ℂ) * (w + ε i) ^ (a i - α i)) =
      ∑ s ∈ weightedSimplex wR hwR H,
        (∏ i : Fin m, (Nat.choose (α i + s i) (α i) : ℂ) * (ε i) ^ (s i)) *
        (∏ i : Fin m, (Nat.choose (a i) (α i + s i) : ℂ) * w ^ (a i - (α i + s i))) := by
  let M : Fin m → ℕ := fun i => Nat.floor (H / wR i)
  have haM : ∀ i : Fin m, a i ≤ M i := by
    intro i
    apply Nat.le_floor
    rw [le_div_iff₀ (hwR i), mul_comm]
    have hsingle : wR i * (a i : ℝ) ≤ ∑ j : Fin m, wR j * (a j : ℝ) :=
      Finset.single_le_sum (fun j _ => mul_nonneg (hwR j).le (Nat.cast_nonneg _)) (Finset.mem_univ i)
    linarith
  have hfactor : ∀ i : Fin m,
      (Nat.choose (a i) (α i) : ℂ) * (w + ε i) ^ (a i - α i) =
        ∑ s_i ∈ Finset.range (M i + 1),
          ((Nat.choose (α i + s_i) (α i) : ℂ) * (ε i) ^ s_i) *
          ((Nat.choose (a i) (α i + s_i) : ℂ) * w ^ (a i - (α i + s_i))) :=
    fun i => choose_mul_add_pow_eq_sum (a i) (α i) (M i) (haM i) w (ε i)
  simp_rw [hfactor]
  let Box : Finset (Fin m → ℕ) := Fintype.piFinset fun i : Fin m => Finset.range (M i + 1)
  have hsub : weightedSimplex wR hwR H ⊆ Box := by
    intro s hs
    rw [Fintype.mem_piFinset]
    intro i
    rw [Finset.mem_range]
    have hmem := (mem_weightedSimplex hH s).mp hs
    have hsingle : wR i * (s i : ℝ) ≤ ∑ j : Fin m, wR j * (s j : ℝ) :=
      Finset.single_le_sum (fun j _ => mul_nonneg (hwR j).le (Nat.cast_nonneg _)) (Finset.mem_univ i)
    have hle : (s i : ℝ) ≤ H / wR i := by
      rw [le_div_iff₀ (hwR i), mul_comm]; linarith
    exact Nat.lt_succ_of_le (Nat.le_floor hle)
  have hlhs_box :
      (∏ i : Fin m, ∑ s_i ∈ Finset.range (M i + 1),
        ((Nat.choose (α i + s_i) (α i) : ℂ) * (ε i) ^ s_i) *
        ((Nat.choose (a i) (α i + s_i) : ℂ) * w ^ (a i - (α i + s_i)))) =
      ∑ s ∈ Box,
        (∏ i : Fin m, (Nat.choose (α i + s i) (α i) : ℂ) * (ε i) ^ (s i)) *
        (∏ i : Fin m, (Nat.choose (a i) (α i + s i) : ℂ) * w ^ (a i - (α i + s i))) := by
    rw [Finset.prod_univ_sum]
    refine Finset.sum_congr rfl fun s _ => ?_
    rw [Finset.prod_mul_distrib]
  rw [hlhs_box]
  symm
  refine Finset.sum_subset hsub fun s _ hs_not => ?_
  have hgt : H < ∑ i : Fin m, wR i * (s i : ℝ) := by
    have hnot := (mem_weightedSimplex hH s).not.mp hs_not
    push Not at hnot
    exact hnot
  have hex : ∃ i : Fin m, a i < s i := by
    by_contra hall
    push Not at hall
    have hle : ∑ i : Fin m, wR i * (s i : ℝ) ≤ ∑ i : Fin m, wR i * (a i : ℝ) :=
      Finset.sum_le_sum fun i _ =>
        mul_le_mul_of_nonneg_left (Nat.cast_le.mpr (hall i)) (hwR i).le
    linarith
  obtain ⟨i₀, hi₀⟩ := hex
  have hprod0 : (∏ i : Fin m, (Nat.choose (a i) (α i + s i) : ℂ) * w ^ (a i - (α i + s i))) = 0 := by
    refine Finset.prod_eq_zero (Finset.mem_univ i₀) ?_
    rw [Nat.choose_eq_zero_of_lt (by omega : a i₀ < α i₀ + s i₀)]
    simp
  rw [hprod0, mul_zero]

/-! ### Part 4c: Elementary cardinality and `log (H + 1) / H` bounds -/

/-- Upper bound on the cardinality of `weightedSimplex w hw H` when `∀ i, 1 ≤ w i` and `0 ≤ H`:
`(weightedSimplex w hw H).card ≤ (Nat.floor H + 1) ^ m`. -/
lemma card_weightedSimplex_le_pow {m : ℕ} (w : Fin m → ℝ) (hw : ∀ i, 0 < w i)
    (hw1 : ∀ i, 1 ≤ w i) {H : ℝ} (hH : 0 ≤ H) :
    (weightedSimplex w hw H).card ≤ (Nat.floor H + 1) ^ m := by
  let Box : Finset (Fin m → ℕ) := Fintype.piFinset fun _ : Fin m => Finset.range (Nat.floor H + 1)
  have hsub : weightedSimplex w hw H ⊆ Box := by
    intro s hs
    rw [Fintype.mem_piFinset]
    intro i
    rw [Finset.mem_range]
    have hmem := (mem_weightedSimplex hH s).mp hs
    have hsingle : w i * (s i : ℝ) ≤ ∑ j : Fin m, w j * (s j : ℝ) :=
      Finset.single_le_sum (fun j _ => mul_nonneg (hw j).le (Nat.cast_nonneg _)) (Finset.mem_univ i)
    have hle : (s i : ℝ) ≤ H := by
      have h1 : (s i : ℝ) ≤ w i * (s i : ℝ) := by nlinarith [hw1 i, Nat.cast_nonneg (α := ℝ) (s i)]
      linarith
    exact Nat.lt_succ_of_le (Nat.le_floor hle)
  calc (weightedSimplex w hw H).card
      ≤ Box.card := Finset.card_le_card hsub
    _ = ∏ _i : Fin m, (Finset.range (Nat.floor H + 1)).card := Fintype.card_piFinset _
    _ = (Nat.floor H + 1) ^ m := by simp

/-- Upper bound `Real.log (H + 1) ≤ 4 * Real.sqrt H` for `1 ≤ H`. -/
lemma log_add_one_le_four_sqrt {H : ℝ} (hH : 1 ≤ H) :
    Real.log (H + 1) ≤ 4 * Real.sqrt H := by
  have hH_pos : 0 < H := by linarith
  have hsq : Real.sqrt (H + 1) ^ 2 = H + 1 := Real.sq_sqrt (by linarith)
  have hlog_sq : Real.log (H + 1) = 2 * Real.log (Real.sqrt (H + 1)) := by
    rw [← hsq, Real.log_pow]
    norm_num
  have hlog_le : Real.log (Real.sqrt (H + 1)) ≤ Real.sqrt (H + 1) := by
    have hpos : 0 < Real.sqrt (H + 1) := Real.sqrt_pos.mpr (by linarith)
    linarith [Real.log_le_sub_one_of_pos hpos]
  have hsqrt_le : Real.sqrt (H + 1) ≤ 2 * Real.sqrt H := by
    have h1 : H + 1 ≤ 4 * H := by linarith
    calc Real.sqrt (H + 1) ≤ Real.sqrt (4 * H) := Real.sqrt_le_sqrt h1
      _ = Real.sqrt 4 * Real.sqrt H := Real.sqrt_mul (by norm_num) H
      _ = 2 * Real.sqrt H := by
          have : Real.sqrt 4 = 2 := by
            rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
          rw [this]
  linarith

/-- Perturbation function `ε_{l, i}(z) = lam_l * (p_i / q_i - u) + tauFun A B (N i) z`. -/
noncomputable def epsFun (A B : ℤ) (u : ℝ) (lam : ℂ) (p : ℤ) (q N : ℕ) (z : ℂ) : ℂ :=
  lam * ((p : ℂ) / (q : ℂ) - (u : ℂ)) + tauFun A B N z

lemma wR_pos_of_hq2 {m : ℕ} {q w : Fin m → ℕ} (hq2 : ∀ i, 2 ≤ q i)
    (hw_def : w = fun i => Nat.ceil (Real.log (q i : ℝ))) (i : Fin m) :
    0 < (w i : ℝ) := by
  have h2 : (2 : ℝ) ≤ (q i : ℝ) := by exact_mod_cast hq2 i
  have hlog : 0 < Real.log (q i : ℝ) := Real.log_pos (by linarith)
  rw [hw_def]
  exact lt_of_lt_of_le hlog (Nat.le_ceil _)

set_option maxHeartbeats 2400000 in
/-- **Condition (4) of `FormalSurjectivityOracle` (Analytic `Φ`-Factorization & `G_entire` Row Expansion):**
Given the concrete grid data at `P.K` points (with `z_Q l = lam l * u`, `L.g₂ = -4 A`, `L.g₃ = -4 B`,
and the manuscript radius condition `hρ₀_tau : P.ρ₀ ≤ min (rE A B / 4) ((rE A B / 2) * Real.exp (-ν / P.κ₀))`),
for any extracted `M_H × M_H` minor `A_H` of `ev_BL` at scale `H ≥ H_pref`, proves ALL 11 analytic
sub-conditions of `FormalSurjectivityOracle` (lines 612–641 of `MatrixDetBoundsAssembly.lean`). -/
theorem concrete_cond4_analytic
    {A B : ℤ} {L : PeriodPair} {u : ℝ} {e : ℕ}
    (hg₂ : L.g₂ = -4 * (A : ℂ)) (hg₃ : L.g₃ = -4 * (B : ℂ))
    {C_0 C_Φ c_Φ C_Θ c_Θ C_tot c_τ r_E' : ℝ}
    {C_ε R_2 : ℕ → ℝ}
    (hC_0 : 0 < C_0) (hC_Φ : 1 ≤ C_Φ) (hc_Φ : 0 < c_Φ)
    (hC_Θ : 1 ≤ C_Θ) (hc_Θ : 0 < c_Θ) (hc_τ : 0 < c_τ)
    (hC_ε_ge1 : ∀ k, 1 ≤ C_ε k)
    (hR_2_eq : ∀ k, R_2 k = 4 * (C_0 * (k : ℝ) ^ ((e : ℝ) / 2) + 4))
    (hstep3_slack : ∀ k : ℕ, 4 ≤ k →
      c_Φ * (k : ℝ) ^ e + Real.log C_Φ + Real.log C_Θ + c_Θ * (R_2 k) ^ 2 ≤
        (C_tot - 1) * (k : ℝ) ^ e)
    {ν : ℝ} (hν : (e : ℝ) + 1 < ν)
    (P : NonCircularParams e ν C_cheb_uncond C_tot r_E' C_ε R_2)
    (hρ₀_tau : P.ρ₀ ≤ min (rE A B / 4) ((rE A B / 2) * Real.exp (-ν / (P.κ₀ : ℝ))))
    (p : Fin P.m → ℤ) (q : Fin P.m → ℕ)
    (hq2 : ∀ i : Fin P.m, 2 ≤ q i)
    (happrox : ∀ i : Fin P.m, |u - (p i : ℝ) / (q i : ℝ)| ≤ ((q i : ℝ)) ^ (-ν))
    (w : Fin P.m → ℕ)
    (hw_def : w = fun i => Nat.ceil (Real.log (q i : ℝ)))
    (hw_min : P.W_min ≤ (w ⟨0, P.hm_pos⟩ : ℝ))
    (hw_mono : ∀ i j : Fin P.m, i ≤ j → w i ≤ w j)
    (hw1_thresh : (P.C_w : ℝ) *
      Real.log (4 * max 1 (c_τ * Real.exp ν * (P.K : ℝ) ^ ((e : ℝ) / 2) + 2)) <
        (w ⟨0, P.hm_pos⟩ : ℝ))
    {H ε : ℝ} (hε : 0 < ε) (hH_ge1 : 1 ≤ H)
    (hH_pref : ((4 * (2 * (P.m : ℝ) + 2) + Real.log (P.K : ℝ) + Real.log 2) / ε + 1) ^ 2 ≤ H)
    (lam X Y Z z_Q : Fin P.K → ℂ)
    (hz_eq : ∀ l : Fin P.K, z_Q l = lam l * (u : ℂ))
    (hlam_norm : ∀ l : Fin P.K, ‖lam l‖ ≤ c_τ * (P.K : ℝ) ^ ((e : ℝ) / 2))
    (hz_not : ∀ l : Fin P.K, z_Q l ∉ L.lattice)
    (hz_norm : ∀ l : Fin P.K, ‖z_Q l‖ ≤ C_0 * (P.K : ℝ) ^ ((e : ℝ) / 2))
    (hYZ : ∀ l : Fin P.K, Y l ≠ 0 ∧ Z l ≠ 0)
    (hX_eq : ∀ l : Fin P.K, X l / Z l = L.weierstrassP (z_Q l))
    (hY_eq : ∀ l : Fin P.K, Y l / Z l = L.derivWeierstrassP (z_Q l) / 2) :
    let wR : Fin P.m → ℝ := fun i => (w i : ℝ)
    let hwR_pos : ∀ i : Fin P.m, 0 < wR i := wR_pos_of_hq2 hq2 hw_def
    let v : Fin (P.m + 1) → ℝ := Fin.cons (P.v₀ : ℝ) (fun i => wR i / (P.θ : ℝ))
    let hv : ∀ j, 0 < v j := Fin.cases P.hv₀_pos (fun i => div_pos (hwR_pos i) P.hθ0)
    let wA : Fin P.m → ℝ := fun i => wR i / (P.A : ℝ)
    let hwA : ∀ i, 0 < wA i := fun i => div_pos (hwR_pos i) P.hA_pos
    let I_V := weightedSimplex v hv H
    let B_A := weightedSimplex wA hwA H
    let M_H : ℕ := P.K * I_V.card
    let N : Fin P.m → ℕ := fun i => Nat.ceil ((P.κ₀ : ℝ) * wR i)
    let τ : Fin P.m → PowerSeries ℂ := fun i => (tauSeries A B (N i)).map (Rat.castHom ℂ)
    let e_IV : Fin I_V.card ≃ {x // x ∈ I_V} := ivWeightOrderEquiv (P.v₀ : ℝ) (P.θ : ℝ) wR I_V
    let idx : Fin I_V.card → JetIdx P.m := ivJetIdx (P.v₀ : ℝ) (P.θ : ℝ) wR I_V
    let e_row : Fin P.K × Fin I_V.card ≃ Fin M_H := finProdFinEquiv
    let d_H : ℕ := Nat.floor (H / (P.w₀ : ℝ))
    let ev_formal := concreteEvFormal (d_H := d_H) wR hwR_pos H A B lam X Y Z p q idx
    let ev_BL :=
      (globalJetAuto idx τ (fun l => psiSeries A B (X l) (Y l) (Z l) d_H)).mulVecLin.comp ev_formal
    ∀ col : Fin M_H → ConcreteBasisIdx P.m d_H wR hwR_pos H,
      let A_H : Matrix (Fin M_H) (Fin M_H) ℂ :=
        Matrix.of (fun r c => ev_BL (concreteBasis (col c)) (e_row.symm r))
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
          Phi_Q A B L (X l) (Y l) (Z l) (z_Q l) 0) ∧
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
            G_entire_taylor_coeff L d_H (basisA0 (col c)) (basisB (col c)) (basisA (col c))
              (β f r) k) ∧
        (∀ f ∈ Fintype.piFinset S_row, ∀ r : Fin M_H, ∀ k : ℕ,
          ‖γ f r k‖ ≤ C₁ * (R_2 P.K / 4) ^ k) ∧
        (let M_max : ℝ :=
           (C_Θ * Real.exp (c_Θ * (R_2 P.K) ^ 2)) ^ (H / (P.w₀ : ℝ)) *
             (2 * R_2 P.K) ^ (H / wR ⟨0, P.hm_pos⟩)
         let C_Φ_pt : ℝ := C_Φ * Real.exp (c_Φ * (P.K : ℝ) ^ e)
         let C_Φ_all : ℝ := C_Φ_pt ^ (d_H * M_H)
         let E_err : ℝ := C_tot / (P.C_w : ℝ) + 2 * Real.log (1 / P.ρ₀) / (P.v₀ : ℝ) +
           Real.log (4 * C_ε P.K * R_2 P.K) / wR ⟨0, P.hm_pos⟩
         Real.log (C_Φ_all * ((Fintype.piFinset S_row).card : ℝ) * C_ξ *
             (Nat.factorial M_H : ℝ) * (2 * C₁ * M_max) ^ M_H) /
             ((M_H : ℝ) * H) ≤ E_err + ε) := by
  dsimp only
  let wR : Fin P.m → ℝ := fun i => (w i : ℝ)
  let hwR_pos : ∀ i : Fin P.m, 0 < wR i := wR_pos_of_hq2 hq2 hw_def
  let v : Fin (P.m + 1) → ℝ := Fin.cons (P.v₀ : ℝ) (fun i => wR i / (P.θ : ℝ))
  let hv : ∀ j, 0 < v j := Fin.cases P.hv₀_pos (fun i => div_pos (hwR_pos i) P.hθ0)
  let wA : Fin P.m → ℝ := fun i => wR i / (P.A : ℝ)
  let hwA : ∀ i, 0 < wA i := fun i => div_pos (hwR_pos i) P.hA_pos
  let I_V := weightedSimplex v hv H
  let B_A := weightedSimplex wA hwA H
  let M_H : ℕ := P.K * I_V.card
  let N : Fin P.m → ℕ := fun i => Nat.ceil ((P.κ₀ : ℝ) * wR i)
  let τ : Fin P.m → PowerSeries ℂ := fun i => (tauSeries A B (N i)).map (Rat.castHom ℂ)
  let e_IV : Fin I_V.card ≃ {x // x ∈ I_V} := ivWeightOrderEquiv (P.v₀ : ℝ) (P.θ : ℝ) wR I_V
  let idx : Fin I_V.card → JetIdx P.m := ivJetIdx (P.v₀ : ℝ) (P.θ : ℝ) wR I_V
  let e_row : Fin P.K × Fin I_V.card ≃ Fin M_H := finProdFinEquiv
  let d_H : ℕ := Nat.floor (H / (P.w₀ : ℝ))
  let ev_formal := concreteEvFormal (d_H := d_H) wR hwR_pos H A B lam X Y Z p q idx
  let ev_BL :=
    (globalJetAuto idx τ (fun l => psiSeries A B (X l) (Y l) (Z l) d_H)).mulVecLin.comp ev_formal
  intro col
  let A_H : Matrix (Fin M_H) (Fin M_H) ℂ :=
    Matrix.of (fun r c => ev_BL (concreteBasis (col c)) (e_row.symm r))
  have hH_pos : 0 < H := by linarith
  have hν_pos : 0 < ν := by
    have : (0 : ℝ) < (e : ℝ) + 1 := by positivity
    linarith
  have hw1_ge1 : 1 ≤ wR ⟨0, P.hm_pos⟩ := le_trans P.hW_min_ge1 hw_min
  have hw_le_all : ∀ i : Fin P.m, wR ⟨0, P.hm_pos⟩ ≤ wR i := fun i => by
    dsimp only [wR]
    exact_mod_cast hw_mono ⟨0, P.hm_pos⟩ i (Nat.zero_le _)
  have hw_ge1_all : ∀ i : Fin P.m, 1 ≤ wR i := fun i => le_trans hw1_ge1 (hw_le_all i)
  have hρ₀_lt_rE : P.ρ₀ < rE A B := by
    have h1 : P.ρ₀ ≤ rE A B / 4 := hρ₀_tau.trans (min_le_left _ _)
    linarith [rE_pos A B]
  have hρ₀_ball_sub : Metric.closedBall (0 : ℂ) P.ρ₀ ⊆ Metric.ball (0 : ℂ) (rE A B) := by
    intro z hz
    rw [Metric.mem_closedBall, dist_zero_right] at hz
    rw [Metric.mem_ball, dist_zero_right]
    exact lt_of_le_of_lt hz hρ₀_lt_rE
  -- Analytic Bosma-Lenstra factorization for each centre l
  have hBL_fac : ∀ l : Fin P.K,
      ∃ r_Q : ℝ, 0 < r_Q ∧ r_Q ≤ rE A B ∧
        AnalyticOnNhd ℂ (Phi_Q A B L (X l) (Y l) (Z l) (z_Q l)) (Metric.ball (0 : ℂ) r_Q) ∧
        ∀ z ∈ Metric.ball (0 : ℂ) r_Q,
          F0_fun A B (X l) (Y l) (Z l) z =
            Phi_Q A B L (X l) (Y l) (Z l) (z_Q l) z * WeierstrassSigma.Theta0 L (z_Q l + ellFun A B z) ∧
          F1_fun A B (X l) (Y l) (Z l) z =
            Phi_Q A B L (X l) (Y l) (Z l) (z_Q l) z * WeierstrassSigma.Theta1 L (z_Q l + ellFun A B z) ∧
          F2_fun A B (X l) (Y l) (Z l) z =
            Phi_Q A B L (X l) (Y l) (Z l) (z_Q l) z * WeierstrassSigma.Theta2 L (z_Q l + ellFun A B z) := by
    intro l
    obtain ⟨r_Q, hr_pos, hr_le, hPhi_an, _, hall⟩ :=
      bosmaLenstra_factorization A B L hg₂ hg₃ (X l) (Y l) (Z l) (z_Q l)
        (hYZ l).1 (hYZ l).2 (hz_not l) (hX_eq l) (hY_eq l)
    exact ⟨r_Q, hr_pos, hr_le, hPhi_an, fun z hz => ⟨(hall z hz).2.2.2.1, (hall z hz).2.2.2.2.1, (hall z hz).2.2.2.2.2⟩⟩
  -- Define phiSeries l and B_H
  let phiSeries : Fin P.K → PowerSeries ℂ :=
    fun l => taylorSeriesAtZero (Phi_Q A B L (X l) (Y l) (Z l) (z_Q l))
  let wFun_l : Fin P.K → ℂ → ℂ := fun l z => z_Q l + ellFun A B z
  let eps_li : Fin P.K → Fin P.m → ℂ → ℂ := fun l i z => epsFun A B u (lam l) (p i) (q i) (N i) z
  have hwFun_an : ∀ l : Fin P.K, AnalyticOnNhd ℂ (wFun_l l) (Metric.ball (0 : ℂ) (rE A B)) := by
    intro l z hz
    exact analyticAt_const.add (analyticOnNhd_ellFun A B z hz)
  have heps_an : ∀ l : Fin P.K, ∀ i : Fin P.m, AnalyticOnNhd ℂ (eps_li l i) (Metric.ball (0 : ℂ) (rE A B)) := by
    intro l i z hz
    exact analyticAt_const.add (analyticOnNhd_tauFun A B (N i) z hz)
  have hTheta0_an : ∀ l : Fin P.K, AnalyticAt ℂ (fun z => WeierstrassSigma.Theta0 L (wFun_l l z)) 0 :=
    fun l => ((WeierstrassSigma.differentiable_Theta0 L).analyticAt _).comp
      (hwFun_an l 0 (Metric.mem_ball_self (rE_pos A B)))
  have hTheta1_an : ∀ l : Fin P.K, AnalyticAt ℂ (fun z => WeierstrassSigma.Theta1 L (wFun_l l z)) 0 :=
    fun l => ((WeierstrassSigma.differentiable_Theta1 L).analyticAt _).comp
      (hwFun_an l 0 (Metric.mem_ball_self (rE_pos A B)))
  have hTheta2_an : ∀ l : Fin P.K, AnalyticAt ℂ (fun z => WeierstrassSigma.Theta2 L (wFun_l l z)) 0 :=
    fun l => ((WeierstrassSigma.differentiable_Theta2 L).analyticAt _).comp
      (hwFun_an l 0 (Metric.mem_ball_self (rE_pos A B)))
  -- Define B_H explicitly as the Taylor coefficient of the Θ-part times the affine factor
  let B_H : Matrix (Fin M_H) (Fin M_H) ℂ :=
    Matrix.of fun r c =>
      let lj := e_row.symm r
      let l := lj.1
      let t := (idx lj.2).1
      let α := (idx lj.2).2
      taylorCoeff t (fun z =>
        (WeierstrassSigma.Theta0 L (wFun_l l z)) ^ (basisA0 (col c)) *
        (WeierstrassSigma.Theta1 L (wFun_l l z)) ^ (basisB (col c)) *
        (WeierstrassSigma.Theta2 L (wFun_l l z)) ^ (d_H - basisA0 (col c) - basisB (col c)) *
        ∏ i : Fin P.m,
          (Nat.choose (basisA (col c) i) (α i) : ℂ) *
            (wFun_l l z + eps_li l i z) ^ (basisA (col c) i - α i))
  -- Define row expansion index type ι_exp = (Fin P.m → ℕ) × ℕ
  let S_pert : Finset (Fin P.m → ℕ) := weightedSimplex wR hwR_pos H
  let S_row : Fin M_H → Finset ((Fin P.m → ℕ) × ℕ) :=
    fun r => S_pert ×ˢ Finset.range ((idx (e_row.symm r).2).1 + 1)
  let ξ : Fin M_H → ((Fin P.m → ℕ) × ℕ) → ℂ :=
    fun r st =>
      let lj := e_row.symm r
      let l := lj.1
      let α := (idx lj.2).2
      taylorCoeff st.2 (fun z =>
        ∏ i : Fin P.m, (Nat.choose (α i + st.1 i) (α i) : ℂ) * (eps_li l i z) ^ (st.1 i))
  let v_mat : Fin M_H → ((Fin P.m → ℕ) × ℕ) → (Fin M_H → ℂ) :=
    fun r st c =>
      let lj := e_row.symm r
      let l := lj.1
      let t := (idx lj.2).1
      let α := (idx lj.2).2
      taylorCoeff (t - st.2) (fun z =>
        G_entire L d_H (basisA0 (col c)) (basisB (col c)) (basisA (col c))
          (fun i => α i + st.1 i) (wFun_l l z))
  let w_tau : (Fin M_H → (Fin P.m → ℕ) × ℕ) → Fin M_H → ℝ :=
    fun f r => ∑ i : Fin P.m, wR i * ((f r).1 i : ℝ)
  let β : (Fin M_H → (Fin P.m → ℕ) × ℕ) → Fin M_H → (Fin P.m → ℕ) :=
    fun f r i => (idx (e_row.symm r).2).2 i + (f r).1 i
  let γ : (Fin M_H → (Fin P.m → ℕ) × ℕ) → Fin M_H → ℕ → ℂ :=
    fun f r k =>
      let lj := e_row.symm r
      let l := lj.1
      let t := (idx lj.2).1
      taylorCoeff (t - (f r).2) (fun z => (wFun_l l z) ^ k)
  let C_eps_nu : ℝ := max 1 (c_τ * Real.exp ν * (P.K : ℝ) ^ ((e : ℝ) / 2) + 2)
  have hC_eps_nu_ge1 : 1 ≤ C_eps_nu := le_max_left _ _
  have hC_eps_nu_pos : 0 < C_eps_nu := lt_of_lt_of_le zero_lt_one hC_eps_nu_ge1
  have h1_div_ρ₀_ge1 : 1 ≤ 1 / P.ρ₀ := by
    rw [one_le_div P.hρ₀_pos]; linarith [P.hρ₀_le_half]
  have h1_div_ρ₀_pos : 0 < 1 / P.ρ₀ := div_pos zero_lt_one P.hρ₀_pos
  have hR2_ge1 : 1 ≤ R_2 P.K := by
    rw [hR_2_eq P.K]
    have : 0 ≤ C_0 * (P.K : ℝ) ^ ((e : ℝ) / 2) := mul_nonneg hC_0.le (Real.rpow_nonneg (Nat.cast_nonneg _) _)
    linarith
  let C₁ : ℝ := (1 / P.ρ₀) ^ (H / (P.v₀ : ℝ))
  let C_ξ : ℝ := ((4 * C_eps_nu) ^ (H / wR ⟨0, P.hm_pos⟩) * (1 / P.ρ₀) ^ (H / (P.v₀ : ℝ))) ^ M_H
  have hC₁_pos : 0 < C₁ := Real.rpow_pos_of_pos h1_div_ρ₀_pos _
  have hC_ξ_pos : 0 < C_ξ :=
    pow_pos (mul_pos (Real.rpow_pos_of_pos (by positivity) _) (Real.rpow_pos_of_pos h1_div_ρ₀_pos _)) M_H
  refine ⟨(Fin P.m → ℕ) × ℕ, inferInstance, phiSeries, B_H, S_row, ξ, v_mat, w_tau, β, γ, C_ξ, C₁,
    hC_ξ_pos, hC₁_pos, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · -- Sub-condition 2: constantCoeff (phiSeries l) = Phi_Q ... 0
    intro l
    exact constantCoeff_taylorSeriesAtZero _
  · -- Sub-condition 3: Φ-factorization A_H = T2Matrix(phiSeries^d_H) * B_H
    intro l j_row c
    have hN_trunc : ∀ i : Fin P.m, wR i / (P.θ : ℝ) < (P.v₀ : ℝ) * ((N i + 1 : ℕ) : ℝ) :=
      truncation_weight_lt_of_v0_kappa0 P.hv₀_pos P.hv₀_κ₀ wR hwR_pos N (fun _ => rfl)
    dsimp only [A_H, Matrix.of_apply]
    rw [Equiv.symm_apply_apply]
    rw [concreteEvBL_eq_coeff P.hv₀_pos P.hθ0 hH_pos.le wR hwR_pos A B lam X Y Z hYZ p q N hN_trunc
      (col c) l j_row]
    unfold blMonomialSeries
    rw [MvPolynomial.coeff_C_mul]
    -- Show F0Formal^a₀ * F1Formal^b * F2Formal^{d_H - a₀ - b} = (phiSeries l)^d_H * taylorSeriesAtZero (Theta_prod)
    obtain ⟨r_Q, hr_pos, _, hPhi_an, hfac_ball⟩ := hBL_fac l
    have hPhi_an0 : AnalyticAt ℂ (Phi_Q A B L (X l) (Y l) (Z l) (z_Q l)) 0 :=
      hPhi_an 0 (Metric.mem_ball_self hr_pos)
    have hF0_fac : F0Formal A B (X l) (Y l) (Z l) =
        phiSeries l * taylorSeriesAtZero (fun z => WeierstrassSigma.Theta0 L (wFun_l l z)) := by
      rw [← taylorSeriesAtZero_F0_fun, ← taylorSeriesAtZero_mul hPhi_an0 (hTheta0_an l)]
      refine taylorSeriesAtZero_eq_of_eventuallyEq ?_
      filter_upwards [Metric.ball_mem_nhds (0 : ℂ) hr_pos] with z hz
      exact (hfac_ball z hz).1
    have hF1_fac : F1Formal A B (X l) (Y l) (Z l) =
        phiSeries l * taylorSeriesAtZero (fun z => WeierstrassSigma.Theta1 L (wFun_l l z)) := by
      rw [← taylorSeriesAtZero_F1_fun, ← taylorSeriesAtZero_mul hPhi_an0 (hTheta1_an l)]
      refine taylorSeriesAtZero_eq_of_eventuallyEq ?_
      filter_upwards [Metric.ball_mem_nhds (0 : ℂ) hr_pos] with z hz
      exact (hfac_ball z hz).2.1
    have hF2_fac : F2Formal A B (X l) (Y l) (Z l) =
        phiSeries l * taylorSeriesAtZero (fun z => WeierstrassSigma.Theta2 L (wFun_l l z)) := by
      rw [← taylorSeriesAtZero_F2_fun, ← taylorSeriesAtZero_mul hPhi_an0 (hTheta2_an l)]
      refine taylorSeriesAtZero_eq_of_eventuallyEq ?_
      filter_upwards [Metric.ball_mem_nhds (0 : ℂ) hr_pos] with z hz
      exact (hfac_ball z hz).2.2
    have hTheta_prod_ser :
        (F0Formal A B (X l) (Y l) (Z l)) ^ basisA0 (col c) *
        (F1Formal A B (X l) (Y l) (Z l)) ^ basisB (col c) *
        (F2Formal A B (X l) (Y l) (Z l)) ^ (d_H - basisA0 (col c) - basisB (col c)) =
        (phiSeries l) ^ d_H *
          taylorSeriesAtZero (fun z =>
            (WeierstrassSigma.Theta0 L (wFun_l l z)) ^ basisA0 (col c) *
            (WeierstrassSigma.Theta1 L (wFun_l l z)) ^ basisB (col c) *
            (WeierstrassSigma.Theta2 L (wFun_l l z)) ^ (d_H - basisA0 (col c) - basisB (col c))) := by
      rw [hF0_fac, hF1_fac, hF2_fac, mul_pow, mul_pow, mul_pow]
      have hab : basisA0 (col c) + basisB (col c) ≤ d_H := basisA0_add_basisB_le (col c)
      have hphi_pow : (phiSeries l) ^ basisA0 (col c) * (phiSeries l) ^ basisB (col c) *
          (phiSeries l) ^ (d_H - basisA0 (col c) - basisB (col c)) = (phiSeries l) ^ d_H := by
        rw [← pow_add, ← pow_add]; congr 1; omega
      have hts_prod :
          taylorSeriesAtZero (fun z =>
            (WeierstrassSigma.Theta0 L (wFun_l l z)) ^ basisA0 (col c) *
            (WeierstrassSigma.Theta1 L (wFun_l l z)) ^ basisB (col c) *
            (WeierstrassSigma.Theta2 L (wFun_l l z)) ^ (d_H - basisA0 (col c) - basisB (col c))) =
          (taylorSeriesAtZero (fun z => WeierstrassSigma.Theta0 L (wFun_l l z))) ^ basisA0 (col c) *
          (taylorSeriesAtZero (fun z => WeierstrassSigma.Theta1 L (wFun_l l z))) ^ basisB (col c) *
          (taylorSeriesAtZero (fun z => WeierstrassSigma.Theta2 L (wFun_l l z))) ^
            (d_H - basisA0 (col c) - basisB (col c)) := by
        have h0p : AnalyticAt ℂ (fun z => WeierstrassSigma.Theta0 L (wFun_l l z) ^ basisA0 (col c)) 0 :=
          (hTheta0_an l).pow _
        have h1p : AnalyticAt ℂ (fun z => WeierstrassSigma.Theta1 L (wFun_l l z) ^ basisB (col c)) 0 :=
          (hTheta1_an l).pow _
        have h2p : AnalyticAt ℂ (fun z => WeierstrassSigma.Theta2 L (wFun_l l z) ^ (d_H - basisA0 (col c) - basisB (col c))) 0 :=
          (hTheta2_an l).pow _
        have h01 : AnalyticAt ℂ (fun z => WeierstrassSigma.Theta0 L (wFun_l l z) ^ basisA0 (col c) *
            WeierstrassSigma.Theta1 L (wFun_l l z) ^ basisB (col c)) 0 := h0p.mul h1p
        rw [taylorSeriesAtZero_mul h01 h2p, taylorSeriesAtZero_mul h0p h1p,
          taylorSeriesAtZero_pow (hTheta0_an l), taylorSeriesAtZero_pow (hTheta1_an l),
          taylorSeriesAtZero_pow (hTheta2_an l)]
      rw [hts_prod, ← hphi_pow]
      ring
    -- Identify the affine MvPolynomial coefficient with taylorSeriesAtZero of the analytic affine product
    let α_row : Fin P.m → ℕ := (idx j_row).2
    have hlin_ser : ∀ i : Fin P.m,
        PowerSeries.C (lam l * ((p i : ℂ) / (q i : ℂ))) + GTruncComplex A B (N i) =
          taylorSeriesAtZero (fun z => wFun_l l z + eps_li l i z) := by
      intro i
      rw [← ellSeriesComplex_add_tauSeries A B (N i), ← taylorSeriesAtZero_ellFun,
        ← taylorSeriesAtZero_tauFun, ← taylorSeriesAtZero_const]
      have hell0 : AnalyticAt ℂ (ellFun A B) 0 :=
        analyticOnNhd_ellFun A B 0 (Metric.mem_ball_self (rE_pos A B))
      have htau0 : AnalyticAt ℂ (tauFun A B (N i)) 0 :=
        analyticOnNhd_tauFun A B (N i) 0 (Metric.mem_ball_self (rE_pos A B))
      have hsum0 : AnalyticAt ℂ (fun z => ellFun A B z + tauFun A B (N i) z) 0 := hell0.add htau0
      rw [← taylorSeriesAtZero_add hell0 htau0, ← taylorSeriesAtZero_add analyticAt_const hsum0]
      congr 1; ext z
      dsimp only [wFun_l, eps_li, epsFun]
      rw [hz_eq l]
      ring
    have haff_ser : ∀ α : Fin P.m → ℕ,
        (∏ i : Fin P.m,
          (MvPolynomial.C (PowerSeries.C (lam l * ((p i : ℂ) / (q i : ℂ))) + GTruncComplex A B (N i)) +
            MvPolynomial.X i) ^ (basisA (col c) i)).coeff (Finsupp.equivFunOnFinite.symm α) =
        taylorSeriesAtZero (fun z =>
          ∏ i : Fin P.m,
            (Nat.choose (basisA (col c) i) (α i) : ℂ) *
              (wFun_l l z + eps_li l i z) ^ (basisA (col c) i - α i)) := by
      intro α
      by_cases hle : ∀ i : Fin P.m, α i ≤ basisA (col c) i
      · rw [ArithmeticLower.mvPoly_coeff_prod_C_add_X_pow _ (basisA (col c)) α hle]
        rw [taylorSeriesAtZero_finset_prod Finset.univ
          (fun i z => (Nat.choose (basisA (col c) i) (α i) : ℂ) * (wFun_l l z + eps_li l i z) ^ (basisA (col c) i - α i))
          (fun i _ => analyticAt_const.mul (((hwFun_an l 0 (Metric.mem_ball_self (rE_pos A B))).add
            (heps_an l i 0 (Metric.mem_ball_self (rE_pos A B)))).pow _))]
        refine Finset.prod_congr rfl fun i _ => ?_
        have hlin_an : AnalyticAt ℂ (fun z => wFun_l l z + eps_li l i z) 0 :=
          (hwFun_an l 0 (Metric.mem_ball_self (rE_pos A B))).add
            (heps_an l i 0 (Metric.mem_ball_self (rE_pos A B)))
        have hlin_p : AnalyticAt ℂ (fun z => (wFun_l l z + eps_li l i z) ^ (basisA (col c) i - α i)) 0 :=
          hlin_an.pow _
        rw [taylorSeriesAtZero_mul analyticAt_const hlin_p, taylorSeriesAtZero_const,
          taylorSeriesAtZero_pow hlin_an, ← hlin_ser i]
        simp
      · rw [mvPoly_coeff_prod_C_add_X_pow_eq_zero _ (basisA (col c)) α hle]
        push Not at hle
        obtain ⟨i₀, hi₀⟩ := hle
        have hzero : (fun z => ∏ i : Fin P.m,
            (Nat.choose (basisA (col c) i) (α i) : ℂ) *
              (wFun_l l z + eps_li l i z) ^ (basisA (col c) i - α i)) = fun _ => 0 := by
          ext z
          refine Finset.prod_eq_zero (Finset.mem_univ i₀) ?_
          rw [Nat.choose_eq_zero_of_lt hi₀]; simp
        rw [hzero, taylorSeriesAtZero_const, map_zero]
    -- Apply T2 transport using coeff_C_mul_eq_sum_T2
    let Q_mv : MvPolynomial (Fin P.m) (PowerSeries ℂ) :=
      MvPolynomial.C (taylorSeriesAtZero (fun z =>
          (WeierstrassSigma.Theta0 L (wFun_l l z)) ^ basisA0 (col c) *
          (WeierstrassSigma.Theta1 L (wFun_l l z)) ^ basisB (col c) *
          (WeierstrassSigma.Theta2 L (wFun_l l z)) ^ (d_H - basisA0 (col c) - basisB (col c)))) *
        ∏ i : Fin P.m,
          (MvPolynomial.C (PowerSeries.C (lam l * ((p i : ℂ) / (q i : ℂ))) + GTruncComplex A B (N i)) +
            MvPolynomial.X i) ^ (basisA (col c) i)
    have hlhs_Q :
        PowerSeries.coeff (idx j_row).1
          (((F0Formal A B (X l) (Y l) (Z l)) ^ basisA0 (col c) *
            (F1Formal A B (X l) (Y l) (Z l)) ^ basisB (col c) *
            (F2Formal A B (X l) (Y l) (Z l)) ^ (d_H - basisA0 (col c) - basisB (col c))) *
           (∏ i : Fin P.m,
             (MvPolynomial.C (PowerSeries.C (lam l * ((p i : ℂ) / (q i : ℂ))) + GTruncComplex A B (N i)) +
               MvPolynomial.X i) ^ (basisA (col c) i)).coeff
             (Finsupp.equivFunOnFinite.symm (idx j_row).2)) =
        PowerSeries.coeff (idx j_row).1
          ((MvPolynomial.C (phiSeries l ^ d_H) * Q_mv).coeff
            (Finsupp.equivFunOnFinite.symm (idx j_row).2)) := by
      rw [hTheta_prod_ser]
      dsimp only [Q_mv]
      rw [MvPolynomial.coeff_C_mul, MvPolynomial.coeff_C_mul, mul_assoc]
    rw [hlhs_Q, coeff_C_mul_eq_sum_T2 P.hv₀_pos P.hθ0 hH_pos.le wR hwR_pos (phiSeries l ^ d_H) Q_mv j_row]
    refine Finset.sum_congr rfl fun k _ => ?_
    congr 1
    dsimp only [Q_mv, B_H, Matrix.of_apply]
    rw [Equiv.symm_apply_apply, MvPolynomial.coeff_C_mul, haff_ser (idx k).2]
    have hTh_an : AnalyticAt ℂ (fun z =>
        (WeierstrassSigma.Theta0 L (wFun_l l z)) ^ basisA0 (col c) *
        (WeierstrassSigma.Theta1 L (wFun_l l z)) ^ basisB (col c) *
        (WeierstrassSigma.Theta2 L (wFun_l l z)) ^ (d_H - basisA0 (col c) - basisB (col c))) 0 :=
      (((hTheta0_an l).pow _).mul ((hTheta1_an l).pow _)).mul ((hTheta2_an l).pow _)
    have hAff_an : AnalyticAt ℂ (fun z =>
        ∏ i : Fin P.m, (Nat.choose (basisA (col c) i) ((idx k).2 i) : ℂ) *
          (wFun_l l z + eps_li l i z) ^ (basisA (col c) i - (idx k).2 i)) 0 := by
      have hfin : (fun z => ∏ i : Fin P.m, (Nat.choose (basisA (col c) i) ((idx k).2 i) : ℂ) *
          (wFun_l l z + eps_li l i z) ^ (basisA (col c) i - (idx k).2 i)) =
          ∏ i : Fin P.m, fun z => (Nat.choose (basisA (col c) i) ((idx k).2 i) : ℂ) *
            (wFun_l l z + eps_li l i z) ^ (basisA (col c) i - (idx k).2 i) := by ext z; simp
      rw [hfin]
      exact Finset.analyticAt_prod Finset.univ fun i _ =>
        analyticAt_const.mul (((hwFun_an l 0 (Metric.mem_ball_self (rE_pos A B))).add
          (heps_an l i 0 (Metric.mem_ball_self (rE_pos A B)))).pow _)
    rw [← taylorSeriesAtZero_mul hTh_an hAff_an, coeff_taylorSeriesAtZero]
  · -- Sub-condition 4: Row expansion B_H r c = ∑ st ∈ S_row r, ξ r st * v_mat r st c
    intro r c
    let lj := e_row.symm r
    let l := lj.1
    let t := (idx lj.2).1
    let α := (idx lj.2).2
    have hfun_eq :
        (fun z =>
          (WeierstrassSigma.Theta0 L (wFun_l l z)) ^ (basisA0 (col c)) *
          (WeierstrassSigma.Theta1 L (wFun_l l z)) ^ (basisB (col c)) *
          (WeierstrassSigma.Theta2 L (wFun_l l z)) ^ (d_H - basisA0 (col c) - basisB (col c)) *
          ∏ i : Fin P.m,
            (Nat.choose (basisA (col c) i) (α i) : ℂ) *
              (wFun_l l z + eps_li l i z) ^ (basisA (col c) i - α i)) =
        fun z =>
          ∑ s ∈ S_pert,
            (∏ i : Fin P.m, (Nat.choose (α i + s i) (α i) : ℂ) * (eps_li l i z) ^ (s i)) *
            G_entire L d_H (basisA0 (col c)) (basisB (col c)) (basisA (col c))
              (fun i => α i + s i) (wFun_l l z) := by
      ext z
      rw [prod_choose_mul_add_pow_eq_sum_simplex wR hwR_pos hH_pos.le (basisA (col c)) α
        (basisA_weight_le hH_pos.le (col c)) (wFun_l l z) (fun i => eps_li l i z), Finset.mul_sum]
      refine Finset.sum_congr rfl fun s _ => ?_
      unfold G_entire
      ring
    dsimp only [B_H, Matrix.of_apply]
    change taylorCoeff t (fun z =>
        (WeierstrassSigma.Theta0 L (wFun_l l z)) ^ (basisA0 (col c)) *
        (WeierstrassSigma.Theta1 L (wFun_l l z)) ^ (basisB (col c)) *
        (WeierstrassSigma.Theta2 L (wFun_l l z)) ^ (d_H - basisA0 (col c) - basisB (col c)) *
        ∏ i : Fin P.m,
          (Nat.choose (basisA (col c) i) (α i) : ℂ) *
            (wFun_l l z + eps_li l i z) ^ (basisA (col c) i - α i)) = _
    rw [hfun_eq, ← coeff_taylorSeriesAtZero]
    have hE_an : ∀ s : Fin P.m → ℕ, AnalyticAt ℂ (fun z =>
        ∏ i : Fin P.m, (Nat.choose (α i + s i) (α i) : ℂ) * (eps_li l i z) ^ (s i)) 0 := by
      intro s
      have hfin : (fun z => ∏ i : Fin P.m, (Nat.choose (α i + s i) (α i) : ℂ) * (eps_li l i z) ^ (s i)) =
          ∏ i : Fin P.m, fun z => (Nat.choose (α i + s i) (α i) : ℂ) * (eps_li l i z) ^ (s i) := by ext z; simp
      rw [hfin]
      exact Finset.analyticAt_prod Finset.univ fun i _ =>
        analyticAt_const.mul ((heps_an l i 0 (Metric.mem_ball_self (rE_pos A B))).pow _)
    have hG_an : ∀ s : Fin P.m → ℕ, AnalyticAt ℂ (fun z =>
        G_entire L d_H (basisA0 (col c)) (basisB (col c)) (basisA (col c))
          (fun i => α i + s i) (wFun_l l z)) 0 := fun s =>
      ((differentiable_G_entire L d_H (basisA0 (col c)) (basisB (col c)) (basisA (col c))
        (fun i => α i + s i)).analyticAt _).comp (hwFun_an l 0 (Metric.mem_ball_self (rE_pos A B)))
    rw [taylorSeriesAtZero_finset_sum S_pert
      (fun s z => (∏ i : Fin P.m, (Nat.choose (α i + s i) (α i) : ℂ) * (eps_li l i z) ^ (s i)) *
        G_entire L d_H (basisA0 (col c)) (basisB (col c)) (basisA (col c)) (fun i => α i + s i) (wFun_l l z))
      (fun s _ => (hE_an s).mul (hG_an s)), map_sum]
    dsimp only [S_row]
    rw [Finset.sum_product]
    refine Finset.sum_congr rfl fun s _ => ?_
    rw [taylorSeriesAtZero_mul (hE_an s) (hG_an s), PowerSeries.coeff_mul,
      Finset.Nat.sum_antidiagonal_eq_sum_range_succ (fun t₁ t₂ =>
        PowerSeries.coeff t₁ (taylorSeriesAtZero _) * PowerSeries.coeff t₂ (taylorSeriesAtZero _))]
    refine Finset.sum_congr rfl fun t₁ _ => ?_
    simp only [coeff_taylorSeriesAtZero]
    rfl
  · -- Sub-condition 5: 0 ≤ w_tau f r
    intro f _ r
    exact Finset.sum_nonneg fun i _ => mul_nonneg (hwR_pos i).le (Nat.cast_nonneg _)
  · -- Sub-condition 6: ‖∏ r, ξ r (f r)‖ ≤ C_ξ * exp (-ν * ∑ r, w_tau f r)
    intro f hf
    rw [norm_prod]
    have hrow_bd : ∀ r : Fin M_H,
        ‖ξ r (f r)‖ ≤
          ((4 * C_eps_nu) ^ (H / wR ⟨0, P.hm_pos⟩) * (1 / P.ρ₀) ^ (H / (P.v₀ : ℝ))) *
            Real.exp (-ν * w_tau f r) := by
      intro r
      have hfr : f r ∈ S_row r := Fintype.mem_piFinset.mp hf r
      dsimp only [S_row] at hfr
      rw [Finset.mem_product, Finset.mem_range] at hfr
      rcases hfr with ⟨hs_mem, ht1_lt⟩
      let lj := e_row.symm r
      let l := lj.1
      let t := (idx lj.2).1
      let α := (idx lj.2).2
      have ht1_le : (f r).2 ≤ t := Nat.le_of_lt_succ ht1_lt
      have ht_le_H : (t : ℝ) ≤ H / (P.v₀ : ℝ) := by
        have hj_mem : (e_IV lj.2).1 ∈ I_V := (e_IV lj.2).2
        have hmem := (mem_weightedSimplex hH_pos.le _).mp hj_mem
        rw [Fin.sum_univ_succ] at hmem
        simp only [v, Fin.cons_zero, Fin.cons_succ] at hmem
        have hnn : 0 ≤ ∑ i : Fin P.m, wR i / (P.θ : ℝ) * ((e_IV lj.2).1 i.succ : ℝ) :=
          Finset.sum_nonneg fun i _ => mul_nonneg (div_pos (hwR_pos i) P.hθ0).le (Nat.cast_nonneg _)
        rw [le_div_iff₀ P.hv₀_pos, mul_comm]
        have ht_eq : (e_IV lj.2).1 0 = t := rfl
        rw [ht_eq] at hmem
        linarith
      have hα_sum : ((∑ i : Fin P.m, α i : ℕ) : ℝ) ≤ H / wR ⟨0, P.hm_pos⟩ := by
        have hα_wt : ∑ i : Fin P.m, wR i * (α i : ℝ) ≤ H :=
          alpha_weight_le_of_mem_IV P.hv₀_pos P.hθ0 P.hθ1.le hH_pos.le wR hwR_pos (e_IV lj.2).1 (e_IV lj.2).2
        exact sum_a_le_H_div_w1 P.hm_pos wR (hwR_pos ⟨0, P.hm_pos⟩) hw_le_all α hα_wt
      have hs_sum : ((∑ i : Fin P.m, (f r).1 i : ℕ) : ℝ) ≤ H / wR ⟨0, P.hm_pos⟩ := by
        have hs_wt : ∑ i : Fin P.m, wR i * ((f r).1 i : ℝ) ≤ H :=
          (mem_weightedSimplex hH_pos.le _).mp hs_mem
        exact sum_a_le_H_div_w1 P.hm_pos wR (hwR_pos ⟨0, P.hm_pos⟩) hw_le_all (f r).1 hs_wt
      -- Apply Cauchy inequality to E_fun on Metric.sphere 0 P.ρ₀
      let E_fun : ℂ → ℂ := fun z =>
        ∏ i : Fin P.m, (Nat.choose (α i + (f r).1 i) (α i) : ℂ) * (eps_li l i z) ^ ((f r).1 i)
      have hE_diff : DiffContOnCl ℂ E_fun (Metric.ball 0 P.ρ₀) := by
        have hE_an_ball : AnalyticOnNhd ℂ E_fun (Metric.ball (0 : ℂ) (rE A B)) := by
          intro z hz
          have hfin : E_fun = ∏ i : Fin P.m, fun w =>
              (Nat.choose (α i + (f r).1 i) (α i) : ℂ) * (eps_li l i w) ^ ((f r).1 i) := by ext w; simp [E_fun]
          rw [hfin]
          exact Finset.analyticAt_prod Finset.univ fun i _ =>
            analyticAt_const.mul ((heps_an l i z hz).pow _)
        refine ⟨(hE_an_ball.differentiableOn).mono (Metric.ball_subset_ball hρ₀_lt_rE.le),
          (hE_an_ball.continuousOn).mono ?_⟩
        exact (Metric.closure_ball_subset_closedBall).trans hρ₀_ball_sub
      have hE_sphere : ∀ z ∈ Metric.sphere (0 : ℂ) P.ρ₀,
          ‖E_fun z‖ ≤ (4 * C_eps_nu) ^ (H / wR ⟨0, P.hm_pos⟩) * Real.exp (-ν * w_tau f r) := by
        intro z hz
        have hz_norm : ‖z‖ = P.ρ₀ := by simpa [Metric.mem_sphere, dist_zero_right] using hz
        have heps_bd : ∀ i : Fin P.m, ‖eps_li l i z‖ ≤ C_eps_nu * Real.exp (-(ν * wR i)) := by
          intro i
          have hq1 : (1 : ℝ) < (q i : ℝ) := by
            have : (2 : ℝ) ≤ (q i : ℝ) := by exact_mod_cast hq2 i
            linarith
          have hw_lt : wR i - 1 < Real.log (q i : ℝ) := by
            have h2 : (2 : ℝ) ≤ (q i : ℝ) := by exact_mod_cast hq2 i
            have hlog_nn : 0 ≤ Real.log (q i : ℝ) := Real.log_nonneg (by linarith)
            have hlt : (w i : ℝ) < Real.log (q i : ℝ) + 1 := by
              rw [hw_def]; exact Nat.ceil_lt_add_one hlog_nn
            linarith
          have hNi_lt : (P.κ₀ : ℝ) * wR i < (N i : ℝ) + 1 := by
            have hc : (P.κ₀ : ℝ) * wR i ≤ (N i : ℝ) := Nat.le_ceil _
            linarith
          have htau_bd : ‖tauFun A B (N i) z‖ ≤ 2 * (1 : ℝ) * Real.exp (-ν * wR i) := by
            refine norm_tauFun_le_of_rE A B (N i) le_rfl hν_pos.le P.hκ₀ hNi_lt ?_
            rw [hz_norm]
            exact le_min P.hρ₀_le_half hρ₀_tau
          have htau_bd' : ‖tauFun A B (N i) z‖ ≤ 2 * (1 : ℝ) * Real.exp (-(ν * wR i)) := by
            simpa [neg_mul] using htau_bd
          have hnorm_e := norm_eps_le (e := e) (C_ℓ := 1) hq1 hν_pos (Nat.cast_nonneg P.K) hc_τ.le
            zero_le_one (hlam_norm l) (happrox i) hw_lt htau_bd'
          simpa [eps_li, epsFun, C_eps_nu] using hnorm_e
        dsimp only [E_fun]
        rw [norm_prod]
        calc ∏ i : Fin P.m, ‖(Nat.choose (α i + (f r).1 i) (α i) : ℂ) * (eps_li l i z) ^ ((f r).1 i)‖
            ≤ ∏ i : Fin P.m,
                ((2 : ℝ) ^ (α i + (f r).1 i) * (C_eps_nu * Real.exp (-(ν * wR i))) ^ ((f r).1 i)) := by
              gcongr with i
              rw [norm_mul, Complex.norm_natCast, norm_pow]
              exact mul_le_mul (choose_le_two_pow _ _)
                (pow_le_pow_left₀ (norm_nonneg _) (heps_bd i) _)
                (pow_nonneg (norm_nonneg _) _) (by positivity)
          _ = (2 : ℝ) ^ (∑ i : Fin P.m, (α i + (f r).1 i)) *
              C_eps_nu ^ (∑ i : Fin P.m, (f r).1 i) *
              Real.exp (-ν * w_tau f r) := by
              simp_rw [mul_pow, Finset.prod_mul_distrib, Finset.prod_pow_eq_pow_sum,
                ← Real.exp_nat_mul, ← Real.exp_sum, mul_assoc]
              congr 2
              congr 1
              rw [Finset.mul_sum]
              refine Finset.sum_congr rfl fun i _ => ?_
              ring
          _ ≤ (4 * C_eps_nu) ^ (H / wR ⟨0, P.hm_pos⟩) * Real.exp (-ν * w_tau f r) := by
              gcongr
              have hsum_add : ((∑ i : Fin P.m, (α i + (f r).1 i) : ℕ) : ℝ) ≤ 2 * (H / wR ⟨0, P.hm_pos⟩) := by
                rw [Finset.sum_add_distrib, Nat.cast_add]; linarith
              have h2pow : (2 : ℝ) ^ (∑ i : Fin P.m, (α i + (f r).1 i)) ≤
                  (4 : ℝ) ^ (H / wR ⟨0, P.hm_pos⟩) := by
                calc (2 : ℝ) ^ (∑ i : Fin P.m, (α i + (f r).1 i))
                    = (2 : ℝ) ^ ((∑ i : Fin P.m, (α i + (f r).1 i) : ℕ) : ℝ) := (Real.rpow_natCast _ _).symm
                  _ ≤ (2 : ℝ) ^ (2 * (H / wR ⟨0, P.hm_pos⟩)) :=
                      Real.rpow_le_rpow_of_exponent_le (by norm_num) hsum_add
                  _ = ((2 : ℝ) ^ (2 : ℝ)) ^ (H / wR ⟨0, P.hm_pos⟩) := by rw [Real.rpow_mul (by norm_num)]
                  _ = (4 : ℝ) ^ (H / wR ⟨0, P.hm_pos⟩) := by norm_num
              have hCpow : C_eps_nu ^ (∑ i : Fin P.m, (f r).1 i) ≤
                  C_eps_nu ^ (H / wR ⟨0, P.hm_pos⟩) := by
                rw [← Real.rpow_natCast]
                exact Real.rpow_le_rpow_of_exponent_le hC_eps_nu_ge1 hs_sum
              rw [Real.mul_rpow (by norm_num) hC_eps_nu_pos.le]
              exact mul_le_mul h2pow hCpow (by positivity) (by positivity)
      have hcauchy := norm_iteratedDeriv_div_factorial_le P.hρ₀_pos hE_diff hE_sphere (f r).2
      have hρ_pow : P.ρ₀ ^ (-((f r).2 : ℤ)) ≤ (1 / P.ρ₀) ^ (H / (P.v₀ : ℝ)) := by
        rw [zpow_neg, zpow_natCast, ← inv_pow, ← one_div, ← Real.rpow_natCast]
        refine Real.rpow_le_rpow_of_exponent_le h1_div_ρ₀_ge1 ?_
        exact le_trans (Nat.cast_le.mpr ht1_le) ht_le_H
      calc ‖ξ r (f r)‖
          ≤ ((4 * C_eps_nu) ^ (H / wR ⟨0, P.hm_pos⟩) * Real.exp (-ν * w_tau f r)) *
              P.ρ₀ ^ (-((f r).2 : ℤ)) := hcauchy
        _ ≤ ((4 * C_eps_nu) ^ (H / wR ⟨0, P.hm_pos⟩) * Real.exp (-ν * w_tau f r)) *
              (1 / P.ρ₀) ^ (H / (P.v₀ : ℝ)) := by gcongr
        _ = ((4 * C_eps_nu) ^ (H / wR ⟨0, P.hm_pos⟩) * (1 / P.ρ₀) ^ (H / (P.v₀ : ℝ))) *
              Real.exp (-ν * w_tau f r) := by ring
    calc ∏ r : Fin M_H, ‖ξ r (f r)‖
        ≤ ∏ r : Fin M_H,
            (((4 * C_eps_nu) ^ (H / wR ⟨0, P.hm_pos⟩) * (1 / P.ρ₀) ^ (H / (P.v₀ : ℝ))) *
              Real.exp (-ν * w_tau f r)) := by
          gcongr with r; exact hrow_bd r
      _ = C_ξ * Real.exp (-ν * ∑ r : Fin M_H, w_tau f r) := by
          rw [Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ, Fintype.card_fin,
            ← Real.exp_sum, ← Finset.mul_sum]
  · -- Sub-condition 7: w_alpha r + w_tau f r ≤ P.A * H → β f r ∈ B_A
    intro f _ r hle
    rw [mem_weightedSimplex hH_pos.le]
    have hsum : ∑ i : Fin P.m, wA i * (β f r i : ℝ) =
        (∑ i : Fin P.m, wR i * ((e_IV (e_row.symm r).2).1 i.succ : ℝ) + w_tau f r) / (P.A : ℝ) := by
      dsimp only [wA, β, w_tau]
      rw [← Finset.sum_add_distrib, Finset.sum_div]
      refine Finset.sum_congr rfl fun i _ => ?_
      have hα_eq : (idx (e_row.symm r).2).2 i = (e_IV (e_row.symm r).2).1 i.succ := rfl
      rw [hα_eq]
      push_cast
      ring
    rw [hsum, div_le_iff₀ P.hA_pos]
    linarith
  · -- Sub-condition 8: v_mat r (f r) c = ∑' k, γ f r k * G_entire_taylor_coeff ...
    intro f _ r c
    let lj := e_row.symm r
    let l := lj.1
    have hw_diff : DiffContOnCl ℂ (wFun_l l) (Metric.ball 0 P.ρ₀) := by
      refine ⟨((hwFun_an l).differentiableOn).mono (Metric.ball_subset_ball hρ₀_lt_rE.le),
        ((hwFun_an l).continuousOn).mono ((Metric.closure_ball_subset_closedBall).trans hρ₀_ball_sub)⟩
    have hR2_4_ge1 : 1 ≤ R_2 P.K / 4 := by
      rw [hR_2_eq P.K]
      have : 0 ≤ C_0 * (P.K : ℝ) ^ ((e : ℝ) / 2) := mul_nonneg hC_0.le (Real.rpow_nonneg (Nat.cast_nonneg _) _)
      linarith
    have hw_sphere : ∀ z ∈ Metric.sphere (0 : ℂ) P.ρ₀, ‖wFun_l l z‖ ≤ R_2 P.K / 4 := by
      intro z hz
      have hz_le_rE : ‖z‖ ≤ rE A B := by
        have : ‖z‖ = P.ρ₀ := by simpa [Metric.mem_sphere, dist_zero_right] using hz
        linarith
      calc ‖z_Q l + ellFun A B z‖
          ≤ ‖z_Q l‖ + ‖ellFun A B z‖ := norm_add_le _ _
        _ ≤ C_0 * (P.K : ℝ) ^ ((e : ℝ) / 2) + 2 := add_le_add (hz_norm l) (norm_ellFun_le_two A B hz_le_rE)
        _ ≤ R_2 P.K / 4 := by rw [hR_2_eq P.K]; linarith
    exact taylorCoeff_comp_entire
      (differentiable_G_entire L d_H (basisA0 (col c)) (basisB (col c)) (basisA (col c)) (β f r))
      P.hρ₀_pos hR2_4_ge1 hw_diff hw_sphere ((idx lj.2).1 - (f r).2)
  · -- Sub-condition 9: ‖γ f r k‖ ≤ C₁ * (R_2 P.K / 4) ^ k
    intro f _ r k
    let lj := e_row.symm r
    let l := lj.1
    let t := (idx lj.2).1
    have ht_le_H : (t : ℝ) ≤ H / (P.v₀ : ℝ) := by
      have hj_mem : (e_IV lj.2).1 ∈ I_V := (e_IV lj.2).2
      have hmem := (mem_weightedSimplex hH_pos.le _).mp hj_mem
      rw [Fin.sum_univ_succ] at hmem
      simp only [v, Fin.cons_zero, Fin.cons_succ] at hmem
      have hnn : 0 ≤ ∑ i : Fin P.m, wR i / (P.θ : ℝ) * ((e_IV lj.2).1 i.succ : ℝ) :=
        Finset.sum_nonneg fun i _ => mul_nonneg (div_pos (hwR_pos i) P.hθ0).le (Nat.cast_nonneg _)
      rw [le_div_iff₀ P.hv₀_pos, mul_comm]
      have ht_eq : (e_IV lj.2).1 0 = t := rfl
      rw [ht_eq] at hmem
      linarith
    have hw_diff : DiffContOnCl ℂ (wFun_l l) (Metric.ball 0 P.ρ₀) :=
      ⟨((hwFun_an l).differentiableOn).mono (Metric.ball_subset_ball hρ₀_lt_rE.le),
       ((hwFun_an l).continuousOn).mono ((Metric.closure_ball_subset_closedBall).trans hρ₀_ball_sub)⟩
    have hw_pow_diff : DiffContOnCl ℂ (fun z => (wFun_l l z) ^ k) (Metric.ball 0 P.ρ₀) :=
      ⟨hw_diff.differentiableOn.pow k, hw_diff.continuousOn.pow k⟩
    have hw_pow_sphere : ∀ z ∈ Metric.sphere (0 : ℂ) P.ρ₀, ‖(wFun_l l z) ^ k‖ ≤ (R_2 P.K / 4) ^ k := by
      intro z hz
      rw [norm_pow]
      have hz_le_rE : ‖z‖ ≤ rE A B := by
        have : ‖z‖ = P.ρ₀ := by simpa [Metric.mem_sphere, dist_zero_right] using hz
        linarith
      refine pow_le_pow_left₀ (norm_nonneg _) ?_ k
      calc ‖z_Q l + ellFun A B z‖
          ≤ ‖z_Q l‖ + ‖ellFun A B z‖ := norm_add_le _ _
        _ ≤ C_0 * (P.K : ℝ) ^ ((e : ℝ) / 2) + 2 := add_le_add (hz_norm l) (norm_ellFun_le_two A B hz_le_rE)
        _ ≤ R_2 P.K / 4 := by rw [hR_2_eq P.K]; linarith
    have hcauchy := norm_iteratedDeriv_div_factorial_le P.hρ₀_pos hw_pow_diff hw_pow_sphere (t - (f r).2)
    have hρ_pow : P.ρ₀ ^ (-((t - (f r).2 : ℕ) : ℤ)) ≤ C₁ := by
      rw [zpow_neg, zpow_natCast, ← inv_pow, ← one_div, ← Real.rpow_natCast]
      refine Real.rpow_le_rpow_of_exponent_le h1_div_ρ₀_ge1 ?_
      exact le_trans (Nat.cast_le.mpr (Nat.sub_le t (f r).2)) ht_le_H
    calc ‖γ f r k‖
        ≤ (R_2 P.K / 4) ^ k * P.ρ₀ ^ (-((t - (f r).2 : ℕ) : ℤ)) := hcauchy
      _ ≤ (R_2 P.K / 4) ^ k * C₁ := mul_le_mul_of_nonneg_left hρ_pow (pow_nonneg (by linarith [hR2_ge1]) k)
      _ = C₁ * (R_2 P.K / 4) ^ k := mul_comm _ _
  · -- Sub-condition 10: Prefactor bound ≤ E_err + ε
    set M_max : ℝ :=
      (C_Θ * Real.exp (c_Θ * (R_2 P.K) ^ 2)) ^ (H / (P.w₀ : ℝ)) *
        (2 * R_2 P.K) ^ (H / wR ⟨0, P.hm_pos⟩)
    set C_Φ_pt : ℝ := C_Φ * Real.exp (c_Φ * (P.K : ℝ) ^ e)
    set C_Φ_all : ℝ := C_Φ_pt ^ (d_H * M_H)
    set E_err : ℝ := C_tot / (P.C_w : ℝ) + 2 * Real.log (1 / P.ρ₀) / (P.v₀ : ℝ) +
      Real.log (4 * C_ε P.K * R_2 P.K) / wR ⟨0, P.hm_pos⟩
    have hI_V_pos : 0 < I_V.card := Finset.card_pos.mpr (weightedSimplex_nonempty v hv hH_pos.le)
    have hK_pos : 0 < P.K := P.hK_ge1
    have hMH_pos : 0 < M_H := Nat.mul_pos hK_pos hI_V_pos
    have hMH_R_pos : (0 : ℝ) < (M_H : ℝ) := by exact_mod_cast hMH_pos
    have hS_pert_ne : S_pert.Nonempty := weightedSimplex_nonempty wR hwR_pos hH_pos.le
    have hS_row_pos : ∀ r : Fin M_H, 0 < (S_row r).card := fun r => by
      dsimp only [S_row]
      rw [Finset.card_product]
      exact Nat.mul_pos (Finset.card_pos.mpr hS_pert_ne) (by simp)
    have hpi_pos : (0 : ℝ) < ((Fintype.piFinset S_row).card : ℝ) := by
      have : 0 < (Fintype.piFinset S_row).card := by
        rw [Fintype.card_piFinset]
        exact Finset.prod_pos fun r _ => hS_row_pos r
      exact_mod_cast this
    have hC_Φ_pt_ge1 : 1 ≤ C_Φ_pt := by
      have : 1 ≤ Real.exp (c_Φ * (P.K : ℝ) ^ e) := Real.one_le_exp (by positivity)
      dsimp only [C_Φ_pt]; nlinarith
    have hC_Φ_pt_pos : 0 < C_Φ_pt := lt_of_lt_of_le zero_lt_one hC_Φ_pt_ge1
    have hC_Φ_all_pos : 0 < C_Φ_all := pow_pos hC_Φ_pt_pos _
    have hM_max_pos : 0 < M_max := by
      dsimp only [M_max]
      exact mul_pos (Real.rpow_pos_of_pos (mul_pos (by linarith) (Real.exp_pos _)) _)
        (Real.rpow_pos_of_pos (by linarith) _)
    have hfact_pos : (0 : ℝ) < (Nat.factorial M_H : ℝ) := by exact_mod_cast Nat.factorial_pos M_H
    -- Split the logarithm into 5 pieces
    have hlog_split :
        Real.log (C_Φ_all * ((Fintype.piFinset S_row).card : ℝ) * C_ξ *
          (Nat.factorial M_H : ℝ) * (2 * C₁ * M_max) ^ M_H) =
        Real.log C_Φ_all + Real.log ((Fintype.piFinset S_row).card : ℝ) + Real.log C_ξ +
          Real.log (Nat.factorial M_H : ℝ) + (M_H : ℝ) * (Real.log 2 + Real.log C₁ + Real.log M_max) := by
      rw [Real.log_mul (by positivity) (by positivity),
          Real.log_mul (by positivity) (by positivity),
          Real.log_mul (by positivity) (by positivity),
          Real.log_mul (by positivity) (by positivity),
          Real.log_pow (2 * C₁ * M_max) M_H,
          Real.log_mul (by positivity) hM_max_pos.ne',
          Real.log_mul (by norm_num) hC₁_pos.ne']
    rw [hlog_split]
    -- Piece 1: log C_Φ_all
    have h1_CΦ : Real.log C_Φ_all ≤ (M_H : ℝ) * H * ((Real.log C_Φ + c_Φ * (P.K : ℝ) ^ e) / (P.w₀ : ℝ)) := by
      have hw0_pos : (0 : ℝ) < (P.w₀ : ℝ) := by
        rw [P.hw₀_eq]; push_cast
        have hCw : (0 : ℝ) < (P.C_w : ℝ) := by exact_mod_cast P.hCw_ge1
        have hK : (0 : ℝ) < (P.K : ℝ) := by exact_mod_cast hK_pos
        positivity
      have hdH_le : (d_H : ℝ) ≤ H / (P.w₀ : ℝ) := Nat.floor_le (div_nonneg hH_pos.le hw0_pos.le)
      dsimp only [C_Φ_all, C_Φ_pt]
      rw [Real.log_pow, Nat.cast_mul, Real.log_mul (by linarith) (Real.exp_pos _).ne', Real.log_exp]
      have hlog_nn : 0 ≤ Real.log C_Φ + c_Φ * (P.K : ℝ) ^ e :=
        add_nonneg (Real.log_nonneg hC_Φ) (by positivity)
      calc (d_H : ℝ) * (M_H : ℝ) * (Real.log C_Φ + c_Φ * (P.K : ℝ) ^ e)
          ≤ (H / (P.w₀ : ℝ)) * (M_H : ℝ) * (Real.log C_Φ + c_Φ * (P.K : ℝ) ^ e) := by gcongr
        _ = (M_H : ℝ) * H * ((Real.log C_Φ + c_Φ * (P.K : ℝ) ^ e) / (P.w₀ : ℝ)) := by ring
    -- Piece 2: log M_max
    have h2_Mmax : Real.log M_max =
        H * ((Real.log C_Θ + c_Θ * (R_2 P.K) ^ 2) / (P.w₀ : ℝ) +
             Real.log (2 * R_2 P.K) / wR ⟨0, P.hm_pos⟩) := by
      dsimp only [M_max]
      rw [Real.log_mul (Real.rpow_pos_of_pos (mul_pos (by linarith) (Real.exp_pos _)) _).ne'
            (Real.rpow_pos_of_pos (by linarith) _).ne',
          Real.log_rpow (mul_pos (by linarith) (Real.exp_pos _)),
          Real.log_rpow (by linarith),
          Real.log_mul (by linarith) (Real.exp_pos _).ne', Real.log_exp]
      ring
    -- Piece 3: log C₁
    have h3_C1 : Real.log C₁ = H * (Real.log (1 / P.ρ₀) / (P.v₀ : ℝ)) := by
      dsimp only [C₁]
      rw [Real.log_rpow h1_div_ρ₀_pos]
      ring
    -- Piece 4: log C_ξ
    have h4_Cξ : Real.log C_ξ =
        (M_H : ℝ) * H * (Real.log (4 * C_eps_nu) / wR ⟨0, P.hm_pos⟩ + Real.log (1 / P.ρ₀) / (P.v₀ : ℝ)) := by
      dsimp only [C_ξ]
      rw [Real.log_pow, Real.log_mul (Real.rpow_pos_of_pos (by positivity) _).ne'
            (Real.rpow_pos_of_pos h1_div_ρ₀_pos _).ne',
          Real.log_rpow (by positivity), Real.log_rpow h1_div_ρ₀_pos]
      ring
    -- Piece 5: log (card (piFinset S_row))
    have h5_pi : Real.log ((Fintype.piFinset S_row).card : ℝ) ≤
        (M_H : ℝ) * ((P.m : ℝ) + 1) * Real.log (H + 1) := by
      have hcard_le : ((Fintype.piFinset S_row).card : ℝ) ≤ ((H + 1) ^ (P.m + 1)) ^ M_H := by
        rw [Fintype.card_piFinset, Nat.cast_prod]
        calc ∏ r : Fin M_H, ((S_row r).card : ℝ)
            ≤ ∏ _r : Fin M_H, (H + 1) ^ (P.m + 1) := by
              gcongr with r
              dsimp only [S_row]
              rw [Finset.card_product, Finset.card_range, Nat.cast_mul]
              have hS_bd : (S_pert.card : ℝ) ≤ (H + 1) ^ P.m := by
                have hnat := card_weightedSimplex_le_pow wR hwR_pos hw_ge1_all hH_pos.le
                have hfl : (Nat.floor H : ℝ) + 1 ≤ H + 1 := by linarith [Nat.floor_le hH_pos.le]
                calc (S_pert.card : ℝ) ≤ ((Nat.floor H + 1 : ℕ) : ℝ) ^ P.m := by exact_mod_cast hnat
                  _ = ((Nat.floor H : ℝ) + 1) ^ P.m := by push_cast; rfl
                  _ ≤ (H + 1) ^ P.m := pow_le_pow_left₀ (by positivity) hfl P.m
              have ht_bd : (((idx (e_row.symm r).2).1 + 1 : ℕ) : ℝ) ≤ H + 1 := by
                have hj_mem : (e_IV (e_row.symm r).2).1 ∈ I_V := (e_IV (e_row.symm r).2).2
                have hmem := (mem_weightedSimplex hH_pos.le _).mp hj_mem
                rw [Fin.sum_univ_succ] at hmem
                simp only [v, Fin.cons_zero, Fin.cons_succ] at hmem
                have hnn : 0 ≤ ∑ i : Fin P.m, wR i / (P.θ : ℝ) * ((e_IV (e_row.symm r).2).1 i.succ : ℝ) :=
                  Finset.sum_nonneg fun i _ => mul_nonneg (div_pos (hwR_pos i) P.hθ0).le (Nat.cast_nonneg _)
                have hv1 : (1 : ℝ) ≤ (P.v₀ : ℝ) := by exact_mod_cast P.hv₀_ge1
                have ht_le : ((idx (e_row.symm r).2).1 : ℝ) ≤ H := by
                  have ht_eq : (e_IV (e_row.symm r).2).1 0 = (idx (e_row.symm r).2).1 := rfl
                  rw [ht_eq] at hmem
                  nlinarith [Nat.cast_nonneg (α := ℝ) (idx (e_row.symm r).2).1]
                push_cast; linarith
              calc (S_pert.card : ℝ) * (((idx (e_row.symm r).2).1 + 1 : ℕ) : ℝ)
                  ≤ (H + 1) ^ P.m * (H + 1) := mul_le_mul hS_bd ht_bd (by positivity) (by positivity)
                _ = (H + 1) ^ (P.m + 1) := by rw [pow_succ]
          _ = ((H + 1) ^ (P.m + 1)) ^ M_H := by simp
      calc Real.log ((Fintype.piFinset S_row).card : ℝ)
          ≤ Real.log (((H + 1) ^ (P.m + 1)) ^ M_H) := Real.log_le_log hpi_pos hcard_le
        _ = (M_H : ℝ) * (((P.m + 1 : ℕ) : ℝ) * Real.log (H + 1)) := by
            rw [Real.log_pow, Real.log_pow]
        _ = (M_H : ℝ) * ((P.m : ℝ) + 1) * Real.log (H + 1) := by push_cast; ring
    -- Piece 6: log (M_H!)
    have h6_fact : Real.log (Nat.factorial M_H : ℝ) ≤
        (M_H : ℝ) * (Real.log (P.K : ℝ) + ((P.m : ℝ) + 1) * Real.log (H + 1)) := by
      have hv_ge1 : ∀ j : Fin (P.m + 1), 1 ≤ v j := Fin.cases
        (by change (1 : ℝ) ≤ (P.v₀ : ℝ); exact_mod_cast P.hv₀_ge1)
        (fun i => by
          dsimp only [v]
          rw [Fin.cons_succ, one_le_div P.hθ0]
          linarith [hw_ge1_all i, P.hθ1])
      have hIV_bd : (I_V.card : ℝ) ≤ (H + 1) ^ (P.m + 1) := by
        have hnat := card_weightedSimplex_le_pow v hv hv_ge1 hH_pos.le
        have hfl : (Nat.floor H : ℝ) + 1 ≤ H + 1 := by linarith [Nat.floor_le hH_pos.le]
        calc (I_V.card : ℝ) ≤ ((Nat.floor H + 1 : ℕ) : ℝ) ^ (P.m + 1) := by exact_mod_cast hnat
          _ = ((Nat.floor H : ℝ) + 1) ^ (P.m + 1) := by push_cast; rfl
          _ ≤ (H + 1) ^ (P.m + 1) := pow_le_pow_left₀ (by positivity) hfl (P.m + 1)
      have hMH_bd : (M_H : ℝ) ≤ (P.K : ℝ) * (H + 1) ^ (P.m + 1) := by
        dsimp only [M_H]; rw [Nat.cast_mul]; gcongr
      have hfact_le : (Nat.factorial M_H : ℝ) ≤ (M_H : ℝ) ^ M_H := by
        exact_mod_cast Nat.factorial_le_pow M_H
      calc Real.log (Nat.factorial M_H : ℝ)
          ≤ Real.log ((M_H : ℝ) ^ M_H) := Real.log_le_log hfact_pos hfact_le
        _ = (M_H : ℝ) * Real.log (M_H : ℝ) := Real.log_pow _ _
        _ ≤ (M_H : ℝ) * Real.log ((P.K : ℝ) * (H + 1) ^ (P.m + 1)) := by
            gcongr
        _ = (M_H : ℝ) * (Real.log (P.K : ℝ) + ((P.m : ℝ) + 1) * Real.log (H + 1)) := by
            rw [Real.log_mul (by positivity) (by positivity), Real.log_pow]
            push_cast; ring
    -- Combine Pieces 1-6 and divide by M_H * H
    have hStep3_div :
        (Real.log C_Φ + c_Φ * (P.K : ℝ) ^ e) / (P.w₀ : ℝ) +
          (Real.log C_Θ + c_Θ * (R_2 P.K) ^ 2) / (P.w₀ : ℝ) ≤
          C_tot / (P.C_w : ℝ) - 1 / (P.C_w : ℝ) := by
      have hKe_pos : (0 : ℝ) < (P.K : ℝ) ^ e := pow_pos (by exact_mod_cast hK_pos) e
      have hCw_pos : (0 : ℝ) < (P.C_w : ℝ) := by exact_mod_cast P.hCw_ge1
      have h3 := hstep3_slack P.K P.hK_ge4
      rw [P.hw₀_eq, Nat.cast_mul, Nat.cast_pow, ← add_div, ← sub_div,
        div_le_div_iff₀ (mul_pos hCw_pos hKe_pos) hCw_pos]
      nlinarith
    have hThresh_div : Real.log (4 * C_eps_nu) / wR ⟨0, P.hm_pos⟩ ≤ 1 / (P.C_w : ℝ) := by
      have hCw_pos : (0 : ℝ) < (P.C_w : ℝ) := by exact_mod_cast P.hCw_ge1
      rw [div_le_div_iff₀ (hwR_pos ⟨0, P.hm_pos⟩) hCw_pos]
      have hlt : (P.C_w : ℝ) * Real.log (4 * C_eps_nu) < wR ⟨0, P.hm_pos⟩ := hw1_thresh
      linarith
    have hR2_log : Real.log (2 * R_2 P.K) / wR ⟨0, P.hm_pos⟩ ≤
        Real.log (4 * C_ε P.K * R_2 P.K) / wR ⟨0, P.hm_pos⟩ := by
      gcongr
      have hC1 : 1 ≤ C_ε P.K := hC_ε_ge1 P.K
      nlinarith
    have hvanish :
        (((2 * (P.m : ℝ) + 2) * Real.log (H + 1) + Real.log (P.K : ℝ) + Real.log 2) / H) ≤ ε := by
      have hsqrt_pos : 0 < Real.sqrt H := Real.sqrt_pos.mpr hH_pos
      have hsqrt_ge : (4 * (2 * (P.m : ℝ) + 2) + Real.log (P.K : ℝ) + Real.log 2) / ε + 1 ≤ Real.sqrt H := by
        have h1 : Real.sqrt (((4 * (2 * (P.m : ℝ) + 2) + Real.log (P.K : ℝ) + Real.log 2) / ε + 1) ^ 2) ≤ Real.sqrt H :=
          Real.sqrt_le_sqrt hH_pref
        have hnn : 0 ≤ (4 * (2 * (P.m : ℝ) + 2) + Real.log (P.K : ℝ) + Real.log 2) / ε + 1 := by
          have hlogK : 0 ≤ Real.log (P.K : ℝ) := Real.log_nonneg (by exact_mod_cast hK_pos)
          have hlog2 : 0 ≤ Real.log 2 := Real.log_nonneg (by norm_num)
          positivity
        rwa [Real.sqrt_sq hnn] at h1
      have hlogH := log_add_one_le_four_sqrt hH_ge1
      have hsqrt_le_H : Real.sqrt H ≤ H := by
        have : Real.sqrt H ≤ Real.sqrt (H ^ 2) := Real.sqrt_le_sqrt (by nlinarith)
        rwa [Real.sqrt_sq hH_pos.le] at this
      have hlogK_nn : 0 ≤ Real.log (P.K : ℝ) := Real.log_nonneg (by exact_mod_cast hK_pos)
      have hlog2_nn : 0 ≤ Real.log 2 := Real.log_nonneg (by norm_num)
      rw [div_le_iff₀ hH_pos]
      have hsq : Real.sqrt H * Real.sqrt H = H := Real.mul_self_sqrt hH_pos.le
      have h1_le_sqrt : 1 ≤ Real.sqrt H := by
        rw [← Real.sqrt_one]; exact Real.sqrt_le_sqrt hH_ge1
      have hnum_le : (2 * (P.m : ℝ) + 2) * Real.log (H + 1) + Real.log (P.K : ℝ) + Real.log 2 ≤
          (4 * (2 * (P.m : ℝ) + 2) + Real.log (P.K : ℝ) + Real.log 2) * Real.sqrt H := by
        have h1 : (2 * (P.m : ℝ) + 2) * Real.log (H + 1) ≤ (2 * (P.m : ℝ) + 2) * (4 * Real.sqrt H) :=
          mul_le_mul_of_nonneg_left hlogH (by positivity)
        have h2 : Real.log (P.K : ℝ) + Real.log 2 ≤ (Real.log (P.K : ℝ) + Real.log 2) * Real.sqrt H :=
          le_mul_of_one_le_right (add_nonneg hlogK_nn hlog2_nn) h1_le_sqrt
        linarith
      have hε_mul : 4 * (2 * (P.m : ℝ) + 2) + Real.log (P.K : ℝ) + Real.log 2 ≤ ε * Real.sqrt H := by
        have : (4 * (2 * (P.m : ℝ) + 2) + Real.log (P.K : ℝ) + Real.log 2) / ε ≤ Real.sqrt H := by linarith
        rw [div_le_iff₀ hε] at this; linarith
      calc (2 * (P.m : ℝ) + 2) * Real.log (H + 1) + Real.log (P.K : ℝ) + Real.log 2
          ≤ (4 * (2 * (P.m : ℝ) + 2) + Real.log (P.K : ℝ) + Real.log 2) * Real.sqrt H := hnum_le
        _ ≤ (ε * Real.sqrt H) * Real.sqrt H := mul_le_mul_of_nonneg_right hε_mul hsqrt_pos.le
        _ = ε * H := by rw [mul_assoc, hsq]
    rw [div_le_iff₀ (mul_pos hMH_R_pos hH_pos)]
    have hvanish_mul : (2 * (P.m : ℝ) + 2) * Real.log (H + 1) + Real.log (P.K : ℝ) + Real.log 2 ≤ ε * H :=
      (div_le_iff₀ hH_pos).mp hvanish
    have hmain :
        Real.log C_Φ_all + Real.log ((Fintype.piFinset S_row).card : ℝ) + Real.log C_ξ +
          Real.log (Nat.factorial M_H : ℝ) + (M_H : ℝ) * (Real.log 2 + Real.log C₁ + Real.log M_max) ≤
        (M_H : ℝ) * H *
          (((Real.log C_Φ + c_Φ * (P.K : ℝ) ^ e) / (P.w₀ : ℝ) +
            (Real.log C_Θ + c_Θ * (R_2 P.K) ^ 2) / (P.w₀ : ℝ)) +
           2 * Real.log (1 / P.ρ₀) / (P.v₀ : ℝ) +
           Real.log (4 * C_eps_nu) / wR ⟨0, P.hm_pos⟩ +
           Real.log (2 * R_2 P.K) / wR ⟨0, P.hm_pos⟩) +
        (M_H : ℝ) * ((2 * (P.m : ℝ) + 2) * Real.log (H + 1) + Real.log (P.K : ℝ) + Real.log 2) := by
      rw [h2_Mmax, h3_C1, h4_Cξ]
      have hadd := add_le_add (add_le_add h1_CΦ h5_pi) h6_fact
      calc Real.log C_Φ_all + Real.log ((Fintype.piFinset S_row).card : ℝ) +
              (M_H : ℝ) * H * (Real.log (4 * C_eps_nu) / wR ⟨0, P.hm_pos⟩ + Real.log (1 / P.ρ₀) / (P.v₀ : ℝ)) +
              Real.log (Nat.factorial M_H : ℝ) +
              (M_H : ℝ) * (Real.log 2 + H * (Real.log (1 / P.ρ₀) / (P.v₀ : ℝ)) +
                H * ((Real.log C_Θ + c_Θ * (R_2 P.K) ^ 2) / (P.w₀ : ℝ) + Real.log (2 * R_2 P.K) / wR ⟨0, P.hm_pos⟩))
          = (Real.log C_Φ_all + Real.log ((Fintype.piFinset S_row).card : ℝ) + Real.log (Nat.factorial M_H : ℝ)) +
              ((M_H : ℝ) * H * (Real.log (4 * C_eps_nu) / wR ⟨0, P.hm_pos⟩ + Real.log (1 / P.ρ₀) / (P.v₀ : ℝ)) +
               (M_H : ℝ) * (Real.log 2 + H * (Real.log (1 / P.ρ₀) / (P.v₀ : ℝ)) +
                 H * ((Real.log C_Θ + c_Θ * (R_2 P.K) ^ 2) / (P.w₀ : ℝ) + Real.log (2 * R_2 P.K) / wR ⟨0, P.hm_pos⟩))) := by ring
        _ ≤ ((M_H : ℝ) * H * ((Real.log C_Φ + c_Φ * (P.K : ℝ) ^ e) / (P.w₀ : ℝ)) +
              (M_H : ℝ) * ((P.m : ℝ) + 1) * Real.log (H + 1) +
              (M_H : ℝ) * (Real.log (P.K : ℝ) + ((P.m : ℝ) + 1) * Real.log (H + 1))) +
              ((M_H : ℝ) * H * (Real.log (4 * C_eps_nu) / wR ⟨0, P.hm_pos⟩ + Real.log (1 / P.ρ₀) / (P.v₀ : ℝ)) +
               (M_H : ℝ) * (Real.log 2 + H * (Real.log (1 / P.ρ₀) / (P.v₀ : ℝ)) +
                 H * ((Real.log C_Θ + c_Θ * (R_2 P.K) ^ 2) / (P.w₀ : ℝ) + Real.log (2 * R_2 P.K) / wR ⟨0, P.hm_pos⟩))) :=
            add_le_add hadd le_rfl
        _ = _ := by ring
    have hE_comb :
        ((Real.log C_Φ + c_Φ * (P.K : ℝ) ^ e) / (P.w₀ : ℝ) +
         (Real.log C_Θ + c_Θ * (R_2 P.K) ^ 2) / (P.w₀ : ℝ)) +
        2 * Real.log (1 / P.ρ₀) / (P.v₀ : ℝ) +
        Real.log (4 * C_eps_nu) / wR ⟨0, P.hm_pos⟩ +
        Real.log (2 * R_2 P.K) / wR ⟨0, P.hm_pos⟩ ≤ E_err := by
      have hsum := add_le_add (add_le_add hStep3_div hThresh_div) hR2_log
      have hEq1 :
          ((Real.log C_Φ + c_Φ * (P.K : ℝ) ^ e) / (P.w₀ : ℝ) +
           (Real.log C_Θ + c_Θ * (R_2 P.K) ^ 2) / (P.w₀ : ℝ)) +
          2 * Real.log (1 / P.ρ₀) / (P.v₀ : ℝ) +
          Real.log (4 * C_eps_nu) / wR ⟨0, P.hm_pos⟩ +
          Real.log (2 * R_2 P.K) / wR ⟨0, P.hm_pos⟩ =
          (((Real.log C_Φ + c_Φ * (P.K : ℝ) ^ e) / (P.w₀ : ℝ) +
            (Real.log C_Θ + c_Θ * (R_2 P.K) ^ 2) / (P.w₀ : ℝ)) +
           Real.log (4 * C_eps_nu) / wR ⟨0, P.hm_pos⟩ +
           Real.log (2 * R_2 P.K) / wR ⟨0, P.hm_pos⟩) +
          2 * Real.log (1 / P.ρ₀) / (P.v₀ : ℝ) := by ring
      rw [hEq1]
      calc _ ≤ ((C_tot / (P.C_w : ℝ) - 1 / (P.C_w : ℝ)) + 1 / (P.C_w : ℝ) +
              Real.log (4 * C_ε P.K * R_2 P.K) / wR ⟨0, P.hm_pos⟩) +
            2 * Real.log (1 / P.ρ₀) / (P.v₀ : ℝ) := add_le_add hsum le_rfl
        _ = E_err := by dsimp only [E_err]; ring
    have hMHH_nn : 0 ≤ (M_H : ℝ) * H := by positivity
    calc Real.log C_Φ_all + Real.log ((Fintype.piFinset S_row).card : ℝ) + Real.log C_ξ +
            Real.log (Nat.factorial M_H : ℝ) + (M_H : ℝ) * (Real.log 2 + Real.log C₁ + Real.log M_max)
        ≤ (M_H : ℝ) * H *
            (((Real.log C_Φ + c_Φ * (P.K : ℝ) ^ e) / (P.w₀ : ℝ) +
              (Real.log C_Θ + c_Θ * (R_2 P.K) ^ 2) / (P.w₀ : ℝ)) +
             2 * Real.log (1 / P.ρ₀) / (P.v₀ : ℝ) +
             Real.log (4 * C_eps_nu) / wR ⟨0, P.hm_pos⟩ +
             Real.log (2 * R_2 P.K) / wR ⟨0, P.hm_pos⟩) +
          (M_H : ℝ) * ((2 * (P.m : ℝ) + 2) * Real.log (H + 1) + Real.log (P.K : ℝ) + Real.log 2) := hmain
      _ ≤ (M_H : ℝ) * H * E_err + (M_H : ℝ) * (ε * H) :=
          add_le_add (mul_le_mul_of_nonneg_left hE_comb hMHH_nn)
            (mul_le_mul_of_nonneg_left hvanish_mul hMH_R_pos.le)
      _ = (E_err + ε) * ((M_H : ℝ) * H) := by ring

end AnalyticRowExpansion


/-! ## Section 5: Packaged Bridge to `FormalSurjectivityOracle` -/

section PackagedBridge

/-- Scaled oracle radius `R_2_oracle(K) = 4 * (pkg.C_0 * K^(e/2) + 4)` so that
`‖z_Q l + ℓ(z)‖ ≤ R_2_oracle(K) / 4` on `‖z‖ ≤ rE A B`. -/
noncomputable def oracleR2 {A B : ℤ} {L : PeriodPair} {u : ℝ} {e : ℕ}
    (pkg : EllipticGridPackage A B L u e) (k : ℕ) : ℝ :=
  4 * (pkg.C_0 * (k : ℝ) ^ ((e : ℝ) / 2) + 4)

/-- Oracle total constant `C_tot_oracle` providing `+ 1 / C_w` slack over `step3` with `oracleR2`. -/
noncomputable def oracleCtot {A B : ℤ} {L : PeriodPair} {u : ℝ} {e : ℕ}
    (pkg : EllipticGridPackage A B L u e) : ℝ :=
  pkg.c_Φ + Real.log pkg.C_Φ + Real.log pkg.C_Θ + pkg.c_Θ * (32 * pkg.C_0 ^ 2 + 512) + 2

/-- Oracle perturbation constant `C_ε_oracle(K) = max 1 (pkg.C_ε K)`. -/
noncomputable def oracleCε {A B : ℤ} {L : PeriodPair} {u : ℝ} {e : ℕ}
    (pkg : EllipticGridPackage A B L u e) (k : ℕ) : ℝ :=
  max 1 (pkg.C_ε k)

/-- Oracle pointwise `Φ`-multiplier bound `C_Φ_pt(K) = pkg.C_Φ * exp (pkg.c_Φ * K^e)`. -/
noncomputable def oracleCΦpt {A B : ℤ} {L : PeriodPair} {u : ℝ} {e : ℕ}
    (pkg : EllipticGridPackage A B L u e) (k : ℕ) : ℝ :=
  pkg.C_Φ * Real.exp (pkg.c_Φ * (k : ℝ) ^ e)

/-- Oracle weight-separation threshold forcing `w_1 > C_w * log (4 * C_eps_nu)`. -/
noncomputable def oracleThresholds {A B : ℤ} {L : PeriodPair} {u : ℝ} {e : ℕ}
    (pkg : EllipticGridPackage A B L u e)
    (ν : ℝ) (_hν : (e : ℝ) + 1 < ν)
    (P : NonCircularParams e ν C_cheb_uncond (oracleCtot pkg) pkg.r_E' (oracleCε pkg) (oracleR2 pkg))
    (i : Fin P.m) (_prev : Fin i.val → ℕ) : ℕ :=
  Nat.ceil ((P.C_w : ℝ) *
    Real.log (4 * max 1 (pkg.c_τ * Real.exp ν * (P.K : ℝ) ^ ((e : ℝ) / 2) + 2))) + 1

lemma oracleCtot_pos {A B : ℤ} {L : PeriodPair} {u : ℝ} {e : ℕ}
    (pkg : EllipticGridPackage A B L u e) : 0 < oracleCtot pkg := by
  unfold oracleCtot
  have h1 : 0 ≤ Real.log pkg.C_Φ := Real.log_nonneg pkg.hC_Φ
  have h2 : 0 ≤ Real.log pkg.C_Θ := Real.log_nonneg pkg.hC_Θ
  have h3 : 0 < pkg.c_Φ := pkg.hc_Φ
  have h4 : 0 < pkg.c_Θ := pkg.hc_Θ
  positivity

lemma oracleR2_ge_one {A B : ℤ} {L : PeriodPair} {u : ℝ} {e : ℕ}
    (pkg : EllipticGridPackage A B L u e) (k : ℕ) : 1 ≤ oracleR2 pkg k := by
  unfold oracleR2
  have hnn : 0 ≤ pkg.C_0 * (k : ℝ) ^ ((e : ℝ) / 2) :=
    mul_nonneg pkg.hC_0.le (Real.rpow_nonneg (Nat.cast_nonneg k) _)
  linarith

lemma oracleCε_ge_one {A B : ℤ} {L : PeriodPair} {u : ℝ} {e : ℕ}
    (pkg : EllipticGridPackage A B L u e) (k : ℕ) : 1 ≤ oracleCε pkg k :=
  le_max_left _ _

lemma oracleCΦpt_pos {A B : ℤ} {L : PeriodPair} {u : ℝ} {e : ℕ}
    (pkg : EllipticGridPackage A B L u e) (k : ℕ) : 0 < oracleCΦpt pkg k := by
  unfold oracleCΦpt
  have h1 : 0 < pkg.C_Φ := lt_of_lt_of_le zero_lt_one pkg.hC_Φ
  exact mul_pos h1 (Real.exp_pos _)

/-- Step 3 slack bound for `oracleR2` and `oracleCtot`:
for `e ∈ {1, 2}` and `4 ≤ k`,
`c_Φ * k^e + log C_Φ + log C_Θ + c_Θ * (oracleR2 pkg k)^2 ≤ (oracleCtot pkg - 1) * k^e`. -/
lemma step3_oracle_slack {A B : ℤ} {L : PeriodPair} {u : ℝ} {e : ℕ} (he : e = 1 ∨ e = 2)
    (pkg : EllipticGridPackage A B L u e) (k : ℕ) (hk : 4 ≤ k) :
    pkg.c_Φ * (k : ℝ) ^ e + Real.log pkg.C_Φ + Real.log pkg.C_Θ +
      pkg.c_Θ * (oracleR2 pkg k) ^ 2 ≤ (oracleCtot pkg - 1) * (k : ℝ) ^ e := by
  have hk_pos : (0 : ℝ) < (k : ℝ) := by exact_mod_cast (by omega : 0 < k)
  have hk_ge4 : (4 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk
  have hke_ge1 : (1 : ℝ) ≤ (k : ℝ) ^ e := by
    rcases he with rfl | rfl
    · simpa using (by linarith : (1 : ℝ) ≤ (k : ℝ))
    · nlinarith
  have hrpow_sq : ((k : ℝ) ^ ((e : ℝ) / 2)) ^ 2 = (k : ℝ) ^ e := by
    rw [← Real.rpow_natCast ((k : ℝ) ^ ((e : ℝ) / 2)) 2, ← Real.rpow_mul hk_pos.le]
    have hmul : (e : ℝ) / 2 * (2 : ℕ) = (e : ℝ) := by push_cast; ring
    rw [hmul, Real.rpow_natCast]
  have hR2_sq : (oracleR2 pkg k) ^ 2 ≤ (32 * pkg.C_0 ^ 2 + 512) * (k : ℝ) ^ e := by
    set x := pkg.C_0 * (k : ℝ) ^ ((e : ℝ) / 2)
    have h1 : (4 * (x + 4)) ^ 2 ≤ 32 * x ^ 2 + 512 := by nlinarith [sq_nonneg (x - 4)]
    have h2 : x ^ 2 = pkg.C_0 ^ 2 * (k : ℝ) ^ e := by
      dsimp [x]; rw [mul_pow, hrpow_sq]
    dsimp [oracleR2]
    nlinarith [h1, h2, hke_ge1]
  have hlogΦ_nn : 0 ≤ Real.log pkg.C_Φ := Real.log_nonneg pkg.hC_Φ
  have hlogΘ_nn : 0 ≤ Real.log pkg.C_Θ := Real.log_nonneg pkg.hC_Θ
  have hlog_le : Real.log pkg.C_Φ + Real.log pkg.C_Θ ≤ (Real.log pkg.C_Φ + Real.log pkg.C_Θ) * (k : ℝ) ^ e :=
    le_mul_of_one_le_right (add_nonneg hlogΦ_nn hlogΘ_nn) hke_ge1
  have hcΘ_le : pkg.c_Θ * (oracleR2 pkg k) ^ 2 ≤ pkg.c_Θ * (32 * pkg.C_0 ^ 2 + 512) * (k : ℝ) ^ e := by
    nlinarith [hR2_sq, pkg.hc_Θ]
  unfold oracleCtot
  nlinarith

/-- Indexed concrete grid of cardinality `K` extracted from `pkg : EllipticGridPackage A B L u e`
with `O_ring` membership of `(lam, X, Y, Z)` and `z_Q l = lam l * u`. -/
structure ConcreteGridAt {A B : ℤ} {L : PeriodPair} {u : ℝ} {e : ℕ}
    (pkg : EllipticGridPackage A B L u e) (O_ring : ℂ → Prop) (K : ℕ) where
  lam : Fin K → ℂ
  z_Q : Fin K → ℂ
  X : Fin K → ℂ
  Y : Fin K → ℂ
  Z : Fin K → ℂ
  hz_eq : ∀ l : Fin K, z_Q l = lam l * (u : ℂ)
  hlam_O : ∀ l : Fin K, O_ring (lam l)
  hX_O : ∀ l : Fin K, O_ring (X l)
  hY_O : ∀ l : Fin K, O_ring (Y l)
  hZ_O : ∀ l : Fin K, O_ring (Z l)
  hlam_norm : ∀ l : Fin K, ‖lam l‖ ≤ pkg.c_τ * (K : ℝ) ^ ((e : ℝ) / 2)
  hz_not : ∀ l : Fin K, z_Q l ∉ L.lattice
  hz_norm : ∀ l : Fin K, ‖z_Q l‖ ≤ pkg.C_0 * (K : ℝ) ^ ((e : ℝ) / 2)
  hYZ : ∀ l : Fin K, Y l ≠ 0 ∧ Z l ≠ 0
  hX_eq : ∀ l : Fin K, X l / Z l = L.weierstrassP (z_Q l)
  hY_eq : ∀ l : Fin K, Y l / Z l = L.derivWeierstrassP (z_Q l) / 2
  hΦ_le : ∀ l : Fin K,
    ‖Y l * Z l / (WeierstrassSigma.sigma L (z_Q l)) ^ 3‖ ≤ oracleCΦpt pkg K

/-- Canonical single-place integral ring predicate associated with `pkg : EllipticGridPackage A B L u e`. -/
def pkgORing {A B : ℤ} {L : PeriodPair} {u : ℝ} {e : ℕ}
    (pkg : EllipticGridPackage A B L u e) : ℂ → Prop :=
  if e = 1 then (fun x => x ∈ pkg.F ∧ IsIntegral ℤ x) else (fun x => ∃ n : ℤ, (n : ℂ) = x)

lemma pkgSinglePlaceAmbient {A B : ℤ} {L : PeriodPair} {u : ℝ} {e : ℕ}
    (he : e = 1 ∨ e = 2) (pkg : EllipticGridPackage A B L u e) :
    SinglePlaceAmbient e (pkgORing pkg) := by
  rcases he with rfl | rfl
  · simpa [pkgORing] using SinglePlaceAmbient.cm pkg.F (pkg.hF_imagQuad rfl)
  · simpa [pkgORing] using SinglePlaceAmbient.general

lemma mem_pkgORing_of_mem_F_isIntegral {A B : ℤ} {L : PeriodPair} {u : ℝ} {e : ℕ}
    (he : e = 1 ∨ e = 2) (pkg : EllipticGridPackage A B L u e)
    {x : ℂ} (hxF : x ∈ pkg.F) (hxInt : IsIntegral ℤ x) :
    pkgORing pkg x := by
  rcases he with rfl | rfl
  · simpa [pkgORing] using ⟨hxF, hxInt⟩
  · simp only [pkgORing, show (2 : ℕ) ≠ 1 by decide, ↓reduceIte]
    rw [pkg.hF_rat rfl] at hxF
    obtain ⟨q, hq⟩ := (bot_le : (⊥ : Subfield ℂ) ≤ (Rat.castHom ℂ).fieldRange) hxF
    have hq' : (q : ℂ) = x := hq
    rw [← hq'] at hxInt ⊢
    obtain ⟨n, hn⟩ := CMArithmeticCore.exists_int_of_rat_isIntegral (q := q) hxInt
    exact ⟨n, by exact_mod_cast hn⟩

/-- Extracts an indexed `ConcreteGridAt pkg (pkgORing pkg) P.K` directly from `pkg.grid_exists`
whenever `pkg.x0 = 0` (the non-torsion cases). -/
noncomputable def concreteGridAt_of_pkg
    {A B : ℤ} {L : PeriodPair} {u : ℝ} {e : ℕ} (he : e = 1 ∨ e = 2)
    (pkg : EllipticGridPackage A B L u e) (hx0 : pkg.x0 = 0)
    {ν : ℝ}
    (P : NonCircularParams e ν C_cheb_uncond (oracleCtot pkg) pkg.r_E' (oracleCε pkg) (oracleR2 pkg)) :
    ConcreteGridAt pkg (pkgORing pkg) P.K := by
  have hK_card : P.K = GridDataAssembly.gridCard e P.L := by
    rw [P.hK_eq, P.hL_eq]
    rfl
  have hL_ge2 : 2 ≤ P.L := by
    rcases he with rfl | rfl
    · have h1 : 4 ≤ P.L ^ 2 := by
        have hk := P.hK_ge4
        rw [hK_card] at hk
        simpa [GridDataAssembly.gridCard] using hk
      nlinarith
    · have h1 : 4 ≤ P.L := by
        have hk := P.hK_ge4
        rw [hK_card] at hk
        simpa [GridDataAssembly.gridCard] using hk
      omega
  have hex := pkg.grid_exists P.L hL_ge2
  let Λ_grid : Finset ℂ := Classical.choose hex
  have hex1 := Classical.choose_spec hex
  let z_of : ℂ → ℂ := Classical.choose hex1
  have hex2 := Classical.choose_spec hex1
  let X_of : ℂ → ℂ := Classical.choose hex2
  have hex3 := Classical.choose_spec hex2
  let Y_of : ℂ → ℂ := Classical.choose hex3
  have hex4 := Classical.choose_spec hex3
  let Z_of : ℂ → ℂ := Classical.choose hex4
  have hspec := Classical.choose_spec hex4
  have hcard : Λ_grid.card = P.K := hspec.1.trans hK_card.symm
  let eΛ : Fin P.K ≃ {x // x ∈ Λ_grid} := (Λ_grid.equivFinOfCardEq hcard).symm
  have hKR : (P.K : ℝ) = (GridDataAssembly.gridCard e P.L : ℝ) := by exact_mod_cast hK_card
  let hpt := fun l : Fin P.K => hspec.2 (eΛ l).1 (eΛ l).2
  exact {
    lam := fun l => (eΛ l).1
    z_Q := fun l => z_of (eΛ l).1
    X := fun l => X_of (eΛ l).1
    Y := fun l => Y_of (eΛ l).1
    Z := fun l => Z_of (eΛ l).1
    hz_eq := fun l => by simpa [hx0] using (hpt l).2.2.2.1
    hlam_O := fun l => mem_pkgORing_of_mem_F_isIntegral he pkg (hpt l).2.1 (hpt l).1
    hX_O := fun l =>
      mem_pkgORing_of_mem_F_isIntegral he pkg (hpt l).2.2.2.2.2.2.2.2.2.2.1 (hpt l).2.2.2.2.2.2.2.1
    hY_O := fun l =>
      mem_pkgORing_of_mem_F_isIntegral he pkg
        ((hpt l).2.2.2.2.2.2.2.2.2.2.2.1 hx0) (hpt l).2.2.2.2.2.2.2.2.1
    hZ_O := fun l =>
      mem_pkgORing_of_mem_F_isIntegral he pkg
        (hpt l).2.2.2.2.2.2.2.2.2.2.2.2.1 (hpt l).2.2.2.2.2.2.2.2.2.1
    hlam_norm := fun l => by rw [hKR]; exact (hpt l).2.2.1
    hz_not := fun l => (hpt l).2.2.2.2.1
    hz_norm := fun l => by rw [hKR]; exact (hpt l).2.2.2.2.2.1
    hYZ := fun l =>
      ⟨(hpt l).2.2.2.2.2.2.2.2.2.2.2.2.2.1, (hpt l).2.2.2.2.2.2.2.2.2.2.2.2.2.2.1⟩
    hX_eq := fun l => (hpt l).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
    hY_eq := fun l => (hpt l).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
    hΦ_le := fun l => by unfold oracleCΦpt; rw [hKR]; exact (hpt l).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2
  }

/-- **Packaged Oracle Step (`concrete_oracle_step_of_surjectivity`):**
Combines Conditions (1), (2), (3), and (4) into the complete body of
`FormalSurjectivityOracle.surjectivity_oracle` directly from `pkg : EllipticGridPackage A B L u e`
(`pkg.x0 = 0`) and a concrete surjectivity witness for `concreteEvFormal` at arbitrarily large `H`,
with zero extra `hρ₀_tau`, `SinglePlaceAmbient`, or `ConcreteGridAt` hypotheses. -/
theorem concrete_oracle_step_of_surjectivity
    {A B : ℤ} {L : PeriodPair} {u : ℝ} {e : ℕ} (he : e = 1 ∨ e = 2)
    (hg₂ : L.g₂ = -4 * (A : ℂ)) (hg₃ : L.g₃ = -4 * (B : ℂ))
    (pkg : EllipticGridPackage A B L u e) (hx0 : pkg.x0 = 0)
    {ν : ℝ} (hν : (e : ℝ) + 1 < ν)
    (P : NonCircularParams e ν C_cheb_uncond (oracleCtot pkg) pkg.r_E' (oracleCε pkg) (oracleR2 pkg))
    (p : Fin P.m → ℤ) (q : Fin P.m → ℕ)
    (hq2 : ∀ i : Fin P.m, 2 ≤ q i)
    (happrox : ∀ i : Fin P.m, |u - (p i : ℝ) / (q i : ℝ)| ≤ ((q i : ℝ)) ^ (-ν))
    (hw_min : P.W_min ≤ (Nat.ceil (Real.log (q ⟨0, P.hm_pos⟩ : ℝ)) : ℝ))
    (hw_mono : ∀ i j : Fin P.m, i ≤ j →
      Nat.ceil (Real.log (q i : ℝ)) ≤ Nat.ceil (Real.log (q j : ℝ)))
    (hw_sep : ∀ i : Fin P.m,
      oracleThresholds pkg ν hν P i
        (fun j => Nat.ceil (Real.log (q ⟨j.val, lt_trans j.isLt i.isLt⟩ : ℝ))) <
        Nat.ceil (Real.log (q i : ℝ)))
    (ε H₀ : ℝ) (hε : 0 < ε)
    (hsurj_wit : ∀ H_min : ℝ, ∃ H : ℝ, H_min ≤ H ∧
      let grid := concreteGridAt_of_pkg he pkg hx0 P
      let w : Fin P.m → ℕ := fun i => Nat.ceil (Real.log (q i : ℝ))
      let wR : Fin P.m → ℝ := fun i => (w i : ℝ)
      let hwR_pos : ∀ i : Fin P.m, 0 < wR i := wR_pos_of_hq2 hq2 rfl
      let v : Fin (P.m + 1) → ℝ := Fin.cons (P.v₀ : ℝ) (fun i => wR i / (P.θ : ℝ))
      let hv : ∀ j, 0 < v j := Fin.cases P.hv₀_pos (fun i => div_pos (hwR_pos i) P.hθ0)
      let I_V := weightedSimplex v hv H
      let idx := ivJetIdx (P.v₀ : ℝ) (P.θ : ℝ) wR I_V
      let d_H : ℕ := Nat.floor (H / (P.w₀ : ℝ))
      Function.Surjective (concreteEvFormal (d_H := d_H) wR hwR_pos H A B
        grid.lam grid.X grid.Y grid.Z p q idx)) :
    ∃ (H : ℝ), max 1 H₀ ≤ H ∧
      let w : Fin P.m → ℕ := fun i => Nat.ceil (Real.log (q i : ℝ))
      let wR : Fin P.m → ℝ := fun i => (w i : ℝ)
      let hwR_pos : ∀ i : Fin P.m, 0 < wR i := wR_pos_of_hq2 hq2 rfl
      let v : Fin (P.m + 1) → ℝ := Fin.cons (P.v₀ : ℝ) (fun i => wR i / (P.θ : ℝ))
      let hv : ∀ j, 0 < v j := Fin.cases P.hv₀_pos (fun i => div_pos (hwR_pos i) P.hθ0)
      let wA : Fin P.m → ℝ := fun i => wR i / (P.A : ℝ)
      let hwA : ∀ i, 0 < wA i := fun i => div_pos (hwR_pos i) P.hA_pos
      let I_V := weightedSimplex v hv H
      let B_A := weightedSimplex wA hwA H
      let M_H : ℕ := P.K * I_V.card
      let N : Fin P.m → ℕ := fun i => Nat.ceil ((P.κ₀ : ℝ) * wR i)
      let τ : Fin P.m → PowerSeries ℂ := fun i => (tauSeries A B (N i)).map (Rat.castHom ℂ)
      let e_IV : Fin I_V.card ≃ {x // x ∈ I_V} := ivWeightOrderEquiv (P.v₀ : ℝ) (P.θ : ℝ) wR I_V
      let idx : Fin I_V.card → JetIdx P.m := ivJetIdx (P.v₀ : ℝ) (P.θ : ℝ) wR I_V
      let e_row : Fin P.K × Fin I_V.card ≃ Fin M_H := finProdFinEquiv
      ∃ (S : Type) (_ : AddCommGroup S) (_ : Module ℂ S)
        (ι_col : Type) (basis : ι_col → S)
        (d_H : ℕ) (a₀ b : ι_col → ℕ) (a_col : ι_col → Fin P.m → ℕ)
        (X Y Z z_Q : Fin P.K → ℂ)
        (ev_formal : S →ₗ[ℂ] (Fin P.K × Fin I_V.card → ℂ)),
        Submodule.span ℂ (Set.range basis) = ⊤ ∧
        (d_H : ℝ) ≤ H / (P.w₀ : ℝ) ∧
        (∀ c : ι_col, a₀ c + b c ≤ d_H) ∧
        (∀ c : ι_col, ∑ i : Fin P.m, wR i * (a_col c i : ℝ) ≤ H) ∧
        (∀ l : Fin P.K, Y l ≠ 0 ∧ Z l ≠ 0) ∧
        (∀ l : Fin P.K, ‖Y l * Z l / (WeierstrassSigma.sigma L (z_Q l)) ^ 3‖ ≤ oracleCΦpt pkg P.K) ∧
        Function.Surjective ev_formal ∧
        (let ev_BL : S →ₗ[ℂ] (Fin P.K × Fin I_V.card → ℂ) :=
          (globalJetAuto idx τ (fun l => psiSeries A B (X l) (Y l) (Z l) d_H)).mulVecLin.comp
            ev_formal
         ∀ (l : Fin P.K) (j : Fin I_V.card) (c : ι_col),
           pkgORing pkg ((∏ i : Fin P.m, (q i : ℂ) ^ ((e_IV j).1 i.succ))⁻¹ *
             ev_BL (basis c) (l, j) *
             (∏ i : Fin P.m, ((q i : ℂ) * (Nat.lcmUpto (N i) : ℂ)) ^ (a_col c i)))) ∧
        (let ev_BL : S →ₗ[ℂ] (Fin P.K × Fin I_V.card → ℂ) :=
          (globalJetAuto idx τ (fun l => psiSeries A B (X l) (Y l) (Z l) d_H)).mulVecLin.comp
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
               Phi_Q A B L (X l) (Y l) (Z l) (z_Q l) 0) ∧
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
                 G_entire_taylor_coeff L d_H (a₀ (col c)) (b (col c)) (a_col (col c))
                   (β f r) k) ∧
             (∀ f ∈ Fintype.piFinset S_row, ∀ r : Fin M_H, ∀ k : ℕ,
               ‖γ f r k‖ ≤ C₁ * (oracleR2 pkg P.K / 4) ^ k) ∧
             (let M_max : ℝ :=
                (pkg.C_Θ * Real.exp (pkg.c_Θ * (oracleR2 pkg P.K) ^ 2)) ^ (H / (P.w₀ : ℝ)) *
                  (2 * oracleR2 pkg P.K) ^ (H / wR ⟨0, P.hm_pos⟩)
              let C_Φ : ℝ := (oracleCΦpt pkg P.K) ^ (d_H * M_H)
              let E_err : ℝ := oracleCtot pkg / (P.C_w : ℝ) + 2 * Real.log (1 / P.ρ₀) / (P.v₀ : ℝ) +
                Real.log (4 * oracleCε pkg P.K * oracleR2 pkg P.K) / wR ⟨0, P.hm_pos⟩
              Real.log (C_Φ * ((Fintype.piFinset S_row).card : ℝ) * C_ξ *
                  (Nat.factorial M_H : ℝ) * (2 * C₁ * M_max) ^ M_H) /
                  ((M_H : ℝ) * H) ≤ E_err + ε)) := by
  let grid := concreteGridAt_of_pkg he pkg hx0 P
  have hamb : SinglePlaceAmbient e (pkgORing pkg) := pkgSinglePlaceAmbient he pkg
  have hρ₀_tau : P.ρ₀ ≤ min (rE A B / 4) ((rE A B / 2) * Real.exp (-ν / (P.κ₀ : ℝ))) := by
    refine le_trans P.hρ₀_tau (min_le_min ?_ ?_)
    · linarith [pkg.hr_E'_le]
    · exact mul_le_mul_of_nonneg_right (by linarith [pkg.hr_E'_le]) (Real.exp_pos _).le
  let H_pref : ℝ := ((4 * (2 * (P.m : ℝ) + 2) + Real.log (P.K : ℝ) + Real.log 2) / ε + 1) ^ 2
  obtain ⟨H, hH_ge_min, hsurj⟩ := hsurj_wit (max (max 1 H₀) H_pref)
  have hH_ge : max 1 H₀ ≤ H := le_trans (le_max_left _ _) hH_ge_min
  have hH_ge1 : 1 ≤ H := le_trans (le_max_left 1 H₀) hH_ge
  have hH_pref : H_pref ≤ H := le_trans (le_max_right _ _) hH_ge_min
  let w : Fin P.m → ℕ := fun i => Nat.ceil (Real.log (q i : ℝ))
  let wR : Fin P.m → ℝ := fun i => (w i : ℝ)
  let hwR_pos : ∀ i : Fin P.m, 0 < wR i := wR_pos_of_hq2 hq2 rfl
  let d_H : ℕ := Nat.floor (H / (P.w₀ : ℝ))
  have hw0_pos : (0 : ℝ) < (P.w₀ : ℝ) := by
    rw [P.hw₀_eq]; push_cast
    have hCw : (0 : ℝ) < (P.C_w : ℝ) := by exact_mod_cast P.hCw_ge1
    have hK : (0 : ℝ) < (P.K : ℝ) := by exact_mod_cast P.hK_ge1
    positivity
  have hcond1 := concrete_cond1 hw0_pos (by linarith : 0 ≤ H) wR hwR_pos L grid.Y grid.Z grid.z_Q
    grid.hYZ grid.hΦ_le
  have hN_trunc : ∀ i : Fin P.m, wR i / (P.θ : ℝ) < (P.v₀ : ℝ) * ((Nat.ceil ((P.κ₀ : ℝ) * wR i) + 1 : ℕ) : ℝ) :=
    truncation_weight_lt_of_v0_kappa0 P.hv₀_pos P.hv₀_κ₀ wR hwR_pos
      (fun i => Nat.ceil ((P.κ₀ : ℝ) * wR i)) (fun _ => rfl)
  have hq_pos : ∀ i : Fin P.m, 0 < q i := fun i => lt_of_lt_of_le (by norm_num) (hq2 i)
  have hw1_thresh : (P.C_w : ℝ) *
      Real.log (4 * max 1 (pkg.c_τ * Real.exp ν * (P.K : ℝ) ^ ((e : ℝ) / 2) + 2)) <
        (w ⟨0, P.hm_pos⟩ : ℝ) := by
    have hsep0 := hw_sep ⟨0, P.hm_pos⟩
    unfold oracleThresholds at hsep0
    have h1 : ((Nat.ceil ((P.C_w : ℝ) *
        Real.log (4 * max 1 (pkg.c_τ * Real.exp ν * (P.K : ℝ) ^ ((e : ℝ) / 2) + 2))) + 1 : ℕ) : ℝ) <
        (w ⟨0, P.hm_pos⟩ : ℝ) := by exact_mod_cast hsep0
    have h2 : (P.C_w : ℝ) *
        Real.log (4 * max 1 (pkg.c_τ * Real.exp ν * (P.K : ℝ) ^ ((e : ℝ) / 2) + 2)) ≤
        (Nat.ceil ((P.C_w : ℝ) *
          Real.log (4 * max 1 (pkg.c_τ * Real.exp ν * (P.K : ℝ) ^ ((e : ℝ) / 2) + 2))) : ℝ) :=
      Nat.le_ceil _
    push_cast at h1
    linarith
  have hcond4 := concrete_cond4_analytic hg₂ hg₃ pkg.hC_0 pkg.hC_Φ pkg.hc_Φ pkg.hC_Θ pkg.hc_Θ pkg.hc_τ
    (oracleCε_ge_one pkg) (fun _ => rfl) (step3_oracle_slack he pkg) hν P hρ₀_tau
    p q hq2 happrox w rfl hw_min hw_mono hw1_thresh hε hH_ge1 hH_pref
    grid.lam grid.X grid.Y grid.Z grid.z_Q
    grid.hz_eq grid.hlam_norm grid.hz_not grid.hz_norm grid.hYZ grid.hX_eq grid.hY_eq
  refine ⟨H, hH_ge,
    ConcreteSectionSpace P.m d_H wR hwR_pos H, inferInstance, inferInstance,
    ConcreteBasisIdx P.m d_H wR hwR_pos H, concreteBasis,
    d_H, basisA0, basisB, basisA,
    grid.X, grid.Y, grid.Z, grid.z_Q,
    concreteEvFormal (d_H := d_H) wR hwR_pos H A B grid.lam grid.X grid.Y grid.Z p q _,
    hcond1.1, hcond1.2.1, hcond1.2.2.1, hcond1.2.2.2.1, hcond1.2.2.2.2.1, hcond1.2.2.2.2.2,
    hsurj,
    fun l j c => concrete_cond3_integrality hamb P.hv₀_pos P.hθ0 (by linarith : 0 ≤ H) wR hwR_pos
      A B grid.lam grid.X grid.Y grid.Z grid.hYZ grid.hlam_O grid.hX_O grid.hY_O grid.hZ_O
      p q hq_pos (fun i => Nat.ceil ((P.κ₀ : ℝ) * wR i)) hN_trunc l j c,
    hcond4⟩

/-- **Main Bridge Theorem (`formalSurjectivityOracle_of_concrete_surjectivity`):**
Given `pkg : EllipticGridPackage A B L u e` (`e = 1` or `e = 2`, `pkg.x0 = 0`) and a concrete
surjectivity witness for `concreteEvFormal`, constructs
`MatrixDetBoundsAssembly.FormalSurjectivityOracle u e` with zero extra `hρ₀_tau`,
`SinglePlaceAmbient`, or `ConcreteGridAt` hypotheses. -/
noncomputable def formalSurjectivityOracle_of_concrete_surjectivity
    {A B : ℤ} {L : PeriodPair} {u : ℝ} {e : ℕ} (he : e = 1 ∨ e = 2)
    (hg₂ : L.g₂ = -4 * (A : ℂ)) (hg₃ : L.g₃ = -4 * (B : ℂ))
    (pkg : EllipticGridPackage A B L u e) (hx0 : pkg.x0 = 0)
    (hsurj_all : ∀ (ν : ℝ) (hν : (e : ℝ) + 1 < ν)
      (P : NonCircularParams e ν C_cheb_uncond (oracleCtot pkg) pkg.r_E' (oracleCε pkg) (oracleR2 pkg))
      (p : Fin P.m → ℤ) (q : Fin P.m → ℕ) (hq2 : ∀ i : Fin P.m, 2 ≤ q i),
      (∀ i : Fin P.m, |u - (p i : ℝ) / (q i : ℝ)| ≤ ((q i : ℝ)) ^ (-ν)) →
      let w : Fin P.m → ℕ := fun i => Nat.ceil (Real.log (q i : ℝ))
      P.W_min ≤ (w ⟨0, P.hm_pos⟩ : ℝ) →
      (∀ i j : Fin P.m, i ≤ j → w i ≤ w j) →
      (∀ i : Fin P.m,
        oracleThresholds pkg ν hν P i (fun j => w ⟨j.val, lt_trans j.isLt i.isLt⟩) < w i) →
      ∀ H_min : ℝ, ∃ H : ℝ, H_min ≤ H ∧
        let grid := concreteGridAt_of_pkg he pkg hx0 P
        let wR : Fin P.m → ℝ := fun i => (w i : ℝ)
        let hwR_pos : ∀ i : Fin P.m, 0 < wR i := wR_pos_of_hq2 hq2 rfl
        let v : Fin (P.m + 1) → ℝ := Fin.cons (P.v₀ : ℝ) (fun i => wR i / (P.θ : ℝ))
        let hv : ∀ j, 0 < v j := Fin.cases P.hv₀_pos (fun i => div_pos (hwR_pos i) P.hθ0)
        let I_V := weightedSimplex v hv H
        let idx := ivJetIdx (P.v₀ : ℝ) (P.θ : ℝ) wR I_V
        let d_H : ℕ := Nat.floor (H / (P.w₀ : ℝ))
        Function.Surjective (concreteEvFormal (d_H := d_H) wR hwR_pos H A B
          grid.lam grid.X grid.Y grid.Z p q idx)) :
    FormalSurjectivityOracle u e where
  A_curve := A
  B_curve := B
  L_per := L
  C_tot := oracleCtot pkg
  hC_tot := oracleCtot_pos pkg
  r_E' := pkg.r_E'
  hr_E' := pkg.hr_E'
  C_ε := oracleCε pkg
  hC_ε := fun k => lt_of_lt_of_le zero_lt_one (oracleCε_ge_one pkg k)
  R_2 := oracleR2 pkg
  hR_2 := oracleR2_ge_one pkg
  C_Φ_pt := oracleCΦpt pkg
  hC_Φ_pt := oracleCΦpt_pos pkg
  C_Θ := pkg.C_Θ
  hC_Θ := pkg.hC_Θ
  c_Θ := pkg.c_Θ
  hc_Θ := pkg.hc_Θ
  hΘ := pkg.htheta
  O_ring := pkgORing pkg
  hamb := pkgSinglePlaceAmbient he pkg
  thresholds := oracleThresholds pkg
  surjectivity_oracle := fun ν hν P p q hq2 happrox hw_min hw_mono hw_sep ε H₀ hε =>
    concrete_oracle_step_of_surjectivity he hg₂ hg₃ pkg hx0 hν P
      p q hq2 happrox hw_min hw_mono hw_sep ε H₀ hε
      (hsurj_all ν hν P p q hq2 happrox hw_min hw_mono hw_sep)

end PackagedBridge

end EllipticLog.ConcreteEvalAndRowExpansion
