import EllipticLog.PrimeCurveInequalityClosure
import EllipticLog.ConcreteCurveChain
import EllipticLog.ConcreteCurveNormalization
import EllipticLog.ConcreteCurveZeroPole
import EllipticLog.PeriodInterpolationBridge
import EllipticLog.WeightedBezout
import EllipticLog.EllipticInterpolation

/-!
# Concrete Local Curve Data, Multi-Branch Curve Inequality, and Unconditional Non-Torsion & Origin-Period Bounds

This module discharges the local curve-multiplicity, vanishing-order, coordinate-order, and
transverse-colength inequalities on ANY `Γ : ConcreteCurveModel A_c B_c P.m` for BOTH the
non-torsion and origin-period branches (strictly on top of Mathlib, ZERO `sorry`, ZERO `axiom`,
ZERO `native_decide`):

1. **Section 1 — Multi-Branch / Arbitrary-Place-Set Upgrade (`concrete_curve_zero_pole_ineq_finset`,
   `unconditional_concrete_curve_inequality_finset`):**
   Upgrades `ConcreteCurveChain.concrete_curve_zero_pole_ineq` and
   `ConcreteCurveChain.unconditional_concrete_curve_inequality` from `Q : Fin K → ProjPlace Γ`
   to ANY finite set of projective places `S : Finset (ProjPlace Γ)` (allowing `Γ` to miss some
   centres or have multiple branches over a centre), while `ev N` and `hvol` continue to use `K`.

2. **Section 2 — Affine Places Over Centres, `localGenOrd`, and Exact Local Multiplicity Bounds:**
   - Defines `IsAffinePlace Γ v`, `placePowerSeries Γ v hv : R_EA A_c B_c m →ₐ[ℂ] PowerSeries ℂ`,
     `placeResidue Γ v hv`, `LiesOverCentre Γ v P`, and the finite set `centresPlaceFinset Γ P_pts`.
   - Proves `exists_gen_notMem_curvePrime`, defines `localGenOrd M gens Γ v` and
     `localMult M gens Γ v := (localGenOrd M gens Γ v : ℝ) / R`, and proves unconditionally
     `localGenOrd_le_centre_coords`, `localGenOrd_le_R_mul_localMult`, and
     `vWeight_mul_localMult_le_orderTop`.

3. **Section 3 — Formal Power Series Evaluation at a Place & Frame-Derivative Weight Drop:**
   - Defines `evalMvPSAtPlace : MvPowerSeries (Fin (m + 1)) ℂ →+* PowerSeries ℂ` and proves
     `evalMvPSAtPlace_formalExpand_eq` and `zeroOrd_ge_of_formalExpand_mem_weightGeIdeal`.
   - Defines `formalPderiv`, proves `formalExpand_frameDPos`, `formalExpand_frameD0`, and
     `formalExpand_frameIter_mem_weightGeIdeal`, discharging `hvan_order` unconditionally
     (`concrete_hvan_order_unconditional`).

4. **Section 4 — Non-Torsion Local Curve Inequality (`concrete_nonTorsion_curve_ineq_unconditional`):**
   - Discharges `hcoord_order` unconditionally (`concrete_nonTorsion_hcoord_order_unconditional`)
     from distinctness of elliptic projections `((P_pts lam).x₀, (P_pts lam).y₀)`.
   - Combines `concrete_hvan_order_unconditional`, `concrete_nonTorsion_hcoord_order_unconditional`,
     `PrimeCurveInequalityClosure.prime_hpersist_bezout_of_colength_bounds`, and
     `unconditional_concrete_curve_inequality_finset` to prove
     `(1 + (nonCircularSigma P : ℝ)) * (∑ v ∈ centresPlaceFinset Γ P_pts, localMult M gens Γ v) ≤ curveWeightedDegree Γ (P.w₀ : ℝ) w`.

5. **Section 5 — Origin-Period Local Curve Inequality (`concrete_originPeriod_curve_ineq_unconditional`):**
   - Proves `concrete_originPeriod_vertical_fiber_ineq`, `concrete_originPeriod_periodLine_ineq`,
     `concrete_originPeriod_singleCentre_ineq`, and `concrete_originPeriod_curve_ineq_unconditional`
     via `PeriodInterpolationBridge.single_fiber_curve_bound_period` and `periodLine_curve_ineq`.
-/

noncomputable section

open scoped BigOperators Classical
open Polynomial
open EllipticLog
open EllipticLog.InvariantFrame
open EllipticLog.NormalBasis
open EllipticLog.WeightedBezout
open EllipticLog.EllipticCurveInequality
open EllipticLog.CurveInequalityCore
open EllipticLog.ProjectiveEmbedding
open EllipticLog.WeightedBlowupCore
open EllipticLog.CechSerre
open EllipticLog.RatliffRushAndBlowupIdeal
open EllipticLog.ConcreteCurveNormalization
open EllipticLog.ConcreteCurveZeroPole
open EllipticLog.ConcreteCurveChain
open EllipticLog.ConcreteBlowupAmpleness
open EllipticLog.ConcreteCurveBridge
open EllipticLog.PrimeCurveInequalityClosure
open EllipticLog.PeriodInterpolationBridge
open EllipticLog.EllipticInterpolation
open EllipticLog.Section567Pipeline
open EllipticLog.SimplexAsymptotics

namespace EllipticLog.ConcreteLocalCurveData

/-! ### Section 1: Multi-Branch / Arbitrary-Place-Set Upgrade -/

section FinsetCurveInequality

/-- **Arbitrary-Finset Concrete Zero–Pole Bound (`concrete_curve_zero_pole_ineq_finset`):**
For ANY finite set of projective places `S : Finset (ProjPlace Γ)` and any `f ∈ S_W(M_pole)`
with `0 ≤ M_pole` and `f ∉ Γ.p`, if `M_zero ≤ ∑ v ∈ S, zeroOrd Γ v (Γ.toFuncField f)` then
`M_zero ≤ M_pole * curveWeightedDegree Γ w₀ w`. -/
theorem concrete_curve_zero_pole_ineq_finset
    {A B : ℂ} {m : ℕ} (Γ : ConcreteCurveModel A B m)
    {w₀ M_pole M_zero : ℝ} (hw₀ : 0 < w₀) {w : Fin m → ℝ} (hw : ∀ i, 0 < w i)
    (hM_pole : 0 ≤ M_pole)
    (S : Finset (ProjPlace Γ))
    {f : EllipticAffineRing ℂ A B m}
    (hf_pol : InPolarSectionSpace w₀ w M_pole f)
    (hf_nz : f ∉ Γ.p)
    (hzero : M_zero ≤ ∑ v ∈ S, (zeroOrd Γ v (Γ.toFuncField f) : ℝ)) :
    M_zero ≤ M_pole * curveWeightedDegree Γ w₀ w := by
  let e : S ≃ Fin S.card := S.equivFin
  let Q : Fin S.card → ProjPlace Γ := fun i => (e.symm i).1
  have hQ : Function.Injective Q := fun i j hij => e.symm.injective (Subtype.ext hij)
  have hsum_eq : ∑ i : Fin S.card, (zeroOrd Γ (Q i) (Γ.toFuncField f) : ℝ) =
      ∑ v ∈ S, (zeroOrd Γ v (Γ.toFuncField f) : ℝ) := by
    rw [← Finset.sum_coe_sort S (fun v => (zeroOrd Γ v (Γ.toFuncField f) : ℝ))]
    exact Fintype.sum_equiv e.symm
      (fun i => (zeroOrd Γ (Q i) (Γ.toFuncField f) : ℝ))
      (fun v => (zeroOrd Γ v.1 (Γ.toFuncField f) : ℝ))
      (fun _ => rfl)
  exact concrete_curve_zero_pole_ineq Γ hw₀ hw hM_pole Q hQ hf_pol hf_nz (hsum_eq.symm ▸ hzero)

/-- Direct corollary: for any `S : Finset (ProjPlace Γ)` and `f ∈ S_W(M_pole)` with `f ∉ Γ.p`,
`∑ v ∈ S, (zeroOrd Γ v (Γ.toFuncField f) : ℝ) ≤ M_pole * curveWeightedDegree Γ w₀ w`. -/
theorem sum_zeroOrd_finset_le_mul_curveWeightedDegree
    {A B : ℂ} {m : ℕ} (Γ : ConcreteCurveModel A B m)
    {w₀ M_pole : ℝ} (hw₀ : 0 < w₀) {w : Fin m → ℝ} (hw : ∀ i, 0 < w i)
    (hM_pole : 0 ≤ M_pole)
    (S : Finset (ProjPlace Γ))
    {f : EllipticAffineRing ℂ A B m}
    (hf_pol : InPolarSectionSpace w₀ w M_pole f)
    (hf_nz : f ∉ Γ.p) :
    ∑ v ∈ S, (zeroOrd Γ v (Γ.toFuncField f) : ℝ) ≤ M_pole * curveWeightedDegree Γ w₀ w :=
  concrete_curve_zero_pole_ineq_finset Γ hw₀ hw hM_pole S hf_pol hf_nz le_rfl

/-- `Finset (ProjPlace Γ)` version of `prime_hvan_order_of_local_mult`. -/
theorem prime_hvan_order_of_local_mult_finset
    {A_c B_c : ℂ} {m K : ℕ} (Γ : ConcreteCurveModel A_c B_c m)
    {w₀ v₀ θ σ : ℝ} (hw₀ : 0 < w₀) (hv₀ : 0 < v₀) (hθ0 : 0 < θ)
    {w : Fin m → ℝ} (hw : ∀ i, 0 < w i)
    (S : Finset (ProjPlace Γ))
    (h_v : ProjPlace Γ → ℝ)
    (ev : ∀ N : ℝ, polarSectionSubmodule A_c B_c w₀ hw₀.le w N →ₗ[ℂ]
      (Fin K × {a // a ∈ strictWeightedSimplex (Fin.cons v₀ (fun i => w i / θ))
        (Fin.cases hv₀ (fun i => div_pos (hw i) hθ0)) ((1 + 3 * σ) * N)} → ℂ))
    (hlocal : ∀ (N : ℝ) (F_N : polarSectionSubmodule A_c B_c w₀ hw₀.le w N),
      ev N F_N = 0 →
      ∀ (γ : Fin (m + 1) → ℕ),
        jetCost (Fin.cons v₀ (fun i => w i / θ)) γ ≤
          (σ / (1 + (1 + σ) * (w₀ / v₀))) * N →
        frameIter γ F_N.1 ∉ Γ.p →
        ∀ v ∈ S,
          (1 + 3 * σ - σ / (1 + (1 + σ) * (w₀ / v₀))) * N * h_v v ≤
            (zeroOrd Γ v (Γ.toFuncField (frameIter γ F_N.1)) : ℝ)) :
    ∀ (N : ℝ) (F_N : polarSectionSubmodule A_c B_c w₀ hw₀.le w N),
      ev N F_N = 0 →
      ∀ (γ : Fin (m + 1) → ℕ),
        jetCost (Fin.cons v₀ (fun i => w i / θ)) γ ≤
          (σ / (1 + (1 + σ) * (w₀ / v₀))) * N →
        frameIter γ F_N.1 ∉ Γ.p →
        (1 + 3 * σ - σ / (1 + (1 + σ) * (w₀ / v₀))) * N * (∑ v ∈ S, h_v v) ≤
          ∑ v ∈ S, (zeroOrd Γ v (Γ.toFuncField (frameIter γ F_N.1)) : ℝ) := by
  intro N F_N hev γ hγ hnz
  rw [Finset.mul_sum]
  exact Finset.sum_le_sum fun v hv => hlocal N F_N hev γ hγ hnz v hv

/-- **Multi-Branch / Arbitrary-Place-Set Concrete Proposition 4.5
(`unconditional_concrete_curve_inequality_finset`):**
Upgrades `ConcreteCurveChain.unconditional_concrete_curve_inequality` from `Q : Fin K → ProjPlace Γ`
to ANY finite set of projective places `S : Finset (ProjPlace Γ)` (allowing `Γ` to miss some
centres or have multiple branches over a centre), while `ev N` and `hvol` still use `K`.
Also supplies `IsConstOnCurve Γ` to `hcoord_order` in Step 4. -/
theorem unconditional_concrete_curve_inequality_finset
    {A B : ℂ} {m K : ℕ} (hm : 1 ≤ m) (hK : 1 ≤ K)
    (Γ : ConcreteCurveModel A B m)
    {w₀ v₀ θ σ C_star H_sum : ℝ}
    (hw₀ : 0 < w₀) (hv₀ : 0 < v₀) (hθ0 : 0 < θ) (hθ1 : θ < 1) (hσ : 0 < σ)
    {w : Fin m → ℝ} (hw : ∀ i, 0 < w i)
    (hvol : (1 + 3 * σ) ^ (m + 1) * (K : ℝ) * (w₀ / v₀) * θ ^ m < 1)
    (hmargin : (1 + σ) * θ < 1)
    (hsep : SeparatedWeights (Fin.cons w₀ w) (Fin.cons v₀ (fun i => w i / θ)) C_star)
    (S : Finset (ProjPlace Γ))
    (ev : ∀ N : ℝ, polarSectionSubmodule A B w₀ hw₀.le w N →ₗ[ℂ]
      (Fin K × {a // a ∈ strictWeightedSimplex (Fin.cons v₀ (fun i => w i / θ))
        (Fin.cases hv₀ (fun i => div_pos (hw i) hθ0)) ((1 + 3 * σ) * N)} → ℂ))
    (hvan_order : ∀ (N : ℝ) (F_N : polarSectionSubmodule A B w₀ hw₀.le w N),
      ev N F_N = 0 →
      ∀ (γ : Fin (m + 1) → ℕ),
        jetCost (Fin.cons v₀ (fun i => w i / θ)) γ ≤
          (σ / (1 + (1 + σ) * (w₀ / v₀))) * N →
        frameIter γ F_N.1 ∉ Γ.p →
        (1 + 3 * σ - σ / (1 + (1 + σ) * (w₀ / v₀))) * N * H_sum ≤
          ∑ v ∈ S, (zeroOrd Γ v (Γ.toFuncField (frameIter γ F_N.1)) : ℝ))
    (hpersist_bezout : ∀ (N : ℝ) (F_N : polarSectionSubmodule A B w₀ hw₀.le w N),
      0 < N → F_N ≠ 0 →
      (∀ γ : Fin (m + 1) → ℕ,
        jetCost (Fin.cons v₀ (fun i => w i / θ)) γ ≤
          (σ / (1 + (1 + σ) * (w₀ / v₀))) * N →
        frameIter γ F_N.1 ∈ Γ.p) →
      ∀ (r : Fin (m + 2)) (Z : Ideal (EllipticAffineRing ℂ A B m)),
        Z ∈ (derivChain (Ideal.span {F_N.1}) r.val).minimalPrimes →
        Z ≤ Γ.p →
        derivStep (derivChain (Ideal.span {F_N.1}) r.val) ≤ Z →
        ∀ (n : ℕ) (g : Fin n → EllipticAffineRing ℂ A B m),
          Ideal.span (Set.range g) = Z →
          Submodule.span Γ.FuncField (Set.range (Γ.concreteJacobian g)) ≠ ⊥ ∧
          (∀ (k : ℕ) (M : Matrix (Fin k) (Fin (m + 1)) Γ.FuncField)
            (piv : Fin k → Fin (m + 1)),
            IsDescRREF M piv →
            Submodule.span Γ.FuncField (Set.range M) =
              Submodule.span Γ.FuncField (Set.range (Γ.concreteJacobian g)) →
            ∀ B_set : Finset (Fin (m + 1)), IsFrameNormalBasis M B_set →
              ∏ a ∈ Finset.univ.image piv, Fin.cons w₀ w a ≤
                C_star * ∏ b ∈ B_set, Fin.cons v₀ (fun i => w i / θ) b))
    (hcoord_order : 0 < H_sum → IsConstOnCurve Γ →
      ∀ (l : Fin m),
        (∀ c : ℂ, MvPolynomial.X l - MvPolynomial.C (WeierstrassCoordRing.ofBase A B c) ∉ Γ.p) →
        ∃ c : ℂ, (w l / θ) * H_sum ≤
          ∑ v ∈ S,
            (zeroOrd Γ v
              (Γ.toFuncField (MvPolynomial.X l - MvPolynomial.C (WeierstrassCoordRing.ofBase A B c))) : ℝ)) :
    (1 + σ) * H_sum ≤ curveWeightedDegree Γ w₀ w := by
  by_contra hlt
  push Not at hlt
  have hd_nn : 0 ≤ curveWeightedDegree Γ w₀ w := curveWeightedDegree_nonneg Γ hw₀
  have hH_pos : 0 < H_sum := by
    have h1σ : 0 < 1 + σ := by linarith
    nlinarith
  let vFull : Fin (m + 1) → ℝ := Fin.cons v₀ (fun i => w i / θ)
  have hvFull : ∀ a : Fin (m + 1), 0 < vFull a :=
    Fin.cases hv₀ (fun i => div_pos (hw i) hθ0)
  let τ : ℝ := σ / (1 + (1 + σ) * (w₀ / v₀))
  have hτ_pos : 0 < τ := by
    have : 0 < 1 + (1 + σ) * (w₀ / v₀) := by positivity
    exact div_pos hσ this
  let v_max : ℝ := Finset.univ.sup' Finset.univ_nonempty vFull
  obtain ⟨N₀, hN₀_pos, hstep1⟩ :=
    exists_nonzero_auxiliary_section A B hm hK hw₀ hv₀ hθ0 hθ1 hσ hw hvol
  let N : ℝ := max N₀ ((((m + 2 : ℕ) : ℝ) * v_max) / τ + 1)
  have hN_ge_N₀ : N₀ ≤ N := le_max_left _ _
  have hN_pos : 0 < N := lt_of_lt_of_le hN₀_pos hN_ge_N₀
  have hN_large : ((m + 2 : ℕ) : ℝ) * v_max ≤ τ * N := by
    have h1 : (((m + 2 : ℕ) : ℝ) * v_max) / τ ≤ N := by
      have := le_max_right N₀ ((((m + 2 : ℕ) : ℝ) * v_max) / τ + 1)
      linarith
    have := (div_le_iff₀ hτ_pos).mp h1
    linarith
  obtain ⟨_, hex⟩ := hstep1 N hN_ge_N₀
  obtain ⟨F_N, hF_ne, hF_ev⟩ := hex (ev N)
  -- Step 2: every derivative `D^γ F_N` with `jetCost vFull γ ≤ τ * N` lies in `Γ.p`.
  have hderiv_van : ∀ γ : Fin (m + 1) → ℕ,
      jetCost vFull γ ≤ τ * N → frameIter γ F_N.1 ∈ Γ.p := by
    intro γ hγ
    have hzp : ∀ M_pole M_zero : ℝ,
        InPolarSectionSpace w₀ w M_pole (frameIter γ F_N.1) →
        frameIter γ F_N.1 ∉ Γ.p →
        M_zero = (1 + 3 * σ - τ) * N * H_sum →
        M_zero ≤ M_pole * curveWeightedDegree Γ w₀ w := by
      intro M_pole M_zero hpol hnz hM0
      have hM_pole_nn : 0 ≤ M_pole := by
        have hnz0 : frameIter γ F_N.1 ≠ 0 := fun h0 => hnz (h0 ▸ Γ.p.zero_mem)
        obtain ⟨d, hd⟩ := MvPolynomial.support_nonempty.mpr hnz0
        have hcd := hpol d (MvPolynomial.mem_support_iff.mp hd)
        have h1 : 0 ≤ w₀ * (WeierstrassCoordRing.polarWeight ((frameIter γ F_N.1).coeff d) : ℝ) :=
          mul_nonneg hw₀.le (Nat.cast_nonneg _)
        have h2 : 0 ≤ ∑ i : Fin m, w i * (d i : ℝ) :=
          Finset.sum_nonneg fun i _ => mul_nonneg (hw i).le (Nat.cast_nonneg _)
        linarith
      exact concrete_curve_zero_pole_ineq_finset Γ hw₀ hw hM_pole_nn S hpol hnz
        (hM0 ▸ hvan_order N F_N hF_ev γ hγ hnz)
    exact (deriv_vanishes_on_curve hw₀ hσ hN_pos hH_pos hlt
      (fun i => (hw i).le) hv₀ (fun i => (div_pos (hw i) hθ0).le) F_N.2 γ hγ
      (fun f => f ∈ Γ.p) hzp).2.2
  have hvan_ord : ∀ γ : Fin (m + 1) → ℕ, (∑ a : Fin (m + 1), γ a) ≤ m + 2 → frameIter γ F_N.1 ∈ Γ.p := by
    intro γ hγ
    apply hderiv_van γ
    have hcost : jetCost vFull γ ≤ ((∑ a : Fin (m + 1), γ a : ℕ) : ℝ) * v_max := by
      unfold jetCost
      rw [Nat.cast_sum, Finset.sum_mul]
      refine Finset.sum_le_sum fun a _ => ?_
      have hla : vFull a ≤ v_max := Finset.le_sup' vFull (Finset.mem_univ a)
      have hga : (0 : ℝ) ≤ (γ a : ℝ) := Nat.cast_nonneg _
      nlinarith
    have hle : ((∑ a : Fin (m + 1), γ a : ℕ) : ℝ) * v_max ≤ ((m + 2 : ℕ) : ℝ) * v_max := by
      have hv_nn : 0 ≤ v_max := (hvFull 0).le.trans (Finset.le_sup' vFull (Finset.mem_univ 0))
      exact mul_le_mul_of_nonneg_right (by exact_mod_cast hγ) hv_nn
    exact hcost.trans (hle.trans hN_large)
  -- Step 3: concrete prime chain persistence + pigeonhole + conormal RREF dichotomy.
  obtain ⟨Z, hZ_min, hZ_mono, hZ_le, hZ_bounds, hZ_eq⟩ :=
    concrete_prime_chain_persistence Γ hw₀ F_N hF_ne hvan_ord
  let dimFn : (Ideal (EllipticAffineRing ℂ A B m))ᵒᵈ → ℕ :=
    fun J => if (OrderDual.ofDual J).height = ⊤ then 0 else (m + 1) - (OrderDual.ofDual J).height.toNat
  have hdim_mono : Monotone dimFn := by
    intro A₁ A₂ hle
    have hle' : OrderDual.ofDual A₂ ≤ OrderDual.ofDual A₁ := hle
    dsimp only [dimFn]
    by_cases htop : (OrderDual.ofDual A₁).height = ⊤
    · simp [htop]
    · have hmono_h : (OrderDual.ofDual A₂).height ≤ (OrderDual.ofDual A₁).height :=
        Ideal.height_mono hle'
      have htop2 : (OrderDual.ofDual A₂).height ≠ ⊤ := ne_top_of_le_ne_top htop hmono_h
      simp only [htop, htop2, ↓reduceIte]
      have hle_nat : (OrderDual.ofDual A₂).height.toNat ≤ (OrderDual.ofDual A₁).height.toNat := by
        have h1 : (((OrderDual.ofDual A₂).height.toNat : ℕ) : ℕ∞) ≤
            (((OrderDual.ofDual A₁).height.toNat : ℕ) : ℕ∞) := by
          rw [ENat.natCast_toNat htop2, ENat.natCast_toNat htop]
          exact hmono_h
        exact_mod_cast h1
      omega
  let Z_dual : Fin (m + 3) → (Ideal (EllipticAffineRing ℂ A B m))ᵒᵈ :=
    fun r => OrderDual.toDual (Z r)
  have hZ_desc : ∀ r : Fin (m + 2), Z_dual r.succ ≤ Z_dual r.castSucc := fun r => hZ_mono r
  have hZ_ne_top : ∀ r : Fin (m + 3), (Z r).height ≠ ⊤ := fun r => by
    have : (Z r).IsPrime := (hZ_min r).1.1
    exact ne_top_of_le_ne_top (ENat.natCast_ne_top m)
      ((Ideal.height_mono (hZ_le r)).trans (curvePrime_height_le Γ))
  have hZ_dim_eq : ∀ r : Fin (m + 3), dimFn (Z_dual r) = (m + 1) - (Z r).height.toNat := fun r => by
    change (if (Z r).height = ⊤ then 0 else (m + 1) - (Z r).height.toNat) = _
    simp [hZ_ne_top r]
  have hZ_dim_bounds : ∀ r : Fin (m + 3), 1 ≤ dimFn (Z_dual r) ∧ dimFn (Z_dual r) ≤ m := by
    intro r
    have hb := hZ_bounds r
    rw [hZ_dim_eq r]
    omega
  obtain ⟨r, hr_dim_eq⟩ := exists_persistent_dimension Z_dual dimFn hdim_mono hZ_desc hZ_dim_bounds
  have hr_height_eq : (Z r.castSucc).height.toNat = (Z r.succ).height.toNat := by
    have hb1 := hZ_bounds r.castSucc
    have hb2 := hZ_bounds r.succ
    rw [hZ_dim_eq r.castSucc, hZ_dim_eq r.succ] at hr_dim_eq
    omega
  obtain ⟨_, hstep_r, n, g, hg_span, hg_mem⟩ := hZ_eq r hr_height_eq
  obtain ⟨hW_ne, htrans⟩ := hpersist_bezout N F_N hN_pos hF_ne hderiv_van r (Z r.castSucc)
    (hZ_min r.castSucc) (hZ_le r.castSucc) hstep_r n g hg_span
  have hx_const : IsConstOnCurve Γ := by
    rcases Γ.concrete_conormal_separated_dichotomy hsep g hg_mem hW_ne htrans with hc | hexact
    · exact hc
    · by_contra hnonconst
      exact concrete_omegaE_unconditionally_not_exact Γ hnonconst hexact
  -- Step 4: concrete single-fiber bound via `concrete_curve_zero_pole_ineq_finset` + contradiction.
  have hzp_coord : ∀ l : Fin m,
      (∀ c : ℂ, MvPolynomial.X l - MvPolynomial.C (WeierstrassCoordRing.ofBase A B c) ∉ Γ.p) →
      (∀ c : ℂ, InPolarSectionSpace w₀ w (w l)
        (MvPolynomial.X l - MvPolynomial.C (WeierstrassCoordRing.ofBase A B c) :
          EllipticAffineRing ℂ A B m)) →
      (w l / θ) * H_sum ≤ w l * curveWeightedDegree Γ w₀ w := by
    intro l hnot hpol
    obtain ⟨c, hc⟩ := hcoord_order hH_pos hx_const l hnot
    exact concrete_curve_zero_pole_ineq_finset Γ hw₀ hw (hw l).le S (hpol c) (hnot c) hc
  obtain ⟨l, _, hl_bound⟩ := Γ.concrete_single_fiber_bound hw₀.le hw hx_const hzp_coord
  have hgt : (1 + σ) * H_sum < curveWeightedDegree Γ w₀ w :=
    step4_single_fiber_contradiction (hw l) hθ0 hmargin hH_pos hl_bound
  linarith

end FinsetCurveInequality

/-! ### Section 2: Affine Places Over Centres, `localGenOrd`, and Exact Local Multiplicity Bounds -/

section AffinePlacesAndLocalGenOrd

variable {A_c B_c : ℂ} {m M_gen : ℕ}

/-- A projective place `v : ProjPlace Γ` is an **affine place** if `xCoord` and all `XCoord i`
have no pole at `v`. -/
def IsAffinePlace (Γ : ConcreteCurveModel A_c B_c m) (v : ProjPlace Γ) : Prop :=
  poleOrd Γ v Γ.xCoord = 0 ∧ ∀ i : Fin m, poleOrd Γ v (Γ.XCoord i) = 0

/-- Helper: `poleOrd Γ v f = 0 ↔ 0 ≤ (projEmbed Γ v f).orderTop`. -/
lemma poleOrd_eq_zero_iff_orderTop_nonneg (Γ : ConcreteCurveModel A_c B_c m)
    (v : ProjPlace Γ) (f : Γ.FuncField) :
    poleOrd Γ v f = 0 ↔ (0 : WithTop ℤ) ≤ (projEmbed Γ v f).orderTop := by
  constructor
  · intro h0
    have hneg := neg_poleOrd_le_orderTop Γ v f
    rw [h0] at hneg
    simpa using hneg
  · exact poleOrd_eq_zero_of_orderTop_nonneg Γ v

/-- At an affine place `v`, EVERY element `r ∈ R_EA A_c B_c m` has `orderTop ≥ 0`. -/
lemma isAffinePlace_orderTop_nonneg (Γ : ConcreteCurveModel A_c B_c m)
    {v : ProjPlace Γ} (hv : IsAffinePlace Γ v) (r : R_EA A_c B_c m) :
    (0 : WithTop ℤ) ≤ (projEmbed Γ v (Γ.toFuncField r)).orderTop := by
  have hX_nn : ∀ i : Fin m, (0 : WithTop ℤ) ≤ (projEmbed Γ v (Γ.XCoord i)).orderTop := fun i =>
    (poleOrd_eq_zero_iff_orderTop_nonneg Γ v (Γ.XCoord i)).mp (hv.2 i)
  have hu_nn : ∀ u : WeierstrassCoordRing ℂ A_c B_c,
      (0 : WithTop ℤ) ≤ (projEmbed Γ v (Γ.weierstrassToFuncField u)).orderTop := by
    intro u
    rw [← poleOrd_eq_zero_iff_orderTop_nonneg]
    have hle := poleOrd_weierstrassToFuncField_le Γ v u
    rw [hv.1] at hle
    simp only [Nat.cast_zero, zero_div, mul_zero] at hle
    have h0 : (poleOrd Γ v (Γ.weierstrassToFuncField u) : ℝ) = 0 :=
      le_antisymm hle (Nat.cast_nonneg _)
    exact_mod_cast h0
  induction r using MvPolynomial.induction_on with
  | C u =>
    rw [Γ.toFuncField_C]
    exact hu_nn u
  | add p q hp hq =>
    rw [map_add, map_add]
    exact le_trans (le_min hp hq) HahnSeries.min_orderTop_le_orderTop_add
  | mul_X p i hp =>
    rw [map_mul, map_mul, SmoothCurveModel.orderTop_mul_eq]
    have hXi : (0 : WithTop ℤ) ≤ (projEmbed Γ v (Γ.toFuncField (MvPolynomial.X i))).orderTop := hX_nn i
    simpa using add_le_add hp hXi

/-- Truncation of a Laurent series with `orderTop ≥ 0` to `PowerSeries ℂ`. -/
private def laurentToPowerSeries (s : LaurentSeries ℂ) : PowerSeries ℂ :=
  PowerSeries.mk fun n : ℕ => s.coeff (n : ℤ)

private lemma ofPowerSeries_laurentToPowerSeries {s : LaurentSeries ℂ}
    (hs : (0 : WithTop ℤ) ≤ s.orderTop) :
    HahnSeries.ofPowerSeries ℤ ℂ (laurentToPowerSeries s) = s := by
  ext n
  cases n with
  | ofNat k =>
    change ((laurentToPowerSeries s : PowerSeries ℂ) : LaurentSeries ℂ).coeff (k : ℤ) = s.coeff (k : ℤ)
    rw [LaurentSeries.coeff_coe_powerSeries]
    simp [laurentToPowerSeries]
  | negSucc k =>
    have hlt : (Int.negSucc k : WithTop ℤ) < s.orderTop :=
      lt_of_lt_of_le (WithTop.coe_lt_coe.mpr (Int.negSucc_lt_zero k)) hs
    have hs0 : s.coeff (Int.negSucc k) = 0 := HahnSeries.coeff_eq_zero_of_lt_orderTop hlt
    rw [hs0]
    change ((laurentToPowerSeries s : PowerSeries ℂ) : LaurentSeries ℂ).coeff (Int.negSucc k) = 0
    simp [PowerSeries.coeff_coe]

/-- Power-series expansion `R_EA A_c B_c m →ₐ[ℂ] PowerSeries ℂ` at an affine place `v`. -/
def placePowerSeries (Γ : ConcreteCurveModel A_c B_c m)
    (v : ProjPlace Γ) (hv : IsAffinePlace Γ v) :
    R_EA A_c B_c m →ₐ[ℂ] PowerSeries ℂ where
  toFun r := laurentToPowerSeries (projEmbed Γ v (Γ.toFuncField r))
  map_one' := by
    apply HahnSeries.ofPowerSeries_injective (Γ := ℤ) (R := ℂ)
    rw [ofPowerSeries_laurentToPowerSeries (isAffinePlace_orderTop_nonneg Γ hv 1), map_one, map_one, map_one]
  map_mul' a b := by
    apply HahnSeries.ofPowerSeries_injective (Γ := ℤ) (R := ℂ)
    rw [ofPowerSeries_laurentToPowerSeries (isAffinePlace_orderTop_nonneg Γ hv (a * b)),
      map_mul (HahnSeries.ofPowerSeries ℤ ℂ),
      ofPowerSeries_laurentToPowerSeries (isAffinePlace_orderTop_nonneg Γ hv a),
      ofPowerSeries_laurentToPowerSeries (isAffinePlace_orderTop_nonneg Γ hv b),
      map_mul, map_mul]
  map_zero' := by
    apply HahnSeries.ofPowerSeries_injective (Γ := ℤ) (R := ℂ)
    rw [ofPowerSeries_laurentToPowerSeries (isAffinePlace_orderTop_nonneg Γ hv 0), map_zero, map_zero, map_zero]
  map_add' a b := by
    apply HahnSeries.ofPowerSeries_injective (Γ := ℤ) (R := ℂ)
    rw [ofPowerSeries_laurentToPowerSeries (isAffinePlace_orderTop_nonneg Γ hv (a + b)),
      map_add (HahnSeries.ofPowerSeries ℤ ℂ),
      ofPowerSeries_laurentToPowerSeries (isAffinePlace_orderTop_nonneg Γ hv a),
      ofPowerSeries_laurentToPowerSeries (isAffinePlace_orderTop_nonneg Γ hv b),
      map_add, map_add]
  commutes' c := by
    apply HahnSeries.ofPowerSeries_injective (Γ := ℤ) (R := ℂ)
    rw [ofPowerSeries_laurentToPowerSeries (isAffinePlace_orderTop_nonneg Γ hv (algebraMap ℂ _ c)),
      AlgHom.commutes, AlgHom.commutes]
    change HahnSeries.ofPowerSeries ℤ ℂ (PowerSeries.C c) = algebraMap ℂ (LaurentSeries ℂ) c
    rfl

lemma ofPowerSeries_placePowerSeries (Γ : ConcreteCurveModel A_c B_c m)
    (v : ProjPlace Γ) (hv : IsAffinePlace Γ v) (r : R_EA A_c B_c m) :
    HahnSeries.ofPowerSeries ℤ ℂ (placePowerSeries Γ v hv r) = projEmbed Γ v (Γ.toFuncField r) :=
  ofPowerSeries_laurentToPowerSeries (isAffinePlace_orderTop_nonneg Γ hv r)

lemma coeff_placePowerSeries (Γ : ConcreteCurveModel A_c B_c m)
    (v : ProjPlace Γ) (hv : IsAffinePlace Γ v) (r : R_EA A_c B_c m) (n : ℕ) :
    PowerSeries.coeff n (placePowerSeries Γ v hv r) =
      (projEmbed Γ v (Γ.toFuncField r)).coeff (n : ℤ) := by
  simp [placePowerSeries, laurentToPowerSeries]

/-- Complex residue homomorphism `R_EA A_c B_c m →ₐ[ℂ] ℂ` at an affine place `v`. -/
def placeResidue (Γ : ConcreteCurveModel A_c B_c m)
    (v : ProjPlace Γ) (hv : IsAffinePlace Γ v) :
    R_EA A_c B_c m →ₐ[ℂ] ℂ where
  toRingHom := (PowerSeries.constantCoeff (R := ℂ)).comp (placePowerSeries Γ v hv).toRingHom
  commutes' c := by
    change PowerSeries.constantCoeff (placePowerSeries Γ v hv (algebraMap ℂ _ c)) = c
    rw [(placePowerSeries Γ v hv).commutes]
    simp

lemma placeResidue_apply (Γ : ConcreteCurveModel A_c B_c m)
    (v : ProjPlace Γ) (hv : IsAffinePlace Γ v) (r : R_EA A_c B_c m) :
    placeResidue Γ v hv r = PowerSeries.constantCoeff (placePowerSeries Γ v hv r) := rfl

/-- A place `v : ProjPlace Γ` **lies over an affine centre `P`** if `v` is an affine place and
its residue map sends `(x, y, X_i)` to `(P.x₀, P.y₀, P.c i)`. -/
def LiesOverCentre (Γ : ConcreteCurveModel A_c B_c m) (v : ProjPlace Γ)
    (P : AffinePoint ℂ A_c B_c m) : Prop :=
  ∃ hv : IsAffinePlace Γ v,
    placeResidue Γ v hv (MvPolynomial.C (WeierstrassCoordRing.xGen A_c B_c)) = P.x₀ ∧
    placeResidue Γ v hv (MvPolynomial.C (WeierstrassCoordRing.yGen A_c B_c)) = P.y₀ ∧
    ∀ i : Fin m, placeResidue Γ v hv (MvPolynomial.X i) = P.c i

/-- At a place `v` lying over `P`, `placeResidue Γ v hv r = evalPoint P r` for ALL `r : R_EA`. -/
lemma placeResidue_eq_evalPoint (Γ : ConcreteCurveModel A_c B_c m)
    {v : ProjPlace Γ} {P : AffinePoint ℂ A_c B_c m}
    (hv : IsAffinePlace Γ v)
    (hx : placeResidue Γ v hv (MvPolynomial.C (WeierstrassCoordRing.xGen A_c B_c)) = P.x₀)
    (hy : placeResidue Γ v hv (MvPolynomial.C (WeierstrassCoordRing.yGen A_c B_c)) = P.y₀)
    (hX : ∀ i : Fin m, placeResidue Γ v hv (MvPolynomial.X i) = P.c i)
    (r : R_EA A_c B_c m) :
    placeResidue Γ v hv r = evalPoint P r := by
  have hW : ∀ u : WeierstrassCoordRing ℂ A_c B_c,
      placeResidue Γ v hv (MvPolynomial.C u) = evalPoint P (MvPolynomial.C u) := by
    intro u
    have hpoly : ∀ q : Polynomial ℂ,
        placeResidue Γ v hv (MvPolynomial.C (⟨q, 0⟩ : WeierstrassCoordRing ℂ A_c B_c)) =
          q.eval P.x₀ := by
      intro q
      induction q using Polynomial.induction_on' with
      | add p₁ p₂ h1 h2 =>
        have hadd : (⟨p₁ + p₂, 0⟩ : WeierstrassCoordRing ℂ A_c B_c) = ⟨p₁, 0⟩ + ⟨p₂, 0⟩ := by
          apply WeierstrassCoordRing.ext <;> simp
        rw [hadd, map_add, map_add, h1, h2, Polynomial.eval_add]
      | monomial n a =>
        have hpow : ∀ k : ℕ, (WeierstrassCoordRing.xGen A_c B_c : WeierstrassCoordRing ℂ A_c B_c) ^ k =
            ⟨Polynomial.X ^ k, 0⟩ := by
          intro k; induction k with
          | zero => apply WeierstrassCoordRing.ext <;> simp
          | succ k ih => rw [pow_succ, ih]; apply WeierstrassCoordRing.ext <;> simp [WeierstrassCoordRing.xGen, pow_succ]
        have hmon : (⟨Polynomial.monomial n a, 0⟩ : WeierstrassCoordRing ℂ A_c B_c) =
            WeierstrassCoordRing.ofBase A_c B_c a * (WeierstrassCoordRing.xGen A_c B_c) ^ n := by
          rw [hpow n]
          apply WeierstrassCoordRing.ext
          · change Polynomial.monomial n a = Polynomial.C a * Polynomial.X ^ n + _
            simp [Polynomial.C_mul_X_pow_eq_monomial]
          · change (0 : Polynomial ℂ) = Polynomial.C a * 0 + 0 * Polynomial.X ^ n; simp
        rw [hmon, map_mul, map_pow, map_mul, map_pow, hx]
        have hC : placeResidue Γ v hv (MvPolynomial.C (WeierstrassCoordRing.ofBase A_c B_c a)) = a := by
          change placeResidue Γ v hv (algebraMap ℂ (R_EA A_c B_c m) a) = a
          exact (placeResidue Γ v hv).commutes a
        rw [hC, Polynomial.eval_monomial]
    have hu : u = ⟨u.p, 0⟩ + ⟨u.q, 0⟩ * WeierstrassCoordRing.yGen A_c B_c := by
      apply WeierstrassCoordRing.ext <;> simp [WeierstrassCoordRing.yGen]
    rw [hu, map_add, map_mul, map_add, map_mul, hpoly u.p, hpoly u.q, hy]
    simp [evalPoint, evalWeierstrass, WeierstrassCoordRing.yGen]
  induction r using MvPolynomial.induction_on with
  | C u => exact hW u
  | add p q hp hq => rw [map_add, map_add, hp, hq]
  | mul_X p i hp => rw [map_mul, map_mul, hp, hX i, evalPoint_X]

/-- For an injective family of centres `P_pts`, each place `v` lies over at most one centre. -/
lemma liesOverCentre_unique {Λ : Type*} {P_pts : Λ → AffinePoint ℂ A_c B_c m}
    (hP_inj : Function.Injective P_pts)
    (Γ : ConcreteCurveModel A_c B_c m) {v : ProjPlace Γ} {lam₁ lam₂ : Λ}
    (h1 : LiesOverCentre Γ v (P_pts lam₁)) (h2 : LiesOverCentre Γ v (P_pts lam₂)) :
    lam₁ = lam₂ := by
  rcases h1 with ⟨hv, hx1, hy1, hX1⟩
  rcases h2 with ⟨_, hx2, hy2, hX2⟩
  apply hP_inj
  ext
  · exact hx1.symm.trans hx2
  · exact hy1.symm.trans hy2
  · rename_i i; exact (hX1 i).symm.trans (hX2 i)

/-- At an affine place `v`, `placeResidue Γ v hv r = 0` iff `(1 : WithTop ℤ) ≤ orderTop`. -/
lemma placeResidue_eq_zero_iff_one_le_orderTop (Γ : ConcreteCurveModel A_c B_c m)
    (v : ProjPlace Γ) (hv : IsAffinePlace Γ v) (r : R_EA A_c B_c m) :
    placeResidue Γ v hv r = 0 ↔ (1 : WithTop ℤ) ≤ (projEmbed Γ v (Γ.toFuncField r)).orderTop := by
  have hnn := isAffinePlace_orderTop_nonneg Γ hv r
  have hc0 : PowerSeries.coeff 0 (placePowerSeries Γ v hv r) =
      (projEmbed Γ v (Γ.toFuncField r)).coeff 0 := by
    simpa using coeff_placePowerSeries Γ v hv r 0
  have hres : placeResidue Γ v hv r = (projEmbed Γ v (Γ.toFuncField r)).coeff 0 := by
    rw [placeResidue_apply, ← PowerSeries.coeff_zero_eq_constantCoeff]
    exact hc0
  rw [hres, HahnSeries.le_orderTop_iff_forall]
  constructor
  · intro h0 n hn
    have hlt : n < 1 := WithTop.coe_lt_coe.mp hn
    rcases lt_or_eq_of_le (show n ≤ 0 by omega) with hneg | rfl
    · exact HahnSeries.coeff_eq_zero_of_lt_orderTop (lt_of_lt_of_le (WithTop.coe_lt_coe.mpr hneg) hnn)
    · exact h0
  · intro hall
    exact hall 0 (WithTop.coe_lt_coe.mpr (by omega))

/-- On ANY `Γ : ConcreteCurveModel A_c B_c m`, either `xCoord` is nonconstant on `Γ` or some
`XCoord l` is nonconstant on `Γ`. -/
lemma exists_coord_nonconst_on_curve (Γ : ConcreteCurveModel A_c B_c m) :
    (∀ c : ℂ, Γ.xCoord ≠ algebraMap ℂ Γ.FuncField c) ∨
    (∃ l : Fin m, ∀ c : ℂ, MvPolynomial.X l - MvPolynomial.C (WeierstrassCoordRing.ofBase A_c B_c c) ∉ Γ.p) := by
  by_cases hx : IsConstOnCurve Γ
  · right
    obtain ⟨l, hl_trans, _⟩ := Γ.concrete_single_fiber_bound (w₀ := 1) (w := fun _ => 1)
      (θ := 1) (H_sum := 0) (d_W := 0) zero_le_one (fun _ => zero_lt_one) hx
      (fun _ _ _ => by simp)
    have hl := (transcendental_iff_not_const_complex (Γ.XCoord l)).mp hl_trans
    refine ⟨l, fun c hmem => ?_⟩
    apply hl c
    have h0 : Γ.toFuncField (MvPolynomial.X l - MvPolynomial.C (WeierstrassCoordRing.ofBase A_c B_c c)) = 0 := by
      change algebraMap Γ.CoordRing Γ.FuncField (Ideal.Quotient.mk Γ.p _) = 0
      rw [Ideal.Quotient.eq_zero_iff_mem.mpr hmem, map_zero]
    rw [map_sub] at h0
    have hC : Γ.toFuncField (MvPolynomial.C (WeierstrassCoordRing.ofBase A_c B_c c)) =
        algebraMap ℂ Γ.FuncField c := Γ.toFuncField.commutes c
    rw [hC] at h0
    exact sub_eq_zero.mp h0
  · left
    intro c hc
    exact hx ⟨c, hc⟩

/-- The set of places `v : ProjPlace Γ` lying over any given affine centre `P` is finite. -/
lemma liesOverCentre_finite (Γ : ConcreteCurveModel A_c B_c m) (P : AffinePoint ℂ A_c B_c m) :
    {v : ProjPlace Γ | LiesOverCentre Γ v P}.Finite := by
  rcases exists_coord_nonconst_on_curve Γ with hx_nc | ⟨l, hl_nc⟩
  · have hne : Γ.toFuncField (xShift P) ≠ 0 := by
      intro h0
      apply hx_nc P.x₀
      have hC : Γ.toFuncField (MvPolynomial.C (WeierstrassCoordRing.ofBase A_c B_c P.x₀)) =
          algebraMap ℂ Γ.FuncField P.x₀ := Γ.toFuncField.commutes P.x₀
      have hx : Γ.toFuncField (MvPolynomial.C (WeierstrassCoordRing.xGen A_c B_c)) = Γ.xCoord := rfl
      have hxs : xShift P = MvPolynomial.C (WeierstrassCoordRing.xGen A_c B_c) -
          MvPolynomial.C (WeierstrassCoordRing.ofBase A_c B_c P.x₀) := by
        simp [xShift, map_sub]
      rw [hxs, map_sub, hx, hC] at h0
      exact sub_eq_zero.mp h0
    refine (projPlace_sum_order_eq_zero Γ hne).1.subset fun v hv => ?_
    rcases hv with ⟨haff, hx, hy, hX⟩
    have hres0 : placeResidue Γ v haff (xShift P) = 0 := by
      rw [placeResidue_eq_evalPoint Γ haff hx hy hX, evalPoint_xShift]
    have h1 := (placeResidue_eq_zero_iff_one_le_orderTop Γ v haff (xShift P)).mp hres0
    rw [projEmbed_orderTop_eq_placeOrder Γ v hne] at h1
    have h1' : (1 : ℤ) ≤ placeOrder Γ v (Γ.toFuncField (xShift P)) := WithTop.coe_le_coe.mp h1
    rw [Function.mem_support]; omega
  · have hne : Γ.toFuncField (MvPolynomial.X l - MvPolynomial.C (WeierstrassCoordRing.ofBase A_c B_c (P.c l))) ≠ 0 := by
      intro h0
      apply hl_nc (P.c l)
      have hmk : Ideal.Quotient.mk Γ.p (MvPolynomial.X l - MvPolynomial.C (WeierstrassCoordRing.ofBase A_c B_c (P.c l))) = 0 :=
        IsFractionRing.injective Γ.CoordRing Γ.FuncField (by
          change algebraMap Γ.CoordRing Γ.FuncField (Ideal.Quotient.mk Γ.p _) = algebraMap Γ.CoordRing Γ.FuncField 0
          rw [map_zero]; exact h0)
      exact Ideal.Quotient.eq_zero_iff_mem.mp hmk
    refine (projPlace_sum_order_eq_zero Γ hne).1.subset fun v hv => ?_
    rcases hv with ⟨haff, hx, hy, hX⟩
    have hres0 : placeResidue Γ v haff
        (MvPolynomial.X l - MvPolynomial.C (WeierstrassCoordRing.ofBase A_c B_c (P.c l))) = 0 := by
      rw [placeResidue_eq_evalPoint Γ haff hx hy hX, map_sub, evalPoint_X, evalPoint_C_ofBase, sub_self]
    have h1 := (placeResidue_eq_zero_iff_one_le_orderTop Γ v haff _).mp hres0
    rw [projEmbed_orderTop_eq_placeOrder Γ v hne] at h1
    have h1' : (1 : ℤ) ≤ placeOrder Γ v
        (Γ.toFuncField (MvPolynomial.X l - MvPolynomial.C (WeierstrassCoordRing.ofBase A_c B_c (P.c l)))) :=
      WithTop.coe_le_coe.mp h1
    rw [Function.mem_support]; omega

/-- The finite set of all projective places `v : ProjPlace Γ` lying over at least one centre
`P_pts lam` (`lam : Λ`). -/
def centresPlaceFinset {Λ : Type*} [Fintype Λ]
    (Γ : ConcreteCurveModel A_c B_c m) (P_pts : Λ → AffinePoint ℂ A_c B_c m) :
    Finset (ProjPlace Γ) :=
  (Set.finite_iUnion fun lam : Λ => liesOverCentre_finite Γ (P_pts lam)).toFinset

lemma mem_centresPlaceFinset {Λ : Type*} [Fintype Λ]
    (Γ : ConcreteCurveModel A_c B_c m) (P_pts : Λ → AffinePoint ℂ A_c B_c m)
    (v : ProjPlace Γ) :
    v ∈ centresPlaceFinset Γ P_pts ↔ ∃ lam : Λ, LiesOverCentre Γ v (P_pts lam) := by
  simp [centresPlaceFinset]

/-! #### Homogenization Helper and `localGenOrd` Bounds -/

/-- Homogenization of `f : PolyRing ℂ N'` to degree `D` using `X 0`. -/
private def homogAtZero {N' : ℕ} (D : ℕ) (f : PolyRing ℂ N') : PolyRing ℂ N' :=
  ∑ d ∈ Finset.range (D + 1),
    MvPolynomial.X (0 : Fin (N' + 1)) ^ (D - d) * MvPolynomial.homogeneousComponent d f

private lemma homogAtZero_isHomogeneous {N' : ℕ} (D : ℕ) (f : PolyRing ℂ N') :
    (homogAtZero D f).IsHomogeneous D := by
  unfold homogAtZero
  apply MvPolynomial.IsHomogeneous.sum
  intro d hd
  have hd_le : d ≤ D := Nat.lt_succ_iff.mp (Finset.mem_range.mp hd)
  have h1 : (MvPolynomial.X (0 : Fin (N' + 1)) ^ (D - d) : PolyRing ℂ N').IsHomogeneous (D - d) := by
    simpa using (MvPolynomial.isHomogeneous_X ℂ (0 : Fin (N' + 1))).pow (D - d)
  simpa [Nat.sub_add_cancel hd_le] using h1.mul (MvPolynomial.homogeneousComponent_isHomogeneous d f)

private lemma phi_homogAtZero {w₀ : ℝ} {hw₀ : 0 < w₀} {w : Fin m → ℝ} {hw : ∀ i, 0 < w i}
    {R : ℝ} {hR : 0 < R}
    (M : ConcreteProjectiveModel A_c B_c m w₀ hw₀ w hw R hR)
    {D : ℕ} {f : PolyRing ℂ M.N} (hD : f.totalDegree ≤ D) :
    M.phi (homogAtZero D f) = M.phi f := by
  unfold homogAtZero
  rw [map_sum]
  have hterm : ∀ d ∈ Finset.range (D + 1),
      M.phi (MvPolynomial.X (0 : Fin (M.N + 1)) ^ (D - d) * MvPolynomial.homogeneousComponent d f) =
        M.phi (MvPolynomial.homogeneousComponent d f) := fun d _ => by
    rw [map_mul, map_pow, M.phi_X, M.basisSec_zero, one_pow, one_mul]
  rw [Finset.sum_congr rfl hterm, ← map_sum]
  congr 1
  have hsub : Finset.range (f.totalDegree + 1) ⊆ Finset.range (D + 1) :=
    Finset.range_mono (Nat.succ_le_succ hD)
  rw [← Finset.sum_subset hsub]
  · exact MvPolynomial.sum_homogeneousComponent f
  · intro d _ hd_not
    have hgt : f.totalDegree < d := by rw [Finset.mem_range] at hd_not; omega
    exact MvPolynomial.homogeneousComponent_eq_zero d f hgt

private lemma finset_prod_ideal_le {R ι : Type*} [CommRing R] (s : Finset ι)
    (J : ι → Ideal R) {i : ι} (hi : i ∈ s) :
    (∏ j ∈ s, J j) ≤ J i := by
  induction s using Finset.induction_on with
  | empty => exact absurd hi (Finset.notMem_empty _)
  | insert a s ha ih =>
    rw [Finset.prod_insert ha]
    rcases Finset.mem_insert.mp hi with rfl | his
    · exact Ideal.mul_le_left
    · exact Ideal.mul_le_right.trans (ih his)

/-- For any surjective `M.phi` and `gens` spanning `idealTrunc (concreteCentreIdeal ...) k₀_gen`,
at least one generator `gens j` satisfies `M.phi (gens j) ∉ Γ.p`. -/
theorem exists_gen_notMem_curvePrime
    {w₀ : ℝ} {hw₀ : 0 < w₀} {w : Fin m → ℝ} {hw : ∀ i, 0 < w i} {R : ℝ} {hR : 0 < R}
    (M : ConcreteProjectiveModel A_c B_c m w₀ hw₀ w hw R hR)
    (hphi : Function.Surjective M.phi)
    {Λ : Type*} [Fintype Λ] (P_pts : Λ → AffinePoint ℂ A_c B_c m)
    (d₀ : Λ → ℕ) (d_aff : Λ → Fin m → ℕ) (g_cent : Λ → Fin m → Polynomial ℂ)
    (hg_cent : ∀ lam i, (g_cent lam i).eval 0 = 0)
    {k₀_gen : ℕ}
    (gens : Fin (M_gen + 1) → PolyRing ℂ M.N)
    (hspan : Ideal.span (Set.range gens) =
      idealTrunc (concreteCentreIdeal M P_pts d₀ d_aff g_cent 1) k₀_gen)
    (Γ : ConcreteCurveModel A_c B_c m) :
    ∃ j : Fin (M_gen + 1), M.phi (gens j) ∉ Γ.p := by
  by_contra hall
  push Not at hall
  have hspan_le : ∀ F ∈ idealTrunc (concreteCentreIdeal M P_pts d₀ d_aff g_cent 1) k₀_gen,
      M.phi F ∈ Γ.p := by
    intro F hF
    rw [← hspan] at hF
    refine Submodule.span_induction ?_ ?_ ?_ ?_ hF
    · rintro _ ⟨j, rfl⟩; exact hall j
    · simp
    · intro a b _ _ ha hb; rw [map_add]; exact Γ.p.add_mem ha hb
    · intro c a _ ha; rw [smul_eq_mul, map_mul]; exact Γ.p.mul_mem_left _ ha
  have hprod_le : (∏ lam : Λ, centreWeightedIdeal (P_pts lam) (d₀ lam) (d_aff lam) (g_cent lam)) ≤ Γ.p := by
    intro r hr
    have hr_inf : r ∈ ⨅ lam : Λ, centreWeightedIdeal (P_pts lam) (d₀ lam) (d_aff lam) (g_cent lam) ^ 1 := by
      rw [Ideal.mem_iInf]
      intro lam
      rw [pow_one]
      exact finset_prod_ideal_le Finset.univ
        (fun t => centreWeightedIdeal (P_pts t) (d₀ t) (d_aff t) (g_cent t)) (Finset.mem_univ lam) hr
    obtain ⟨f, hf⟩ := hphi r
    let D : ℕ := max f.totalDegree k₀_gen
    let F : PolyRing ℂ M.N := homogAtZero D f
    have hF_hom : F.IsHomogeneous D := homogAtZero_isHomogeneous D f
    have hF_phi : M.phi F = r := by rw [phi_homogAtZero M (le_max_left _ _), hf]
    have hF_J1 : F ∈ concreteCentreIdeal M P_pts d₀ d_aff g_cent 1 := by
      rw [concreteCentreIdeal, mem_homogeneousPreimageIdeal_of_isHomogeneous M.phi _ hF_hom, hF_phi]
      exact hr_inf
    have hF_tr : F ∈ idealTrunc (concreteCentreIdeal M P_pts d₀ d_aff g_cent 1) k₀_gen := by
      refine ⟨hF_J1, fun d hd => ?_⟩
      rw [MvPolynomial.homogeneousComponent_of_mem hF_hom]
      have hne : d ≠ D := by have : k₀_gen ≤ D := le_max_right _ _; omega
      simp [hne]
    rw [← hF_phi]
    exact hspan_le F hF_tr
  have hex_lam : ∃ lam : Λ, centreWeightedIdeal (P_pts lam) (d₀ lam) (d_aff lam) (g_cent lam) ≤ Γ.p := by
    by_contra hnone
    push Not at hnone
    choose s hs_mem hs_not using fun lam : Λ => IsConcreteLE.not_le_iff_exists.mp (hnone lam)
    have hprod_in : (∏ lam : Λ, s lam) ∈ Γ.p :=
      hprod_le (Ideal.prod_mem_prod fun lam _ => hs_mem lam)
    obtain ⟨lam, _, hlam⟩ := Γ.hp_prime.prod_mem_iff.mp hprod_in
    exact hs_not lam hlam
  obtain ⟨lam, hlam_le⟩ := hex_lam
  have hmax_pow : maxIdeal (P_pts lam) ^ (2 * d₀ lam + (∑ i : Fin m, d_aff lam i) + 1) ≤ Γ.p :=
    (maxIdeal_pow_le_centreWeightedIdeal (P_pts lam) (d₀ lam) (d_aff lam) (g_cent lam) (hg_cent lam)).trans hlam_le
  have hmax_le : maxIdeal (P_pts lam) ≤ Γ.p := Γ.hp_prime.le_of_pow_le hmax_pow
  have hmax_max : (maxIdeal (P_pts lam)).IsMaximal := maxIdeal_isMaximal (P_pts lam)
  have heq : maxIdeal (P_pts lam) = Γ.p :=
    (hmax_max.eq_of_le Γ.hp_prime.ne_top hmax_le).symm ▸ rfl
  exact curvePrime_not_isMaximal Γ (heq ▸ hmax_max)

/-- Minimum vanishing order of the non-identically-vanishing blow-up generators `M.phi (gens j)`
at a place `v : ProjPlace Γ` (`0` if all generators vanish identically on `Γ`). -/
def localGenOrd {w₀ : ℝ} {hw₀ : 0 < w₀} {w : Fin m → ℝ} {hw : ∀ i, 0 < w i} {R : ℝ} {hR : 0 < R}
    (M : ConcreteProjectiveModel A_c B_c m w₀ hw₀ w hw R hR)
    (gens : Fin (M_gen + 1) → PolyRing ℂ M.N)
    (Γ : ConcreteCurveModel A_c B_c m) (v : ProjPlace Γ) : ℕ :=
  let active := Finset.univ.filter fun j : Fin (M_gen + 1) => M.phi (gens j) ∉ Γ.p
  if h : active.Nonempty then
    active.inf' h fun j => zeroOrd Γ v (Γ.toFuncField (M.phi (gens j)))
  else 0

/-- Local weighted multiplicity `h_v := (localGenOrd M gens Γ v : ℝ) / R` at a place `v`. -/
def localMult {w₀ : ℝ} {hw₀ : 0 < w₀} {w : Fin m → ℝ} {hw : ∀ i, 0 < w i} {R : ℝ} {hR : 0 < R}
    (M : ConcreteProjectiveModel A_c B_c m w₀ hw₀ w hw R hR)
    (gens : Fin (M_gen + 1) → PolyRing ℂ M.N)
    (Γ : ConcreteCurveModel A_c B_c m) (v : ProjPlace Γ) : ℝ :=
  (localGenOrd M gens Γ v : ℝ) / R

lemma localMult_nonneg {w₀ : ℝ} {hw₀ : 0 < w₀} {w : Fin m → ℝ} {hw : ∀ i, 0 < w i} {R : ℝ} {hR : 0 < R}
    (M : ConcreteProjectiveModel A_c B_c m w₀ hw₀ w hw R hR)
    (gens : Fin (M_gen + 1) → PolyRing ℂ M.N)
    (Γ : ConcreteCurveModel A_c B_c m) (v : ProjPlace Γ) :
    0 ≤ localMult M gens Γ v :=
  div_nonneg (Nat.cast_nonneg _) hR.le

/-- Exact identity `(localGenOrd M gens Γ v : ℝ) = R * localMult M gens Γ v` (hence `≤`). -/
lemma localGenOrd_eq_R_mul_localMult
    {w₀ : ℝ} {hw₀ : 0 < w₀} {w : Fin m → ℝ} {hw : ∀ i, 0 < w i} {R : ℝ} {hR : 0 < R}
    (M : ConcreteProjectiveModel A_c B_c m w₀ hw₀ w hw R hR)
    (gens : Fin (M_gen + 1) → PolyRing ℂ M.N)
    (Γ : ConcreteCurveModel A_c B_c m) (v : ProjPlace Γ) :
    (localGenOrd M gens Γ v : ℝ) = R * localMult M gens Γ v := by
  unfold localMult
  field_simp [hR.ne']

lemma localGenOrd_le_R_mul_localMult
    {w₀ : ℝ} {hw₀ : 0 < w₀} {w : Fin m → ℝ} {hw : ∀ i, 0 < w i} {R : ℝ} {hR : 0 < R}
    (M : ConcreteProjectiveModel A_c B_c m w₀ hw₀ w hw R hR)
    (gens : Fin (M_gen + 1) → PolyRing ℂ M.N)
    (Γ : ConcreteCurveModel A_c B_c m) (v : ProjPlace Γ) :
    (localGenOrd M gens Γ v : ℝ) ≤ R * localMult M gens Γ v :=
  le_of_eq (localGenOrd_eq_R_mul_localMult M gens Γ v)

/-- Helper: at an affine place `v`, `((localGenOrd M gens Γ v : ℤ) : WithTop ℤ) ≤ orderTop`
for EVERY `j : Fin (M_gen + 1)`. -/
lemma localGenOrd_le_orderTop_gen
    {w₀ : ℝ} {hw₀ : 0 < w₀} {w : Fin m → ℝ} {hw : ∀ i, 0 < w i} {R : ℝ} {hR : 0 < R}
    (M : ConcreteProjectiveModel A_c B_c m w₀ hw₀ w hw R hR)
    (gens : Fin (M_gen + 1) → PolyRing ℂ M.N)
    (Γ : ConcreteCurveModel A_c B_c m) {v : ProjPlace Γ} (hv : IsAffinePlace Γ v)
    (j : Fin (M_gen + 1)) :
    ((localGenOrd M gens Γ v : ℤ) : WithTop ℤ) ≤
      (projEmbed Γ v (Γ.toFuncField (M.phi (gens j)))).orderTop := by
  by_cases hj : M.phi (gens j) ∈ Γ.p
  · have h0 : Γ.toFuncField (M.phi (gens j)) = 0 := by
      change algebraMap Γ.CoordRing Γ.FuncField (Ideal.Quotient.mk Γ.p _) = 0
      rw [Ideal.Quotient.eq_zero_iff_mem.mpr hj, map_zero]
    rw [h0, map_zero, HahnSeries.orderTop_zero]
    exact le_top
  · have hne : Γ.toFuncField (M.phi (gens j)) ≠ 0 := by
      intro h0; apply hj
      have hmk : Ideal.Quotient.mk Γ.p (M.phi (gens j)) = 0 :=
        IsFractionRing.injective Γ.CoordRing Γ.FuncField (by
          change algebraMap Γ.CoordRing Γ.FuncField (Ideal.Quotient.mk Γ.p _) = algebraMap Γ.CoordRing Γ.FuncField 0
          rw [map_zero]; exact h0)
      exact Ideal.Quotient.eq_zero_iff_mem.mp hmk
    have hact_mem : j ∈ Finset.univ.filter (fun k : Fin (M_gen + 1) => M.phi (gens k) ∉ Γ.p) :=
      Finset.mem_filter.mpr ⟨Finset.mem_univ j, hj⟩
    have hact_ne : (Finset.univ.filter (fun k : Fin (M_gen + 1) => M.phi (gens k) ∉ Γ.p)).Nonempty :=
      ⟨j, hact_mem⟩
    have hle_nat : localGenOrd M gens Γ v ≤ zeroOrd Γ v (Γ.toFuncField (M.phi (gens j))) := by
      unfold localGenOrd
      simp only [hact_ne, ↓reduceDIte]
      exact Finset.inf'_le _ hact_mem
    have hnn := isAffinePlace_orderTop_nonneg Γ hv (M.phi (gens j))
    rw [projEmbed_orderTop_eq_placeOrder Γ v hne] at hnn ⊢
    have hord_nn : 0 ≤ placeOrder Γ v (Γ.toFuncField (M.phi (gens j))) := WithTop.coe_le_coe.mp hnn
    have hz_eq : (zeroOrd Γ v (Γ.toFuncField (M.phi (gens j))) : ℤ) =
        placeOrder Γ v (Γ.toFuncField (M.phi (gens j))) := Int.toNat_of_nonneg hord_nn
    rw [WithTop.coe_le_coe, ← hz_eq]
    exact_mod_cast hle_nat

/-- **Key Local Coordinate Multiplicity Bound (`localGenOrd_le_orderTop_of_mem_centreWeightedIdeal`):**
At ANY place `v` lying over `P_pts lam`, for EVERY `u ∈ centreWeightedIdeal (P_pts lam) (d₀ lam) (d_aff lam) (g_cent lam)`,
`((localGenOrd M gens Γ v : ℤ) : WithTop ℤ) ≤ (projEmbed Γ v (Γ.toFuncField u)).orderTop`. -/
theorem localGenOrd_le_orderTop_of_mem_centreWeightedIdeal
    {w₀ : ℝ} {hw₀ : 0 < w₀} {w : Fin m → ℝ} {hw : ∀ i, 0 < w i} {R : ℝ} {hR : 0 < R}
    (M : ConcreteProjectiveModel A_c B_c m w₀ hw₀ w hw R hR)
    (hphi : Function.Surjective M.phi)
    {Λ : Type*} [Fintype Λ] (P_pts : Λ → AffinePoint ℂ A_c B_c m)
    (hP_inj : Function.Injective P_pts)
    (d₀ : Λ → ℕ) (d_aff : Λ → Fin m → ℕ) (g_cent : Λ → Fin m → Polynomial ℂ)
    (hg_cent : ∀ lam i, (g_cent lam i).eval 0 = 0)
    {k₀_gen : ℕ}
    (gens : Fin (M_gen + 1) → PolyRing ℂ M.N)
    (hspan : Ideal.span (Set.range gens) =
      idealTrunc (concreteCentreIdeal M P_pts d₀ d_aff g_cent 1) k₀_gen)
    (Γ : ConcreteCurveModel A_c B_c m)
    {v : ProjPlace Γ} {lam : Λ} (hv_over : LiesOverCentre Γ v (P_pts lam))
    {u : R_EA A_c B_c m}
    (hu : u ∈ centreWeightedIdeal (P_pts lam) (d₀ lam) (d_aff lam) (g_cent lam)) :
    ((localGenOrd M gens Γ v : ℤ) : WithTop ℤ) ≤ (projEmbed Γ v (Γ.toFuncField u)).orderTop := by
  rcases hv_over with ⟨haff, hx, hy, hX⟩
  have hex_sep : ∀ lam' : Λ, lam' ≠ lam →
      ∃ s : R_EA A_c B_c m, s ∈ maxIdeal (P_pts lam') ∧ evalPoint (P_pts lam) s ≠ 0 := by
    intro lam' hne
    have hPne : P_pts lam' ≠ P_pts lam := fun h => hne (hP_inj h)
    by_contra hall
    push Not at hall
    apply hPne
    ext
    · have h1 := hall (xShift (P_pts lam')) (by rw [mem_maxIdeal_iff, evalPoint_xShift])
      simp only [xShift, map_sub, evalPoint_C, evalWeierstrass_xGen, evalWeierstrass_ofBase,
        sub_eq_zero] at h1
      exact h1.symm
    · have h1 := hall (yShift (P_pts lam')) (by rw [mem_maxIdeal_iff, evalPoint_yShift])
      simp only [yShift, map_sub, evalPoint_C, evalWeierstrass_yGen, evalWeierstrass_ofBase,
        sub_eq_zero] at h1
      exact h1.symm
    · rename_i i
      have h1 := hall (MvPolynomial.X i - MvPolynomial.C (WeierstrassCoordRing.ofBase A_c B_c ((P_pts lam').c i)))
        (by rw [mem_maxIdeal_iff, map_sub, evalPoint_X, evalPoint_C_ofBase, sub_self])
      simp only [map_sub, evalPoint_X, evalPoint_C_ofBase, sub_eq_zero] at h1
      exact h1.symm
  let sep : Λ → R_EA A_c B_c m := fun lam' =>
    if h : lam' ≠ lam then (hex_sep lam' h).choose else 1
  let D : Λ → ℕ := fun lam' => 2 * d₀ lam' + (∑ i : Fin m, d_aff lam' i) + 1
  let multFactor : R_EA A_c B_c m := ∏ lam' ∈ Finset.univ.erase lam, sep lam' ^ D lam'
  have hmult_res : evalPoint (P_pts lam) multFactor ≠ 0 := by
    dsimp only [multFactor]
    rw [map_prod, Finset.prod_ne_zero_iff]
    intro lam' hlam'
    have hne : lam' ≠ lam := Finset.ne_of_mem_erase hlam'
    rw [map_pow]
    exact pow_ne_zero _ (by dsimp only [sep]; rw [dite_eq_left hne]; exact (hex_sep lam' hne).choose_spec.2)
  have hu_prod_inf : u * multFactor ∈
      ⨅ lam' : Λ, centreWeightedIdeal (P_pts lam') (d₀ lam') (d_aff lam') (g_cent lam') ^ 1 := by
    rw [Ideal.mem_iInf]
    intro lam'
    rw [pow_one]
    by_cases hlam' : lam' = lam
    · subst hlam'; exact Ideal.mul_mem_right _ _ hu
    · have hmem_er : lam' ∈ Finset.univ.erase lam := Finset.mem_erase.mpr ⟨hlam', Finset.mem_univ lam'⟩
      have hsep_mem : sep lam' ∈ maxIdeal (P_pts lam') := by
        dsimp only [sep]; rw [dite_eq_left hlam']
        exact (hex_sep lam' hlam').choose_spec.1
      have hpow_mem : sep lam' ^ D lam' ∈ centreWeightedIdeal (P_pts lam') (d₀ lam') (d_aff lam') (g_cent lam') :=
        maxIdeal_pow_le_centreWeightedIdeal (P_pts lam') (d₀ lam') (d_aff lam') (g_cent lam')
          (hg_cent lam') (Ideal.pow_mem_pow hsep_mem (D lam'))
      have hdvd : sep lam' ^ D lam' ∣ u * multFactor :=
        dvd_mul_of_dvd_right (Finset.dvd_prod_of_mem (fun t => sep t ^ D t) hmem_er) u
      rcases hdvd with ⟨q, hq⟩
      rw [hq]
      exact Ideal.mul_mem_right _ _ hpow_mem
  obtain ⟨f, hf⟩ := hphi (u * multFactor)
  let D_f : ℕ := max f.totalDegree k₀_gen
  let F : PolyRing ℂ M.N := homogAtZero D_f f
  have hF_hom : F.IsHomogeneous D_f := homogAtZero_isHomogeneous D_f f
  have hF_phi : M.phi F = u * multFactor := by rw [phi_homogAtZero M (le_max_left _ _), hf]
  have hF_tr : F ∈ Ideal.span (Set.range gens) := by
    rw [hspan]
    refine ⟨?_, fun d hd => ?_⟩
    · rw [concreteCentreIdeal, mem_homogeneousPreimageIdeal_of_isHomogeneous M.phi _ hF_hom, hF_phi]
      exact hu_prod_inf
    · rw [MvPolynomial.homogeneousComponent_of_mem hF_hom]
      have hne : d ≠ D_f := by have : k₀_gen ≤ D_f := le_max_right _ _; omega
      simp [hne]
  have hord_F : ((localGenOrd M gens Γ v : ℤ) : WithTop ℤ) ≤
      (projEmbed Γ v (Γ.toFuncField (M.phi F))).orderTop := by
    refine Submodule.span_induction ?_ ?_ ?_ ?_ hF_tr
    · rintro _ ⟨j, rfl⟩
      exact localGenOrd_le_orderTop_gen M gens Γ haff j
    · simp
    · intro a b _ _ ha hb
      rw [map_add, map_add, map_add]
      exact le_trans (le_min ha hb) HahnSeries.min_orderTop_le_orderTop_add
    · intro c a _ ha
      rw [smul_eq_mul, map_mul, map_mul, map_mul, SmoothCurveModel.orderTop_mul_eq]
      have hc0 := isAffinePlace_orderTop_nonneg Γ haff (M.phi c)
      simpa using add_le_add hc0 ha
  rw [hF_phi, map_mul, map_mul, SmoothCurveModel.orderTop_mul_eq] at hord_F
  have hmult_ord0 : (projEmbed Γ v (Γ.toFuncField multFactor)).orderTop = (0 : WithTop ℤ) := by
    apply le_antisymm
    · apply HahnSeries.orderTop_le_of_coeff_ne_zero
      have hc0 := coeff_placePowerSeries Γ v haff multFactor 0
      have hres_eq : placeResidue Γ v haff multFactor = evalPoint (P_pts lam) multFactor :=
        placeResidue_eq_evalPoint Γ haff hx hy hX multFactor
      change (projEmbed Γ v (Γ.toFuncField multFactor)).coeff ((0 : ℕ) : ℤ) ≠ 0
      rw [← hc0, PowerSeries.coeff_zero_eq_constantCoeff]
      change placeResidue Γ v haff multFactor ≠ 0
      rw [hres_eq]
      exact hmult_res
    · exact isAffinePlace_orderTop_nonneg Γ haff multFactor
  rw [hmult_ord0, add_zero] at hord_F
  exact hord_F

/-- **Local Coordinate Order Bounds (`localGenOrd_le_centre_coords`):**
At ANY place `v` lying over `P_pts lam`, `localGenOrd M gens Γ v` is bounded above by
`d₀ lam • orderTop (xShift (P_pts lam))` and `d_aff lam i • orderTop (coordShift (P_pts lam) (g_cent lam) i)`. -/
theorem localGenOrd_le_centre_coords
    {w₀ : ℝ} {hw₀ : 0 < w₀} {w : Fin m → ℝ} {hw : ∀ i, 0 < w i} {R : ℝ} {hR : 0 < R}
    (M : ConcreteProjectiveModel A_c B_c m w₀ hw₀ w hw R hR)
    (hphi : Function.Surjective M.phi)
    {Λ : Type*} [Fintype Λ] (P_pts : Λ → AffinePoint ℂ A_c B_c m)
    (hP_inj : Function.Injective P_pts)
    (d₀ : Λ → ℕ) (d_aff : Λ → Fin m → ℕ) (g_cent : Λ → Fin m → Polynomial ℂ)
    (hg_cent : ∀ lam i, (g_cent lam i).eval 0 = 0)
    {k₀_gen : ℕ}
    (gens : Fin (M_gen + 1) → PolyRing ℂ M.N)
    (hspan : Ideal.span (Set.range gens) =
      idealTrunc (concreteCentreIdeal M P_pts d₀ d_aff g_cent 1) k₀_gen)
    (Γ : ConcreteCurveModel A_c B_c m)
    {v : ProjPlace Γ} {lam : Λ} (hv_over : LiesOverCentre Γ v (P_pts lam)) :
    ((localGenOrd M gens Γ v : ℤ) : WithTop ℤ) ≤
      (d₀ lam) • (projEmbed Γ v (Γ.toFuncField (xShift (P_pts lam)))).orderTop ∧
    ∀ i : Fin m,
      ((localGenOrd M gens Γ v : ℤ) : WithTop ℤ) ≤
        (d_aff lam i) • (projEmbed Γ v (Γ.toFuncField (coordShift (P_pts lam) (g_cent lam) i))).orderTop := by
  constructor
  · have hmem : xShift (P_pts lam) ^ d₀ lam ∈
        centreWeightedIdeal (P_pts lam) (d₀ lam) (d_aff lam) (g_cent lam) :=
      Ideal.subset_span (Or.inl (Set.mem_insert _ _))
    have h := localGenOrd_le_orderTop_of_mem_centreWeightedIdeal M hphi P_pts hP_inj
      d₀ d_aff g_cent hg_cent gens hspan Γ hv_over hmem
    simpa [map_pow, SmoothCurveModel.orderTop_pow_eq] using h
  · intro i
    have hmem : coordShift (P_pts lam) (g_cent lam) i ^ d_aff lam i ∈
        centreWeightedIdeal (P_pts lam) (d₀ lam) (d_aff lam) (g_cent lam) :=
      Ideal.subset_span (Or.inr ⟨i, rfl⟩)
    have h := localGenOrd_le_orderTop_of_mem_centreWeightedIdeal M hphi P_pts hP_inj
      d₀ d_aff g_cent hg_cent gens hspan Γ hv_over hmem
    simpa [map_pow, SmoothCurveModel.orderTop_pow_eq] using h

/-- **Weighted Local Multiplicity vs. Coordinate Orders (`vWeight_mul_localMult_le_orderTop`):**
Whenever `1 ≤ d₀ lam`, `1 ≤ d_aff lam i`, `v₀ * d₀ lam ≤ R`, and `(w i / θ) * d_aff lam i ≤ R`,
at every place `v` over `P_pts lam` with `h_v = localMult M gens Γ v`:
- `xShift (P_pts lam) ∉ Γ.p → v₀ * h_v ≤ zeroOrd Γ v (Γ.toFuncField (xShift (P_pts lam)))`,
- `coordShift (P_pts lam) (g_cent lam) i ∉ Γ.p → (w i / θ) * h_v ≤ zeroOrd Γ v (Γ.toFuncField (coordShift ... i))`. -/
theorem vWeight_mul_localMult_le_orderTop
    {w₀ v₀ θ : ℝ} {hw₀ : 0 < w₀} (hv₀ : 0 < v₀) (hθ0 : 0 < θ)
    {w : Fin m → ℝ} {hw : ∀ i, 0 < w i} {R : ℝ} {hR : 0 < R}
    (M : ConcreteProjectiveModel A_c B_c m w₀ hw₀ w hw R hR)
    (hphi : Function.Surjective M.phi)
    {Λ : Type*} [Fintype Λ] (P_pts : Λ → AffinePoint ℂ A_c B_c m)
    (hP_inj : Function.Injective P_pts)
    (d₀ : Λ → ℕ) (hd₀ : ∀ lam, 1 ≤ d₀ lam) (hd₀_le : ∀ lam, v₀ * (d₀ lam : ℝ) ≤ R)
    (d_aff : Λ → Fin m → ℕ) (hd_aff : ∀ lam i, 1 ≤ d_aff lam i)
    (hd_aff_le : ∀ lam i, (w i / θ) * (d_aff lam i : ℝ) ≤ R)
    (g_cent : Λ → Fin m → Polynomial ℂ)
    (hg_cent : ∀ lam i, (g_cent lam i).eval 0 = 0)
    {k₀_gen : ℕ}
    (gens : Fin (M_gen + 1) → PolyRing ℂ M.N)
    (hspan : Ideal.span (Set.range gens) =
      idealTrunc (concreteCentreIdeal M P_pts d₀ d_aff g_cent 1) k₀_gen)
    (Γ : ConcreteCurveModel A_c B_c m)
    {v : ProjPlace Γ} {lam : Λ} (hv_over : LiesOverCentre Γ v (P_pts lam)) :
    (xShift (P_pts lam) ∉ Γ.p →
      v₀ * localMult M gens Γ v ≤ (zeroOrd Γ v (Γ.toFuncField (xShift (P_pts lam))) : ℝ)) ∧
    (∀ i : Fin m, coordShift (P_pts lam) (g_cent lam) i ∉ Γ.p →
      (w i / θ) * localMult M gens Γ v ≤
        (zeroOrd Γ v (Γ.toFuncField (coordShift (P_pts lam) (g_cent lam) i)) : ℝ)) := by
  obtain ⟨hx_ord, hX_ord⟩ := localGenOrd_le_centre_coords M hphi P_pts hP_inj d₀ d_aff g_cent
    hg_cent gens hspan Γ hv_over
  rcases hv_over with ⟨haff, _, _, _⟩
  have haux : ∀ (r : R_EA A_c B_c m) (d : ℕ) (v_wt : ℝ),
      1 ≤ d → 0 < v_wt → v_wt * (d : ℝ) ≤ R →
      ((localGenOrd M gens Γ v : ℤ) : WithTop ℤ) ≤
        d • (projEmbed Γ v (Γ.toFuncField r)).orderTop →
      r ∉ Γ.p →
      v_wt * localMult M gens Γ v ≤ (zeroOrd Γ v (Γ.toFuncField r) : ℝ) := by
    intro r d v_wt hd hv_wt hvd hle hr_not
    have hne : Γ.toFuncField r ≠ 0 := by
      intro h0; apply hr_not
      have hmk : Ideal.Quotient.mk Γ.p r = 0 :=
        IsFractionRing.injective Γ.CoordRing Γ.FuncField (by
          change algebraMap Γ.CoordRing Γ.FuncField (Ideal.Quotient.mk Γ.p _) = algebraMap Γ.CoordRing Γ.FuncField 0
          rw [map_zero]; exact h0)
      exact Ideal.Quotient.eq_zero_iff_mem.mp hmk
    have hnn := isAffinePlace_orderTop_nonneg Γ haff r
    rw [projEmbed_orderTop_eq_placeOrder Γ v hne] at hnn hle
    have hord_nn : 0 ≤ placeOrder Γ v (Γ.toFuncField r) := WithTop.coe_le_coe.mp hnn
    have hz_eq : (zeroOrd Γ v (Γ.toFuncField r) : ℤ) = placeOrder Γ v (Γ.toFuncField r) :=
      Int.toNat_of_nonneg hord_nn
    rw [← WithTop.coe_nsmul, WithTop.coe_le_coe, nsmul_eq_mul, ← hz_eq] at hle
    have hle_R : (localGenOrd M gens Γ v : ℝ) ≤ (d : ℝ) * (zeroOrd Γ v (Γ.toFuncField r) : ℝ) := by
      exact_mod_cast hle
    unfold localMult
    rw [mul_div_assoc', div_le_iff₀ hR]
    calc v_wt * (localGenOrd M gens Γ v : ℝ)
        ≤ v_wt * ((d : ℝ) * (zeroOrd Γ v (Γ.toFuncField r) : ℝ)) :=
          mul_le_mul_of_nonneg_left hle_R hv_wt.le
      _ = (v_wt * (d : ℝ)) * (zeroOrd Γ v (Γ.toFuncField r) : ℝ) := by ring
      _ ≤ R * (zeroOrd Γ v (Γ.toFuncField r) : ℝ) :=
          mul_le_mul_of_nonneg_right hvd (Nat.cast_nonneg _)
      _ = (zeroOrd Γ v (Γ.toFuncField r) : ℝ) * R := by ring
  exact ⟨fun hr => haux _ (d₀ lam) v₀ (hd₀ lam) hv₀ (hd₀_le lam) hx_ord hr,
    fun i hr => haux _ (d_aff lam i) (w i / θ) (hd_aff lam i) (div_pos (hw i) hθ0)
      (hd_aff_le lam i) (hX_ord i) hr⟩

/-- At any place `v` lying over `P_pts lam`, `0 < localGenOrd M gens Γ v` (when all exponents
are `≥ 1` and `gens` are homogeneous of degree `k₀_gen`). -/
theorem localGenOrd_pos_of_liesOverCentre
    {w₀ : ℝ} {hw₀ : 0 < w₀} {w : Fin m → ℝ} {hw : ∀ i, 0 < w i} {R : ℝ} {hR : 0 < R}
    (M : ConcreteProjectiveModel A_c B_c m w₀ hw₀ w hw R hR)
    (hphi : Function.Surjective M.phi)
    {Λ : Type*} [Fintype Λ] (P_pts : Λ → AffinePoint ℂ A_c B_c m)
    (d₀ : Λ → ℕ) (hd₀ : ∀ lam, 1 ≤ d₀ lam)
    (d_aff : Λ → Fin m → ℕ) (hd_aff : ∀ lam i, 1 ≤ d_aff lam i)
    (g_cent : Λ → Fin m → Polynomial ℂ) (hg_cent : ∀ lam i, (g_cent lam i).eval 0 = 0)
    {k₀_gen : ℕ}
    (gens : Fin (M_gen + 1) → PolyRing ℂ M.N)
    (hgens_hom : ∀ j, (gens j).IsHomogeneous k₀_gen)
    (hspan : Ideal.span (Set.range gens) =
      idealTrunc (concreteCentreIdeal M P_pts d₀ d_aff g_cent 1) k₀_gen)
    (Γ : ConcreteCurveModel A_c B_c m)
    {v : ProjPlace Γ} {lam : Λ} (hv_over : LiesOverCentre Γ v (P_pts lam)) :
    0 < localGenOrd M gens Γ v := by
  obtain ⟨j₀, hj₀⟩ := exists_gen_notMem_curvePrime M hphi P_pts d₀ d_aff g_cent hg_cent gens hspan Γ
  have hact_ne : (Finset.univ.filter (fun j : Fin (M_gen + 1) => M.phi (gens j) ∉ Γ.p)).Nonempty :=
    ⟨j₀, Finset.mem_filter.mpr ⟨Finset.mem_univ j₀, hj₀⟩⟩
  unfold localGenOrd
  simp only [hact_ne, ↓reduceDIte, Finset.lt_inf'_iff]
  intro j hj
  have hj_not : M.phi (gens j) ∉ Γ.p := (Finset.mem_filter.mp hj).2
  have hj_tr : gens j ∈ idealTrunc (concreteCentreIdeal M P_pts d₀ d_aff g_cent 1) k₀_gen := by
    rw [← hspan]; exact Ideal.subset_span ⟨j, rfl⟩
  have hj_J1 : gens j ∈ concreteCentreIdeal M P_pts d₀ d_aff g_cent 1 := hj_tr.1
  have hj_cw : M.phi (gens j) ∈ centreWeightedIdeal (P_pts lam) (d₀ lam) (d_aff lam) (g_cent lam) := by
    rw [concreteCentreIdeal, mem_homogeneousPreimageIdeal_of_isHomogeneous M.phi _ (hgens_hom j),
      Ideal.mem_iInf] at hj_J1
    simpa [pow_one] using hj_J1 lam
  have hj_max : M.phi (gens j) ∈ maxIdeal (P_pts lam) :=
    centreWeightedIdeal_le_maxIdeal (P_pts lam) (d₀ lam) (hd₀ lam) (d_aff lam) (hd_aff lam)
      (g_cent lam) (hg_cent lam) hj_cw
  rcases hv_over with ⟨haff, hx, hy, hX⟩
  have hres0 : placeResidue Γ v haff (M.phi (gens j)) = 0 := by
    rw [placeResidue_eq_evalPoint Γ haff hx hy hX]
    exact (mem_maxIdeal_iff (P_pts lam) _).mp hj_max
  have h1 := (placeResidue_eq_zero_iff_one_le_orderTop Γ v haff (M.phi (gens j))).mp hres0
  have hne : Γ.toFuncField (M.phi (gens j)) ≠ 0 := by
    intro h0; apply hj_not
    have hmk : Ideal.Quotient.mk Γ.p (M.phi (gens j)) = 0 :=
      IsFractionRing.injective Γ.CoordRing Γ.FuncField (by
        change algebraMap Γ.CoordRing Γ.FuncField (Ideal.Quotient.mk Γ.p _) = algebraMap Γ.CoordRing Γ.FuncField 0
        rw [map_zero]; exact h0)
    exact Ideal.Quotient.eq_zero_iff_mem.mp hmk
  rw [projEmbed_orderTop_eq_placeOrder Γ v hne] at h1
  have h1' : (1 : ℤ) ≤ placeOrder Γ v (Γ.toFuncField (M.phi (gens j))) := WithTop.coe_le_coe.mp h1
  unfold zeroOrd
  omega

end AffinePlacesAndLocalGenOrd

/-! ### Section 3: Formal Power Series Evaluation at a Place & Frame-Derivative Weight Drop -/

section FormalEvalAndFrameWeightDrop

variable {A_c B_c : ℂ} {m M_gen : ℕ}

/-- Finite box `{α : Fin (m + 1) →₀ ℕ | ∀ a, α a ≤ n}`. -/
private def boxLeFinset (m n : ℕ) : Finset (Fin (m + 1) →₀ ℕ) :=
  (Fintype.piFinset fun _ : Fin (m + 1) => Finset.range (n + 1)).image
    Finsupp.equivFunOnFinite.symm

private lemma mem_boxLeFinset {m n : ℕ} (α : Fin (m + 1) →₀ ℕ) :
    α ∈ boxLeFinset m n ↔ ∀ a : Fin (m + 1), α a ≤ n := by
  simp only [boxLeFinset, Finset.mem_image, Fintype.mem_piFinset, Finset.mem_range]
  constructor
  · rintro ⟨f, hf, rfl⟩ a
    exact Nat.lt_succ_iff.mp (hf a)
  · intro h
    exact ⟨fun a => α a, fun a => Nat.lt_succ_of_le (h a), by ext a; rfl⟩

private lemma coeff_pow_eq_zero_of_lt_weighted {s : PowerSeries ℂ} {e : ℝ}
    (_he : 0 ≤ e) (hs : ∀ k : ℕ, (k : ℝ) < e → PowerSeries.coeff k s = 0) :
    ∀ (d n : ℕ), (n : ℝ) < (d : ℝ) * e → PowerSeries.coeff n (s ^ d) = 0 := by
  intro d
  induction d with
  | zero =>
    intro n hn
    simp only [Nat.cast_zero, zero_mul] at hn
    exact absurd hn (not_lt_of_ge (Nat.cast_nonneg n))
  | succ d ih =>
    intro n hn
    rw [pow_succ, PowerSeries.coeff_mul]
    apply Finset.sum_eq_zero
    intro p hp
    have hpq : p.1 + p.2 = n := Finset.HasAntidiagonal.mem_antidiagonal.mp hp
    by_cases h1 : (p.1 : ℝ) < (d : ℝ) * e
    · rw [ih p.1 h1, zero_mul]
    · push Not at h1
      have h2 : (p.2 : ℝ) < e := by
        have hsum : (p.1 : ℝ) + (p.2 : ℝ) = (n : ℝ) := by exact_mod_cast hpq
        push_cast at hn
        linarith
      rw [hs p.2 h2, mul_zero]

private lemma coeff_prod_pow_eq_zero_of_lt_weighted {ι : Type*} (s : Finset ι)
    (t : ι → PowerSeries ℂ) (e : ι → ℝ) (he : ∀ a, 0 ≤ e a)
    (ht : ∀ (a : ι) (k : ℕ), (k : ℝ) < e a → PowerSeries.coeff k (t a) = 0) (α : ι → ℕ) :
    ∀ n : ℕ, (n : ℝ) < ∑ a ∈ s, (α a : ℝ) * e a →
      PowerSeries.coeff n (∏ a ∈ s, t a ^ α a) = 0 := by
  induction s using Finset.induction_on with
  | empty =>
    intro n hn
    simp only [Finset.sum_empty] at hn
    exact absurd hn (not_lt_of_ge (Nat.cast_nonneg n))
  | insert a s ha ih =>
    intro n hn
    rw [Finset.prod_insert ha, PowerSeries.coeff_mul]
    rw [Finset.sum_insert ha] at hn
    apply Finset.sum_eq_zero
    intro p hp
    have hpq : p.1 + p.2 = n := Finset.HasAntidiagonal.mem_antidiagonal.mp hp
    by_cases h1 : (p.1 : ℝ) < (α a : ℝ) * e a
    · rw [coeff_pow_eq_zero_of_lt_weighted (he a) (ht a) (α a) p.1 h1, zero_mul]
    · push Not at h1
      have h2 : (p.2 : ℝ) < ∑ b ∈ s, (α b : ℝ) * e b := by
        have hsum : (p.1 : ℝ) + (p.2 : ℝ) = (n : ℝ) := by exact_mod_cast hpq
        linarith
      rw [ih p.2 h2, mul_zero]

private lemma coeff_prod_pow_eq_zero_of_not_mem_box {m n : ℕ}
    (t : Fin (m + 1) → PowerSeries ℂ) (ht0 : ∀ a, PowerSeries.constantCoeff (t a) = 0)
    {α : Fin (m + 1) →₀ ℕ} (hnot : α ∉ boxLeFinset m n) :
    PowerSeries.coeff n (∏ a : Fin (m + 1), t a ^ α a) = 0 := by
  have hex : ∃ a : Fin (m + 1), n < α a := by
    have h := mt (mem_boxLeFinset α).mpr hnot
    push Not at h
    exact h
  rcases hex with ⟨a₀, ha₀⟩
  apply coeff_prod_pow_eq_zero_of_lt_weighted Finset.univ t (fun _ => (1 : ℝ)) (fun _ => zero_le_one)
    (fun a k hk => by
      have hk1 : k < 1 := by exact_mod_cast hk
      have hk0 : k = 0 := by omega
      subst hk0
      rw [PowerSeries.coeff_zero_eq_constantCoeff]
      exact ht0 a)
    (fun a => α a) n
  have hsingle : (α a₀ : ℝ) * (1 : ℝ) ≤ ∑ a : Fin (m + 1), (α a : ℝ) * (1 : ℝ) :=
    Finset.single_le_sum (f := fun a : Fin (m + 1) => (α a : ℝ) * (1 : ℝ))
      (fun a _ => mul_nonneg (Nat.cast_nonneg _) zero_le_one) (Finset.mem_univ a₀)
  have hlt : (n : ℝ) < (α a₀ : ℝ) := by exact_mod_cast ha₀
  linarith

/-- Evaluation ring homomorphism `evalMvPSAtPlace : MvPowerSeries (Fin (m + 1)) ℂ →+* PowerSeries ℂ`
substituting `X a ↦ t a` for any tuple `t` with zero constant coefficients. -/
def evalMvPSAtPlace (t : Fin (m + 1) → PowerSeries ℂ)
    (ht0 : ∀ a : Fin (m + 1), PowerSeries.constantCoeff (t a) = 0) :
    MvPowerSeries (Fin (m + 1)) ℂ →+* PowerSeries ℂ where
  toFun F := PowerSeries.mk fun n =>
    ∑ α ∈ boxLeFinset m n,
      MvPowerSeries.coeff α F * PowerSeries.coeff n (∏ a : Fin (m + 1), t a ^ α a)
  map_one' := by
    ext n
    rw [PowerSeries.coeff_mk, PowerSeries.coeff_one]
    have h0mem : (0 : Fin (m + 1) →₀ ℕ) ∈ boxLeFinset m n := (mem_boxLeFinset 0).mpr fun _ => Nat.zero_le n
    rw [Finset.sum_eq_single 0]
    · simp [MvPowerSeries.coeff_one, PowerSeries.coeff_one]
    · intro α _ hα0
      simp [MvPowerSeries.coeff_one, hα0]
    · intro h; exact absurd h0mem h
  map_zero' := by
    ext n
    simp
  map_add' F G := by
    ext n
    simp only [PowerSeries.coeff_mk, map_add, add_mul, Finset.sum_add_distrib]
  map_mul' F G := by
    ext n
    rw [PowerSeries.coeff_mk, PowerSeries.coeff_mul]
    simp_rw [PowerSeries.coeff_mk]
    have hrhs_enl :
        ∑ p ∈ Finset.HasAntidiagonal.antidiagonal n,
          (∑ α ∈ boxLeFinset m p.1, MvPowerSeries.coeff α F * PowerSeries.coeff p.1 (∏ a, t a ^ α a)) *
          (∑ β ∈ boxLeFinset m p.2, MvPowerSeries.coeff β G * PowerSeries.coeff p.2 (∏ a, t a ^ β a)) =
        ∑ p ∈ Finset.HasAntidiagonal.antidiagonal n,
          (∑ α ∈ boxLeFinset m n, MvPowerSeries.coeff α F * PowerSeries.coeff p.1 (∏ a, t a ^ α a)) *
          (∑ β ∈ boxLeFinset m n, MvPowerSeries.coeff β G * PowerSeries.coeff p.2 (∏ a, t a ^ β a)) := by
      refine Finset.sum_congr rfl fun p hp => ?_
      have hpq : p.1 + p.2 = n := Finset.HasAntidiagonal.mem_antidiagonal.mp hp
      have hsub1 : boxLeFinset m p.1 ⊆ boxLeFinset m n := fun α hα =>
        (mem_boxLeFinset α).mpr fun a => ((mem_boxLeFinset α).mp hα a).trans (by omega)
      have hsub2 : boxLeFinset m p.2 ⊆ boxLeFinset m n := fun β hβ =>
        (mem_boxLeFinset β).mpr fun a => ((mem_boxLeFinset β).mp hβ a).trans (by omega)
      congr 1
      · exact Finset.sum_subset hsub1 fun α _ hnot => by
          rw [coeff_prod_pow_eq_zero_of_not_mem_box t ht0 hnot, mul_zero]
      · exact Finset.sum_subset hsub2 fun β _ hnot => by
          rw [coeff_prod_pow_eq_zero_of_not_mem_box t ht0 hnot, mul_zero]
    rw [hrhs_enl]
    have hrhs_swap :
        ∑ p ∈ Finset.HasAntidiagonal.antidiagonal n,
          (∑ α ∈ boxLeFinset m n, MvPowerSeries.coeff α F * PowerSeries.coeff p.1 (∏ a, t a ^ α a)) *
          (∑ β ∈ boxLeFinset m n, MvPowerSeries.coeff β G * PowerSeries.coeff p.2 (∏ a, t a ^ β a)) =
        ∑ α ∈ boxLeFinset m n, ∑ β ∈ boxLeFinset m n,
          (MvPowerSeries.coeff α F * MvPowerSeries.coeff β G) *
            PowerSeries.coeff n (∏ a, t a ^ (α a + β a)) := by
      trans ∑ p ∈ Finset.HasAntidiagonal.antidiagonal n, ∑ α ∈ boxLeFinset m n, ∑ β ∈ boxLeFinset m n,
          (MvPowerSeries.coeff α F * MvPowerSeries.coeff β G) *
            (PowerSeries.coeff p.1 (∏ a, t a ^ α a) * PowerSeries.coeff p.2 (∏ a, t a ^ β a))
      · refine Finset.sum_congr rfl fun p _ => ?_
        rw [Finset.sum_mul]
        refine Finset.sum_congr rfl fun α _ => ?_
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun β _ => by ring
      · rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun α _ => ?_
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun β _ => ?_
        rw [← Finset.mul_sum, ← PowerSeries.coeff_mul, ← Finset.prod_mul_distrib]
        congr 2
        refine Finset.prod_congr rfl fun a _ => (pow_add _ _ _).symm
    rw [hrhs_swap]
    have hlhs_exp :
        ∑ γ ∈ boxLeFinset m n,
          MvPowerSeries.coeff γ (F * G) * PowerSeries.coeff n (∏ a, t a ^ γ a) =
        ∑ γ ∈ boxLeFinset m n, ∑ p ∈ Finset.HasAntidiagonal.antidiagonal γ,
          (MvPowerSeries.coeff p.1 F * MvPowerSeries.coeff p.2 G) *
            PowerSeries.coeff n (∏ a, t a ^ (p.1 a + p.2 a)) := by
      refine Finset.sum_congr rfl fun γ _ => ?_
      rw [MvPowerSeries.coeff_mul, Finset.sum_mul]
      refine Finset.sum_congr rfl fun p hp => ?_
      have hpγ : p.1 + p.2 = γ := Finset.HasAntidiagonal.mem_antidiagonal.mp hp
      congr 2
      refine Finset.prod_congr rfl fun a _ => by rw [← hpγ]; rfl
    rw [hlhs_exp, ← Finset.sum_product']
    rw [← Finset.sum_filter_add_sum_filter_not (boxLeFinset m n ×ˢ boxLeFinset m n)
      (fun p => p.1 + p.2 ∈ boxLeFinset m n)]
    have hzero_out :
        ∑ p ∈ (boxLeFinset m n ×ˢ boxLeFinset m n).filter (fun p => p.1 + p.2 ∉ boxLeFinset m n),
          (MvPowerSeries.coeff p.1 F * MvPowerSeries.coeff p.2 G) *
            PowerSeries.coeff n (∏ a, t a ^ (p.1 a + p.2 a)) = 0 := by
      refine Finset.sum_eq_zero fun p hp => ?_
      have hnot : p.1 + p.2 ∉ boxLeFinset m n := (Finset.mem_filter.mp hp).2
      have hprod_eq : (∏ a : Fin (m + 1), t a ^ (p.1 a + p.2 a)) =
          ∏ a : Fin (m + 1), t a ^ ((p.1 + p.2) a) := rfl
      rw [hprod_eq, coeff_prod_pow_eq_zero_of_not_mem_box t ht0 hnot, mul_zero]
    rw [hzero_out, add_zero]
    symm
    rw [Finset.sum_sigma']
    refine Finset.sum_nbij' (fun p => (⟨p.1 + p.2, p⟩ : Sigma fun _ => (Fin (m + 1) →₀ ℕ) × (Fin (m + 1) →₀ ℕ)))
      (fun x => x.2) ?_ ?_ ?_ ?_ ?_
    · intro p hp
      have hmem := (Finset.mem_filter.mp hp).2
      exact Finset.mem_sigma.mpr ⟨hmem, Finset.HasAntidiagonal.mem_antidiagonal.mpr rfl⟩
    · intro x hx
      rw [Finset.mem_sigma] at hx
      have hsum : x.2.1 + x.2.2 = x.1 := Finset.HasAntidiagonal.mem_antidiagonal.mp hx.2
      rw [Finset.mem_filter, Finset.mem_product]
      refine ⟨⟨(mem_boxLeFinset x.2.1).mpr fun a => ?_, (mem_boxLeFinset x.2.2).mpr fun a => ?_⟩,
        by rw [hsum]; exact hx.1⟩
      · have := (mem_boxLeFinset x.1).mp hx.1 a; rw [← hsum] at this; simp at this; omega
      · have := (mem_boxLeFinset x.1).mp hx.1 a; rw [← hsum] at this; simp at this; omega
    · intro p _; rfl
    · intro x hx
      rw [Finset.mem_sigma] at hx
      exact Sigma.ext (Finset.HasAntidiagonal.mem_antidiagonal.mp hx.2) (heq_of_eq rfl)
    · intro p _; rfl

lemma evalMvPSAtPlace_C (t : Fin (m + 1) → PowerSeries ℂ)
    (ht0 : ∀ a : Fin (m + 1), PowerSeries.constantCoeff (t a) = 0) (c : ℂ) :
    evalMvPSAtPlace t ht0 (MvPowerSeries.C c) = PowerSeries.C c := by
  ext n
  simp only [evalMvPSAtPlace, RingHom.coe_mk, MonoidHom.coe_mk, OneHom.coe_mk, PowerSeries.coeff_mk]
  have h0mem : (0 : Fin (m + 1) →₀ ℕ) ∈ boxLeFinset m n := (mem_boxLeFinset 0).mpr fun _ => Nat.zero_le n
  rw [Finset.sum_eq_single 0]
  · simp [MvPowerSeries.coeff_C, PowerSeries.coeff_one, PowerSeries.coeff_C]
  · intro α _ hα0
    simp [MvPowerSeries.coeff_C, hα0]
  · intro h; exact absurd h0mem h

lemma evalMvPSAtPlace_X (t : Fin (m + 1) → PowerSeries ℂ)
    (ht0 : ∀ a : Fin (m + 1), PowerSeries.constantCoeff (t a) = 0) (a : Fin (m + 1)) :
    evalMvPSAtPlace t ht0 (MvPowerSeries.X a) = t a := by
  ext n
  simp only [evalMvPSAtPlace, RingHom.coe_mk, MonoidHom.coe_mk, OneHom.coe_mk, PowerSeries.coeff_mk]
  cases n with
  | zero =>
    rw [PowerSeries.coeff_zero_eq_constantCoeff, ht0 a]
    apply Finset.sum_eq_zero
    intro α hα
    have hα0 : α = 0 := by
      ext b; exact Nat.eq_zero_of_le_zero ((mem_boxLeFinset α).mp hα b)
    subst hα0
    have hne : (0 : Fin (m + 1) →₀ ℕ) ≠ Finsupp.single a 1 := by
      intro h; have := congrArg (fun f : Fin (m + 1) →₀ ℕ => f a) h; simp at this
    simp [MvPowerSeries.coeff_X, hne]
  | succ k =>
    have hsmem : Finsupp.single a 1 ∈ boxLeFinset m (k + 1) :=
      (mem_boxLeFinset _).mpr fun b => by
        by_cases hba : b = a
        · subst hba; simp
        · simp [Finsupp.single_eq_of_ne hba]
    rw [Finset.sum_eq_single (Finsupp.single a 1)]
    · rw [MvPowerSeries.coeff_X, ite_eq_left_iff.mpr (fun h => absurd rfl h), one_mul]
      congr 1
      rw [Finset.prod_eq_single a]
      · simp
      · intro b _ hba; simp [Finsupp.single_eq_of_ne hba]
      · intro ha; exact absurd (Finset.mem_univ a) ha
    · intro α _ hαne
      rw [MvPowerSeries.coeff_X, ite_eq_right_iff.mpr (fun h => absurd h hαne), zero_mul]
    · intro h; exact absurd hsmem h

lemma constantCoeff_evalMvPSAtPlace (t : Fin (m + 1) → PowerSeries ℂ)
    (ht0 : ∀ a : Fin (m + 1), PowerSeries.constantCoeff (t a) = 0)
    (F : MvPowerSeries (Fin (m + 1)) ℂ) :
    PowerSeries.constantCoeff (evalMvPSAtPlace t ht0 F) = MvPowerSeries.coeff 0 F := by
  rw [← PowerSeries.coeff_zero_eq_constantCoeff]
  simp only [evalMvPSAtPlace, RingHom.coe_mk, MonoidHom.coe_mk, OneHom.coe_mk, PowerSeries.coeff_mk]
  have hbox0 : boxLeFinset m 0 = {0} := by
    ext α
    rw [mem_boxLeFinset, Finset.mem_singleton]
    constructor
    · intro h; ext a; exact Nat.eq_zero_of_le_zero (h a)
    · rintro rfl a; exact le_rfl
  rw [hbox0, Finset.sum_singleton]
  simp

/-- **Compatibility of `evalMvPSAtPlace` with `formalExpand` (`evalMvPSAtPlace_formalExpand_eq`):**
At any place `v` lying over `P` (`hy₀ : P.y₀ ≠ 0`), substituting
`t 0 = placePowerSeries (xShift P)` and `t i.succ = placePowerSeries (coordShift P g i)` into
`formalExpand P hy₀ g r` recovers `placePowerSeries Γ v hv r` identically for ALL `r : R_EA`! -/
theorem evalMvPSAtPlace_formalExpand_eq
    (Γ : ConcreteCurveModel A_c B_c m)
    {v : ProjPlace Γ} {P : AffinePoint ℂ A_c B_c m} (hy₀ : P.y₀ ≠ 0)
    (g : Fin m → Polynomial ℂ) (hg : ∀ i, (g i).eval 0 = 0)
    (hv : IsAffinePlace Γ v)
    (hx : placeResidue Γ v hv (MvPolynomial.C (WeierstrassCoordRing.xGen A_c B_c)) = P.x₀)
    (hy : placeResidue Γ v hv (MvPolynomial.C (WeierstrassCoordRing.yGen A_c B_c)) = P.y₀)
    (hX : ∀ i : Fin m, placeResidue Γ v hv (MvPolynomial.X i) = P.c i)
    (r : R_EA A_c B_c m) :
    let t : Fin (m + 1) → PowerSeries ℂ :=
      Fin.cons (placePowerSeries Γ v hv (xShift P))
        (fun i => placePowerSeries Γ v hv (coordShift P g i))
    have ht0 : ∀ a : Fin (m + 1), PowerSeries.constantCoeff (t a) = 0 :=
      Fin.cases (by
          change placeResidue Γ v hv (xShift P) = 0
          rw [placeResidue_eq_evalPoint Γ hv hx hy hX, evalPoint_xShift])
        (fun i => by
          change placeResidue Γ v hv (coordShift P g i) = 0
          rw [placeResidue_eq_evalPoint Γ hv hx hy hX, evalPoint_coordShift P g i (hg i)])
    evalMvPSAtPlace t ht0 (formalExpand P hy₀ g r) = placePowerSeries Γ v hv r := by
  intro t ht0
  have hC_eq : ∀ c : ℂ,
      evalMvPSAtPlace t ht0 (formalExpand P hy₀ g (MvPolynomial.C (WeierstrassCoordRing.ofBase A_c B_c c))) =
        placePowerSeries Γ v hv (MvPolynomial.C (WeierstrassCoordRing.ofBase A_c B_c c)) := by
    intro c
    rw [formalExpand_C_ofBase, evalMvPSAtPlace_C]
    exact ((placePowerSeries Γ v hv).commutes c).symm
  have hx_eq : evalMvPSAtPlace t ht0 (formalExpand P hy₀ g (MvPolynomial.C (WeierstrassCoordRing.xGen A_c B_c))) =
      placePowerSeries Γ v hv (MvPolynomial.C (WeierstrassCoordRing.xGen A_c B_c)) := by
    have hx_split : (MvPolynomial.C (WeierstrassCoordRing.xGen A_c B_c) : R_EA A_c B_c m) =
        MvPolynomial.C (WeierstrassCoordRing.ofBase A_c B_c P.x₀) + xShift P := by
      simp [xShift]
    rw [hx_split, map_add, map_add, map_add, hC_eq P.x₀, formalExpand_xShift, evalMvPSAtPlace_X]
    rfl
  have hy_eq : evalMvPSAtPlace t ht0 (formalExpand P hy₀ g (MvPolynomial.C (WeierstrassCoordRing.yGen A_c B_c))) =
      placePowerSeries Γ v hv (MvPolynomial.C (WeierstrassCoordRing.yGen A_c B_c)) := by
    set y₁ : PowerSeries ℂ :=
      evalMvPSAtPlace t ht0 (formalExpand P hy₀ g (MvPolynomial.C (WeierstrassCoordRing.yGen A_c B_c)))
    set y₂ : PowerSeries ℂ :=
      placePowerSeries Γ v hv (MvPolynomial.C (WeierstrassCoordRing.yGen A_c B_c))
    have hrel : (MvPolynomial.C (WeierstrassCoordRing.yGen A_c B_c) : R_EA A_c B_c m) ^ 2 =
        (MvPolynomial.C (WeierstrassCoordRing.xGen A_c B_c)) ^ 3 +
          MvPolynomial.C (WeierstrassCoordRing.ofBase A_c B_c A_c) *
            MvPolynomial.C (WeierstrassCoordRing.xGen A_c B_c) +
          MvPolynomial.C (WeierstrassCoordRing.ofBase A_c B_c B_c) := by
      rw [← map_pow, ← map_pow, ← map_mul, ← map_add, ← map_add, WeierstrassCoordRing.yGen_sq]
    have hy1_sq : y₁ ^ 2 =
        (placePowerSeries Γ v hv (MvPolynomial.C (WeierstrassCoordRing.xGen A_c B_c))) ^ 3 +
          placePowerSeries Γ v hv (MvPolynomial.C (WeierstrassCoordRing.ofBase A_c B_c A_c)) *
            placePowerSeries Γ v hv (MvPolynomial.C (WeierstrassCoordRing.xGen A_c B_c)) +
          placePowerSeries Γ v hv (MvPolynomial.C (WeierstrassCoordRing.ofBase A_c B_c B_c)) := by
      have h := congrArg (fun z => evalMvPSAtPlace t ht0 (formalExpand P hy₀ g z)) hrel
      simpa only [y₁, map_pow, map_add, map_mul, hx_eq, hC_eq] using h
    have hy2_sq : y₂ ^ 2 =
        (placePowerSeries Γ v hv (MvPolynomial.C (WeierstrassCoordRing.xGen A_c B_c))) ^ 3 +
          placePowerSeries Γ v hv (MvPolynomial.C (WeierstrassCoordRing.ofBase A_c B_c A_c)) *
            placePowerSeries Γ v hv (MvPolynomial.C (WeierstrassCoordRing.xGen A_c B_c)) +
          placePowerSeries Γ v hv (MvPolynomial.C (WeierstrassCoordRing.ofBase A_c B_c B_c)) := by
      have h := congrArg (placePowerSeries Γ v hv) hrel
      simpa only [y₂, map_pow, map_add, map_mul] using h
    have hdiff_mul : (y₁ - y₂) * (y₁ + y₂) = 0 := by linear_combination hy1_sq - hy2_sq
    have hsum_ne : y₁ + y₂ ≠ 0 := by
      intro h0
      have hc0 := congrArg (PowerSeries.constantCoeff (R := ℂ)) h0
      rw [map_add, map_zero] at hc0
      have hc1 : PowerSeries.constantCoeff y₁ = P.y₀ := by
        dsimp only [y₁]
        rw [constantCoeff_evalMvPSAtPlace]
        simp only [formalExpand, MvPolynomial.eval₂Hom_C, formalExpandWeierstrass_yGen]
        change (embedT0 m (yPowerSeries A_c P.x₀ P.y₀)) 0 = P.y₀
        simp [embedT0, embedT0Fun, coeff_yPowerSeries, ySeriesCoeff_zero]
      have hc2 : PowerSeries.constantCoeff y₂ = P.y₀ := hy
      rw [hc1, hc2] at hc0
      have : (2 : ℂ) * P.y₀ = 0 := by linear_combination hc0
      exact mul_ne_zero two_ne_zero hy₀ this
    exact sub_eq_zero.mp ((mul_eq_zero.mp hdiff_mul).resolve_right hsum_ne)
  have hX_eq : ∀ i : Fin m,
      evalMvPSAtPlace t ht0 (formalExpand P hy₀ g (MvPolynomial.X i)) =
        placePowerSeries Γ v hv (MvPolynomial.X i) := by
    intro i
    have hsplit : (MvPolynomial.X i : R_EA A_c B_c m) =
        MvPolynomial.C (WeierstrassCoordRing.ofBase A_c B_c (P.c i)) +
          polyOfXShift P (g i) + coordShift P g i := by
      simp [coordShift]
    have hpoly_eq : ∀ q : Polynomial ℂ,
        evalMvPSAtPlace t ht0 (formalExpand P hy₀ g (polyOfXShift P q)) =
          placePowerSeries Γ v hv (polyOfXShift P q) := by
      intro q
      induction q using Polynomial.induction_on' with
      | add p₁ p₂ h1 h2 =>
        have hadd : polyOfXShift P (p₁ + p₂) = polyOfXShift P p₁ + polyOfXShift P p₂ := by
          simp [polyOfXShift, Polynomial.eval₂_add]
        rw [hadd, map_add, map_add, map_add, h1, h2]
      | monomial n a =>
        simp only [polyOfXShift, Polynomial.eval₂_monomial, RingHom.comp_apply, map_mul, map_pow,
          hC_eq, formalExpand_xShift, evalMvPSAtPlace_X]
        rfl
    rw [hsplit, map_add, map_add, map_add, map_add, map_add, map_add,
      hC_eq (P.c i), hpoly_eq (g i), formalExpand_coordShift, evalMvPSAtPlace_X]
    rfl
  have hW_eq : ∀ u : WeierstrassCoordRing ℂ A_c B_c,
      evalMvPSAtPlace t ht0 (formalExpand P hy₀ g (MvPolynomial.C u)) =
        placePowerSeries Γ v hv (MvPolynomial.C u) := by
    intro u
    have hpoly : ∀ q : Polynomial ℂ,
        evalMvPSAtPlace t ht0 (formalExpand P hy₀ g (MvPolynomial.C (⟨q, 0⟩ : WeierstrassCoordRing ℂ A_c B_c))) =
          placePowerSeries Γ v hv (MvPolynomial.C (⟨q, 0⟩ : WeierstrassCoordRing ℂ A_c B_c)) := by
      intro q
      induction q using Polynomial.induction_on' with
      | add p₁ p₂ h1 h2 =>
        have hadd : (⟨p₁ + p₂, 0⟩ : WeierstrassCoordRing ℂ A_c B_c) = ⟨p₁, 0⟩ + ⟨p₂, 0⟩ := by
          apply WeierstrassCoordRing.ext <;> simp
        rw [hadd, map_add, map_add, map_add, map_add, h1, h2]
      | monomial n a =>
        have hpow : ∀ k : ℕ, (WeierstrassCoordRing.xGen A_c B_c : WeierstrassCoordRing ℂ A_c B_c) ^ k =
            ⟨Polynomial.X ^ k, 0⟩ := by
          intro k; induction k with
          | zero => apply WeierstrassCoordRing.ext <;> simp
          | succ k ih => rw [pow_succ, ih]; apply WeierstrassCoordRing.ext <;> simp [WeierstrassCoordRing.xGen, pow_succ]
        have hmon : (⟨Polynomial.monomial n a, 0⟩ : WeierstrassCoordRing ℂ A_c B_c) =
            WeierstrassCoordRing.ofBase A_c B_c a * (WeierstrassCoordRing.xGen A_c B_c) ^ n := by
          rw [hpow n]
          apply WeierstrassCoordRing.ext
          · change Polynomial.monomial n a = Polynomial.C a * Polynomial.X ^ n + _
            simp [Polynomial.C_mul_X_pow_eq_monomial]
          · change (0 : Polynomial ℂ) = Polynomial.C a * 0 + 0 * Polynomial.X ^ n; simp
        rw [hmon, map_mul, map_pow, map_mul, map_pow, map_mul, map_pow, map_mul, map_pow, hC_eq a, hx_eq]
    have hu : u = ⟨u.p, 0⟩ + ⟨u.q, 0⟩ * WeierstrassCoordRing.yGen A_c B_c := by
      apply WeierstrassCoordRing.ext <;> simp [WeierstrassCoordRing.yGen]
    rw [hu, map_add, map_mul, map_add, map_mul, map_add, map_mul, map_add, map_mul,
      hpoly u.p, hpoly u.q, hy_eq]
  induction r using MvPolynomial.induction_on with
  | C u => exact hW_eq u
  | add p q hp hq => rw [map_add, map_add, map_add, hp, hq]
  | mul_X p i hp => rw [map_mul, map_mul, map_mul, hp, hX_eq i]

/-- **Weighted Vanishing-Order Transfer (`zeroOrd_ge_of_formalExpand_mem_weightGeIdeal`):**
If `formalExpand P hy₀ g r ∈ weightGeIdeal vFull M_van`, `r ∉ Γ.p`, and at a place `v` over `P`
we have `v₀ * h_v ≤ ord_v(xShift P)` (if `xShift P ∉ Γ.p`) and
`(w i / θ) * h_v ≤ ord_v(coordShift P g i)` (if `coordShift P g i ∉ Γ.p`), then
`M_van * h_v ≤ (zeroOrd Γ v (Γ.toFuncField r) : ℝ)`. -/
theorem zeroOrd_ge_of_formalExpand_mem_weightGeIdeal
    (Γ : ConcreteCurveModel A_c B_c m)
    {v : ProjPlace Γ} {P : AffinePoint ℂ A_c B_c m} (hy₀ : P.y₀ ≠ 0)
    (g : Fin m → Polynomial ℂ) (hg : ∀ i, (g i).eval 0 = 0)
    (hv_over : LiesOverCentre Γ v P)
    {vFull : Fin (m + 1) → ℝ} (hvFull : ∀ a, 0 ≤ vFull a)
    {M_van h_v : ℝ} (hh_nn : 0 ≤ h_v)
    (hx_bd : xShift P ∉ Γ.p → vFull 0 * h_v ≤ (zeroOrd Γ v (Γ.toFuncField (xShift P)) : ℝ))
    (hX_bd : ∀ i : Fin m, coordShift P g i ∉ Γ.p →
      vFull i.succ * h_v ≤ (zeroOrd Γ v (Γ.toFuncField (coordShift P g i)) : ℝ))
    {r : R_EA A_c B_c m} (hr_not : r ∉ Γ.p)
    (hmem : formalExpand P hy₀ g r ∈ weightGeIdeal vFull hvFull M_van) :
    M_van * h_v ≤ (zeroOrd Γ v (Γ.toFuncField r) : ℝ) := by
  rcases hv_over with ⟨haff, hx, hy, hX⟩
  let t : Fin (m + 1) → PowerSeries ℂ :=
    Fin.cons (placePowerSeries Γ v haff (xShift P))
      (fun i => placePowerSeries Γ v haff (coordShift P g i))
  have ht0 : ∀ a : Fin (m + 1), PowerSeries.constantCoeff (t a) = 0 :=
    Fin.cases (by
        change placeResidue Γ v haff (xShift P) = 0
        rw [placeResidue_eq_evalPoint Γ haff hx hy hX, evalPoint_xShift])
      (fun i => by
        change placeResidue Γ v haff (coordShift P g i) = 0
        rw [placeResidue_eq_evalPoint Γ haff hx hy hX, evalPoint_coordShift P g i (hg i)])
  have ht_coeff0 : ∀ (a : Fin (m + 1)) (k : ℕ), (k : ℝ) < vFull a * h_v →
      PowerSeries.coeff k (t a) = 0 := by
    have hsingle : ∀ (s : R_EA A_c B_c m) (e : ℝ),
        (s ∉ Γ.p → e ≤ (zeroOrd Γ v (Γ.toFuncField s) : ℝ)) →
        ∀ k : ℕ, (k : ℝ) < e → PowerSeries.coeff k (placePowerSeries Γ v haff s) = 0 := by
      intro s e hbd k hk
      rw [coeff_placePowerSeries]
      by_cases hs : s ∈ Γ.p
      · have h0 : Γ.toFuncField s = 0 := by
          change algebraMap Γ.CoordRing Γ.FuncField (Ideal.Quotient.mk Γ.p s) = 0
          rw [Ideal.Quotient.eq_zero_iff_mem.mpr hs, map_zero]
        simp [h0]
      · have hne : Γ.toFuncField s ≠ 0 := by
          intro h0; apply hs
          have hmk : Ideal.Quotient.mk Γ.p s = 0 :=
            IsFractionRing.injective Γ.CoordRing Γ.FuncField (by
              change algebraMap Γ.CoordRing Γ.FuncField (Ideal.Quotient.mk Γ.p s) = algebraMap Γ.CoordRing Γ.FuncField 0
              rw [map_zero]; exact h0)
          exact Ideal.Quotient.eq_zero_iff_mem.mp hmk
        have hlt_ord : ((k : ℤ) : WithTop ℤ) < (projEmbed Γ v (Γ.toFuncField s)).orderTop := by
          have hnn := isAffinePlace_orderTop_nonneg Γ haff s
          rw [projEmbed_orderTop_eq_placeOrder Γ v hne] at hnn ⊢
          have hord_nn : 0 ≤ placeOrder Γ v (Γ.toFuncField s) := WithTop.coe_le_coe.mp hnn
          have hz_eq : (zeroOrd Γ v (Γ.toFuncField s) : ℤ) = placeOrder Γ v (Γ.toFuncField s) :=
            Int.toNat_of_nonneg hord_nn
          have hk_lt : (k : ℝ) < (zeroOrd Γ v (Γ.toFuncField s) : ℝ) := lt_of_lt_of_le hk (hbd hs)
          have hk_lt_nat : k < zeroOrd Γ v (Γ.toFuncField s) := by exact_mod_cast hk_lt
          rw [WithTop.coe_lt_coe, ← hz_eq]
          exact_mod_cast hk_lt_nat
        exact HahnSeries.coeff_eq_zero_of_lt_orderTop hlt_ord
    intro a
    refine Fin.cases (hsingle (xShift P) (vFull 0 * h_v) hx_bd)
      (fun i => hsingle (coordShift P g i) (vFull i.succ * h_v) (hX_bd i)) a
  have hcoeff_r0 : ∀ n : ℕ, (n : ℝ) < M_van * h_v →
      PowerSeries.coeff n (placePowerSeries Γ v haff r) = 0 := by
    intro n hn
    rw [← evalMvPSAtPlace_formalExpand_eq Γ hy₀ g hg haff hx hy hX r]
    simp only [evalMvPSAtPlace, RingHom.coe_mk, MonoidHom.coe_mk, OneHom.coe_mk, PowerSeries.coeff_mk]
    apply Finset.sum_eq_zero
    intro α _
    by_cases hwt : vWeight vFull α < M_van
    · rw [hmem α hwt, zero_mul]
    · push Not at hwt
      have hsum_ge : M_van * h_v ≤ ∑ a : Fin (m + 1), (α a : ℝ) * (vFull a * h_v) := by
        have hrew : ∑ a : Fin (m + 1), (α a : ℝ) * (vFull a * h_v) = vWeight vFull α * h_v := by
          unfold vWeight
          rw [Finset.sum_mul]
          refine Finset.sum_congr rfl fun a _ => by ring
        rw [hrew]
        exact mul_le_mul_of_nonneg_right hwt hh_nn
      have hprod0 := coeff_prod_pow_eq_zero_of_lt_weighted Finset.univ t (fun a => vFull a * h_v)
        (fun a => mul_nonneg (hvFull a) hh_nn) ht_coeff0 (fun a => α a) n (lt_of_lt_of_le hn hsum_ge)
      rw [hprod0, mul_zero]
  -- Deduce `M_van * h_v ≤ zeroOrd Γ v (Γ.toFuncField r)`.
  by_contra hlt
  push Not at hlt
  have hne : Γ.toFuncField r ≠ 0 := by
    intro h0; apply hr_not
    have hmk : Ideal.Quotient.mk Γ.p r = 0 :=
      IsFractionRing.injective Γ.CoordRing Γ.FuncField (by
        change algebraMap Γ.CoordRing Γ.FuncField (Ideal.Quotient.mk Γ.p r) = algebraMap Γ.CoordRing Γ.FuncField 0
        rw [map_zero]; exact h0)
    exact Ideal.Quotient.eq_zero_iff_mem.mp hmk
  set k : ℕ := zeroOrd Γ v (Γ.toFuncField r)
  have hnn := isAffinePlace_orderTop_nonneg Γ haff r
  have hord_eq := projEmbed_orderTop_eq_placeOrder Γ v hne
  rw [hord_eq] at hnn
  have hord_nn : 0 ≤ placeOrder Γ v (Γ.toFuncField r) := WithTop.coe_le_coe.mp hnn
  have hk_eq : (k : ℤ) = placeOrder Γ v (Γ.toFuncField r) := Int.toNat_of_nonneg hord_nn
  have hord_k : (projEmbed Γ v (Γ.toFuncField r)).orderTop = ((k : ℤ) : WithTop ℤ) := by
    rw [hord_eq, hk_eq]
  -- Show `(k + 1 : ℤ) ≤ orderTop`, contradicting `orderTop = k`.
  have hle_k1 : (((k + 1 : ℕ) : ℤ) : WithTop ℤ) ≤ (projEmbed Γ v (Γ.toFuncField r)).orderTop := by
    rw [HahnSeries.le_orderTop_iff_forall]
    intro n hn
    have hlt_n : n < (k + 1 : ℕ) := WithTop.coe_lt_coe.mp hn
    rcases lt_or_eq_of_le (show n ≤ (k : ℤ) by omega) with hlt_k | rfl
    · exact HahnSeries.coeff_eq_zero_of_lt_orderTop (by rw [hord_k]; exact WithTop.coe_lt_coe.mpr hlt_k)
    · rw [← coeff_placePowerSeries Γ v haff r k]
      exact hcoeff_r0 k hlt
  rw [hord_k, WithTop.coe_le_coe] at hle_k1
  omega

/-! #### Formal Partial Derivatives and Frame-Derivative Weight Drop -/

/-- Formal partial derivative `∂/∂X_a` on `MvPowerSeries (Fin (m + 1)) ℂ`. -/
def formalPderiv (a : Fin (m + 1)) (F : MvPowerSeries (Fin (m + 1)) ℂ) :
    MvPowerSeries (Fin (m + 1)) ℂ :=
  fun α => ((α a + 1 : ℕ) : ℂ) * MvPowerSeries.coeff (α + Finsupp.single a 1) F

lemma coeff_formalPderiv (a : Fin (m + 1)) (F : MvPowerSeries (Fin (m + 1)) ℂ)
    (α : Fin (m + 1) →₀ ℕ) :
    MvPowerSeries.coeff α (formalPderiv a F) =
      ((α a + 1 : ℕ) : ℂ) * MvPowerSeries.coeff (α + Finsupp.single a 1) F := rfl

lemma formalPderiv_add (a : Fin (m + 1)) (F G : MvPowerSeries (Fin (m + 1)) ℂ) :
    formalPderiv a (F + G) = formalPderiv a F + formalPderiv a G := by
  ext α; simp [coeff_formalPderiv, mul_add]

lemma formalPderiv_C (a : Fin (m + 1)) (c : ℂ) :
    formalPderiv a (MvPowerSeries.C c) = 0 := by
  ext α
  rw [coeff_formalPderiv, MvPowerSeries.coeff_C, ite_eq_right_iff.mpr, mul_zero, map_zero]
  intro h
  have := congrArg (fun f : Fin (m + 1) →₀ ℕ => f a) h
  simp at this

lemma formalPderiv_one (a : Fin (m + 1)) :
    formalPderiv a (1 : MvPowerSeries (Fin (m + 1)) ℂ) = 0 := by
  simpa using formalPderiv_C a 1

lemma formalPderiv_X (a b : Fin (m + 1)) :
    formalPderiv a (MvPowerSeries.X b : MvPowerSeries (Fin (m + 1)) ℂ) = if a = b then 1 else 0 := by
  ext α
  rw [coeff_formalPderiv, MvPowerSeries.coeff_X]
  by_cases hab : a = b
  · subst hab
    simp only [↓reduceIte, MvPowerSeries.coeff_one]
    by_cases hα : α = 0
    · subst hα; simp
    · have hne : α + Finsupp.single a 1 ≠ Finsupp.single a 1 := by
        intro h; apply hα; exact add_right_cancel (h.trans (zero_add _).symm)
      simp [hne, hα]
  · simp only [hab, ↓reduceIte, map_zero]
    have hne : α + Finsupp.single a 1 ≠ Finsupp.single b 1 := by
      intro h
      have := congrArg (fun f : Fin (m + 1) →₀ ℕ => f a) h
      simp [Finsupp.single_eq_of_ne hab] at this
    simp [hne]

lemma formalPderiv_mul (a : Fin (m + 1)) (F G : MvPowerSeries (Fin (m + 1)) ℂ) :
    formalPderiv a (F * G) = formalPderiv a F * G + F * formalPderiv a G := by
  ext α
  rw [coeff_formalPderiv, map_add, MvPowerSeries.coeff_mul, MvPowerSeries.coeff_mul,
    MvPowerSeries.coeff_mul]
  let S : Finset ((Fin (m + 1) →₀ ℕ) × (Fin (m + 1) →₀ ℕ)) :=
    Finset.HasAntidiagonal.antidiagonal (α + Finsupp.single a 1)
  have hsplit :
      ((α a + 1 : ℕ) : ℂ) *
        ∑ p ∈ S,
          MvPowerSeries.coeff p.1 F * MvPowerSeries.coeff p.2 G =
      (∑ p ∈ S,
        (p.1 a : ℂ) * MvPowerSeries.coeff p.1 F * MvPowerSeries.coeff p.2 G) +
      (∑ p ∈ S,
        MvPowerSeries.coeff p.1 F * ((p.2 a : ℂ) * MvPowerSeries.coeff p.2 G)) := by
    rw [Finset.mul_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun p hp => ?_
    have hpa : p.1 a + p.2 a = α a + 1 := by
      have h := congrArg (fun f : Fin (m + 1) →₀ ℕ => f a)
        (Finset.HasAntidiagonal.mem_antidiagonal.mp hp)
      simpa using h
    have hpaC : ((α a + 1 : ℕ) : ℂ) = (p.1 a : ℂ) + (p.2 a : ℂ) := by exact_mod_cast hpa.symm
    rw [hpaC]; ring
  rw [hsplit]
  congr 1
  · rw [← Finset.sum_filter_add_sum_filter_not S (fun p => 0 < p.1 a)]
    have hzero : ∑ p ∈ S.filter
        (fun p => ¬ 0 < p.1 a),
        (p.1 a : ℂ) * MvPowerSeries.coeff p.1 F * MvPowerSeries.coeff p.2 G = 0 := by
      refine Finset.sum_eq_zero fun p hp => ?_
      have h0 : p.1 a = 0 := by have := (Finset.mem_filter.mp hp).2; omega
      simp [h0]
    rw [hzero, add_zero]
    refine Finset.sum_nbij'
      (fun p => (p.1 - Finsupp.single a 1, p.2))
      (fun q => (q.1 + Finsupp.single a 1, q.2)) ?_ ?_ ?_ ?_ ?_
    · intro p hp
      have hmem := Finset.HasAntidiagonal.mem_antidiagonal.mp (Finset.mem_filter.mp hp).1
      have hpos := (Finset.mem_filter.mp hp).2
      rw [Finset.HasAntidiagonal.mem_antidiagonal]
      ext b
      have hb := congrArg (fun f : Fin (m + 1) →₀ ℕ => f b) hmem
      by_cases hba : b = a
      · subst hba; simp at hb ⊢; omega
      · simp [Finsupp.single_eq_of_ne hba] at hb ⊢; exact hb
    · intro q hq
      have hmem := Finset.HasAntidiagonal.mem_antidiagonal.mp hq
      rw [Finset.mem_filter, Finset.HasAntidiagonal.mem_antidiagonal]
      refine ⟨?_, by simp⟩
      rw [add_right_comm, hmem]
    · intro p hp
      have hpos := (Finset.mem_filter.mp hp).2
      ext b
      · by_cases hba : b = a
        · subst hba; simp; omega
        · simp [Finsupp.single_eq_of_ne hba]
      · rfl
    · intro q _
      ext b
      · by_cases hba : b = a
        · subst hba; simp
        · simp
      · rfl
    · intro p hp
      have hpos := (Finset.mem_filter.mp hp).2
      rw [coeff_formalPderiv]
      have hadd : (p.1 - Finsupp.single a 1) + Finsupp.single a 1 = p.1 := by
        ext b
        by_cases hba : b = a
        · subst hba; simp; omega
        · simp [Finsupp.single_eq_of_ne hba]
      have ha_eq : ((p.1 - Finsupp.single a 1 : Fin (m + 1) →₀ ℕ)) a + 1 = p.1 a := by simp; omega
      rw [hadd, ha_eq]
  · rw [← Finset.sum_filter_add_sum_filter_not S (fun p => 0 < p.2 a)]
    have hzero : ∑ p ∈ S.filter
        (fun p => ¬ 0 < p.2 a),
        MvPowerSeries.coeff p.1 F * ((p.2 a : ℂ) * MvPowerSeries.coeff p.2 G) = 0 := by
      refine Finset.sum_eq_zero fun p hp => ?_
      have h0 : p.2 a = 0 := by have := (Finset.mem_filter.mp hp).2; omega
      simp [h0]
    rw [hzero, add_zero]
    refine Finset.sum_nbij'
      (fun p => (p.1, p.2 - Finsupp.single a 1))
      (fun q => (q.1, q.2 + Finsupp.single a 1)) ?_ ?_ ?_ ?_ ?_
    · intro p hp
      have hmem := Finset.HasAntidiagonal.mem_antidiagonal.mp (Finset.mem_filter.mp hp).1
      have hpos := (Finset.mem_filter.mp hp).2
      rw [Finset.HasAntidiagonal.mem_antidiagonal]
      ext b
      have hb := congrArg (fun f : Fin (m + 1) →₀ ℕ => f b) hmem
      by_cases hba : b = a
      · subst hba; simp at hb ⊢; omega
      · simp [Finsupp.single_eq_of_ne hba] at hb ⊢; exact hb
    · intro q hq
      have hmem := Finset.HasAntidiagonal.mem_antidiagonal.mp hq
      rw [Finset.mem_filter, Finset.HasAntidiagonal.mem_antidiagonal]
      refine ⟨?_, by simp⟩
      rw [← add_assoc, hmem]
    · intro p hp
      have hpos := (Finset.mem_filter.mp hp).2
      ext b
      · rfl
      · by_cases hba : b = a
        · subst hba; simp; omega
        · simp [Finsupp.single_eq_of_ne hba]
    · intro q _
      ext b
      · rfl
      · by_cases hba : b = a
        · subst hba; simp
        · simp
    · intro p hp
      have hpos := (Finset.mem_filter.mp hp).2
      rw [coeff_formalPderiv]
      have hadd : (p.2 - Finsupp.single a 1) + Finsupp.single a 1 = p.2 := by
        ext b
        by_cases hba : b = a
        · subst hba; simp; omega
        · simp [Finsupp.single_eq_of_ne hba]
      have ha_eq : ((p.2 - Finsupp.single a 1 : Fin (m + 1) →₀ ℕ)) a + 1 = p.2 a := by simp; omega
      rw [hadd, ha_eq]

lemma formalPderiv_pow (a : Fin (m + 1)) (F : MvPowerSeries (Fin (m + 1)) ℂ) (k : ℕ) :
    formalPderiv a (F ^ k) = (k : MvPowerSeries (Fin (m + 1)) ℂ) * F ^ (k - 1) * formalPderiv a F := by
  induction k with
  | zero => simp [formalPderiv_one]
  | succ k ih =>
    rw [pow_succ, formalPderiv_mul, ih]
    cases k with
    | zero => simp
    | succ k' =>
      simp only [Nat.add_sub_cancel, Nat.cast_add, Nat.cast_one]
      have hpow : F ^ k' * F = F ^ (k' + 1) := (pow_succ F k').symm
      calc ((k' : MvPowerSeries (Fin (m + 1)) ℂ) + 1) * F ^ k' * formalPderiv a F * F +
              F ^ (k' + 1) * formalPderiv a F
          = ((k' : MvPowerSeries (Fin (m + 1)) ℂ) + 1) * (F ^ k' * F) * formalPderiv a F +
              F ^ (k' + 1) * formalPderiv a F := by ring
        _ = ((k' : MvPowerSeries (Fin (m + 1)) ℂ) + 1) * F ^ (k' + 1) * formalPderiv a F +
              F ^ (k' + 1) * formalPderiv a F := by rw [hpow]
        _ = ((k' : MvPowerSeries (Fin (m + 1)) ℂ) + 1 + 1) * F ^ (k' + 1) * formalPderiv a F := by ring

/-- `formalPderiv a` lowers `weightGeIdeal` threshold by `vFull a`. -/
lemma formalPderiv_mem_weightGeIdeal {vFull : Fin (m + 1) → ℝ} (hvFull : ∀ a, 0 ≤ vFull a)
    (a : Fin (m + 1)) {M : ℝ} {F : MvPowerSeries (Fin (m + 1)) ℂ}
    (hF : F ∈ weightGeIdeal vFull hvFull M) :
    formalPderiv a F ∈ weightGeIdeal vFull hvFull (M - vFull a) := by
  intro α hα
  rw [coeff_formalPderiv]
  have hlt : vWeight vFull (α + Finsupp.single a 1) < M := by
    have hadd : vWeight vFull (α + Finsupp.single a 1) = vWeight vFull α + vFull a := by
      unfold vWeight
      simp only [Finsupp.coe_add, Pi.add_apply, Nat.cast_add, mul_add, Finset.sum_add_distrib]
      congr 1
      rw [Finset.sum_eq_single a]
      · simp
      · intro b _ hba; simp [Finsupp.single_eq_of_ne hba]
      · intro ha; exact absurd (Finset.mem_univ a) ha
    linarith
  rw [hF _ hlt, mul_zero]

lemma formalPderiv_succ_embedT0 (i : Fin m) (f : PowerSeries ℂ) :
    formalPderiv i.succ (embedT0 m f) = 0 := by
  ext α
  rw [coeff_formalPderiv, map_zero]
  have h0 : MvPowerSeries.coeff (α + Finsupp.single i.succ 1) (embedT0 m f) = 0 := by
    change embedT0Fun m f (α + Finsupp.single i.succ 1) = 0
    dsimp only [embedT0Fun]
    rw [ite_eq_right_iff.mpr]
    intro hall
    have := hall i
    simp at this
  rw [h0, mul_zero]

lemma formalPderiv_zero_embedT0 (f : PowerSeries ℂ) :
    formalPderiv (0 : Fin (m + 1)) (embedT0 m f) =
      embedT0 m (PowerSeries.mk fun n => ((n + 1 : ℕ) : ℂ) * PowerSeries.coeff (n + 1) f) := by
  ext α
  rw [coeff_formalPderiv]
  change ((α 0 + 1 : ℕ) : ℂ) * embedT0Fun m f (α + Finsupp.single (0 : Fin (m + 1)) 1) =
    embedT0Fun m (PowerSeries.mk fun n => ((n + 1 : ℕ) : ℂ) * PowerSeries.coeff (n + 1) f) α
  dsimp only [embedT0Fun]
  have hiff : (∀ i : Fin m, ((α + Finsupp.single (0 : Fin (m + 1)) 1 : Fin (m + 1) →₀ ℕ)) i.succ = 0) ↔
      (∀ i : Fin m, α i.succ = 0) := by
    constructor <;> intro h i
    · have hi := h i
      rw [Finsupp.add_apply, Finsupp.single_eq_of_ne (Fin.succ_ne_zero i), add_zero] at hi
      exact hi
    · rw [Finsupp.add_apply, Finsupp.single_eq_of_ne (Fin.succ_ne_zero i), add_zero]
      exact h i
  by_cases hall : ∀ i : Fin m, α i.succ = 0
  · simp [hiff.mpr hall, hall]
  · simp [hall]

/-- `formalExpand` intertwines `frameDPos i = pderiv i` with `formalPderiv i.succ`. -/
theorem formalExpand_frameDPos (P : AffinePoint ℂ A_c B_c m) (hy₀ : P.y₀ ≠ 0)
    (g : Fin m → Polynomial ℂ) (i : Fin m) (r : R_EA A_c B_c m) :
    formalExpand P hy₀ g (frameDPos i r) = formalPderiv i.succ (formalExpand P hy₀ g r) := by
  unfold frameDPos
  induction r using MvPolynomial.induction_on with
  | C u =>
    rw [MvPolynomial.pderiv_C, map_zero]
    have hW : formalExpand P hy₀ g (MvPolynomial.C u) =
        embedT0 m ((u.p.eval₂ PowerSeries.C (PowerSeries.C P.x₀ + PowerSeries.X)) +
          yPowerSeries A_c P.x₀ P.y₀ *
            (u.q.eval₂ PowerSeries.C (PowerSeries.C P.x₀ + PowerSeries.X))) := by
      simp only [formalExpand, MvPolynomial.eval₂Hom_C, formalExpandWeierstrass,
        RingHom.coe_mk, MonoidHom.coe_mk, OneHom.coe_mk, map_add, map_mul]
      have hev : ∀ q : Polynomial ℂ,
          q.eval₂ MvPowerSeries.C (MvPowerSeries.C P.x₀ + MvPowerSeries.X 0) =
            embedT0 m (q.eval₂ PowerSeries.C (PowerSeries.C P.x₀ + PowerSeries.X)) := by
        intro q
        rw [Polynomial.hom_eval₂]
        have hc : (embedT0 m).comp PowerSeries.C = MvPowerSeries.C := by ext c; simp
        rw [hc, map_add, embedT0_C, embedT0_X]
      rw [hev, hev]
    rw [hW, formalPderiv_succ_embedT0]
  | add p q hp hq =>
    rw [map_add, map_add, map_add, formalPderiv_add, hp, hq]
  | mul_X p j hp =>
    rw [Derivation.leibniz, smul_eq_mul, smul_eq_mul, map_add, map_mul, map_mul, map_mul, hp,
      formalPderiv_mul]
    have hXj : formalExpand P hy₀ g (MvPolynomial.X j) =
        MvPowerSeries.C (P.c j) + embedT0 m ((g j).eval₂ PowerSeries.C PowerSeries.X) +
          MvPowerSeries.X j.succ := by
      simp only [formalExpand, MvPolynomial.eval₂Hom_X']
      congr 1
      rw [Polynomial.hom_eval₂]
      have hc : (embedT0 m).comp PowerSeries.C = MvPowerSeries.C := by ext c; simp
      rw [hc, embedT0_X]
    have hderXj : formalPderiv i.succ (formalExpand P hy₀ g (MvPolynomial.X j)) =
        if i = j then 1 else 0 := by
      rw [hXj, formalPderiv_add, formalPderiv_add, formalPderiv_C, formalPderiv_succ_embedT0,
        formalPderiv_X, zero_add, zero_add]
      by_cases hij : i = j
      · subst hij; simp
      · have hne : i.succ ≠ j.succ := fun h => hij (Fin.succ_injective _ h)
        simp [hij, hne]
    rw [hderXj, MvPolynomial.pderiv_X]
    by_cases hij : i = j
    · subst hij; simp [add_comm, mul_comm]
    · simp [hij, Ne.symm hij, mul_comm]

private lemma deltaCoeff_C_eq (u : WeierstrassCoordRing ℂ A_c B_c) :
    deltaCoeff (MvPolynomial.C u : R_EA A_c B_c m) = MvPolynomial.C u.delta := by
  apply MvPolynomial.ext
  intro d
  unfold deltaCoeff
  rw [MvPolynomial.coeff_sum]
  by_cases hu : u = 0
  · subst hu
    have h0 : (0 : WeierstrassCoordRing ℂ A_c B_c).delta = 0 := by
      apply WeierstrassCoordRing.ext <;> simp [WeierstrassCoordRing.delta]
    simp [h0]
  · have hsupp : (MvPolynomial.C u : R_EA A_c B_c m).support = {0} := by
      ext e
      simp [MvPolynomial.mem_support_iff, MvPolynomial.coeff_C, hu, eq_comm]
    rw [hsupp, Finset.sum_singleton, MvPolynomial.coeff_monomial, MvPolynomial.coeff_C]
    simp

private lemma deltaCoeff_X_eq (i : Fin m) :
    deltaCoeff (MvPolynomial.X i : R_EA A_c B_c m) = 0 := by
  apply MvPolynomial.ext
  intro d
  unfold deltaCoeff
  rw [MvPolynomial.coeff_sum]
  change _ = 0
  apply Finset.sum_eq_zero
  intro e he
  have heq : e = Finsupp.single i 1 := by
    have h1 := MvPolynomial.mem_support_iff.mp he
    by_contra hne
    apply h1
    rw [MvPolynomial.coeff_X, ite_eq_right (Ne.symm hne)]
  subst heq
  rw [MvPolynomial.coeff_X, ite_eq_left rfl]
  have h1 : (1 : WeierstrassCoordRing ℂ A_c B_c).delta = 0 := by
    apply WeierstrassCoordRing.ext <;> simp [WeierstrassCoordRing.delta]
  rw [h1, MvPolynomial.monomial_zero]; simp

private lemma frameD0_add (P Q : R_EA A_c B_c m) : frameD0 (P + Q) = frameD0 P + frameD0 Q :=
  frameD_add 0 P Q

private lemma frameD0_mul (P Q : R_EA A_c B_c m) :
    frameD0 (P * Q) = frameD0 P * Q + P * frameD0 Q :=
  frameD_mul 0 P Q

/-- `formalExpand` intertwines `frameD0` with
`(2 * yS) * ∂/∂X_0 + ∑ i, (1 - 2 * yS * g_i'(X_0)) * ∂/∂X_{i+1}`. -/
theorem formalExpand_frameD0 (P : AffinePoint ℂ A_c B_c m) (hy₀ : P.y₀ ≠ 0)
    (g : Fin m → Polynomial ℂ) (r : R_EA A_c B_c m) :
    let yS : MvPowerSeries (Fin (m + 1)) ℂ := embedT0 m (yPowerSeries A_c P.x₀ P.y₀)
    formalExpand P hy₀ g (frameD0 r) =
      (2 * yS) * formalPderiv 0 (formalExpand P hy₀ g r) +
        ∑ i : Fin m,
          (1 - 2 * yS * embedT0 m ((g i).derivative.eval₂ PowerSeries.C PowerSeries.X)) *
            formalPderiv i.succ (formalExpand P hy₀ g r) := by
  intro yS
  let D_form : MvPowerSeries (Fin (m + 1)) ℂ → MvPowerSeries (Fin (m + 1)) ℂ := fun F =>
    (2 * yS) * formalPderiv 0 F +
      ∑ i : Fin m,
        (1 - 2 * yS * embedT0 m ((g i).derivative.eval₂ PowerSeries.C PowerSeries.X)) *
          formalPderiv i.succ F
  change formalExpand P hy₀ g (frameD0 r) = D_form (formalExpand P hy₀ g r)
  have hD_add : ∀ F G, D_form (F + G) = D_form F + D_form G := fun F G => by
    dsimp only [D_form]
    simp only [formalPderiv_add, mul_add, Finset.sum_add_distrib]
    abel
  have hD_mul : ∀ F G, D_form (F * G) = D_form F * G + F * D_form G := fun F G => by
    dsimp only [D_form]
    simp only [formalPderiv_mul, mul_add, add_mul, Finset.sum_mul, Finset.mul_sum, Finset.sum_add_distrib]
    have h1 : ∑ i : Fin m,
        (1 - 2 * yS * embedT0 m ((g i).derivative.eval₂ PowerSeries.C PowerSeries.X)) *
          (formalPderiv i.succ F * G) =
        ∑ i : Fin m,
          (1 - 2 * yS * embedT0 m ((g i).derivative.eval₂ PowerSeries.C PowerSeries.X)) *
            formalPderiv i.succ F * G :=
      Finset.sum_congr rfl fun i _ => by ring
    have h2 : ∑ i : Fin m,
        (1 - 2 * yS * embedT0 m ((g i).derivative.eval₂ PowerSeries.C PowerSeries.X)) *
          (F * formalPderiv i.succ G) =
        ∑ i : Fin m,
          F * ((1 - 2 * yS * embedT0 m ((g i).derivative.eval₂ PowerSeries.C PowerSeries.X)) *
            formalPderiv i.succ G) :=
      Finset.sum_congr rfl fun i _ => by ring
    rw [h1, h2]
    ring
  have hD_C : ∀ c : ℂ, D_form (MvPowerSeries.C c) = 0 := fun c => by
    simp [D_form, formalPderiv_C]
  have hD_yS : (2 * yS) * formalPderiv 0 yS =
      3 * (MvPowerSeries.C P.x₀ + MvPowerSeries.X 0) ^ 2 + MvPowerSeries.C A_c := by
    have hy2 : yS ^ 2 = (MvPowerSeries.C P.x₀ + MvPowerSeries.X 0) ^ 3 +
        MvPowerSeries.C A_c * (MvPowerSeries.C P.x₀ + MvPowerSeries.X 0) + MvPowerSeries.C B_c := by
      dsimp only [yS]
      rw [← map_pow, yPowerSeries_sq A_c B_c P.x₀ P.y₀ P.onCurve hy₀]
      simp [map_add, map_mul, map_pow, embedT0_C, embedT0_X]
    have hd := congrArg (formalPderiv (0 : Fin (m + 1))) hy2
    rw [formalPderiv_pow, formalPderiv_add, formalPderiv_add, formalPderiv_pow,
      formalPderiv_mul, formalPderiv_C, formalPderiv_C, zero_mul, zero_add, add_zero,
      formalPderiv_add, formalPderiv_C, formalPderiv_X, ite_eq_left_iff.mpr (fun h => absurd rfl h),
      zero_add, mul_one] at hd
    simpa [pow_one] using hd
  have hD_poly_X0 : ∀ q : Polynomial ℂ,
      formalPderiv (0 : Fin (m + 1)) (embedT0 m (q.eval₂ PowerSeries.C PowerSeries.X)) =
        embedT0 m (q.derivative.eval₂ PowerSeries.C PowerSeries.X) := by
    intro q
    induction q using Polynomial.induction_on' with
    | add p₁ p₂ h1 h2 =>
      simp only [Polynomial.eval₂_add, map_add, formalPderiv_add, h1, h2]
    | monomial n a =>
      simp only [Polynomial.eval₂_monomial, Polynomial.derivative_monomial, map_mul, map_pow,
        embedT0_C, embedT0_X, formalPderiv_mul, formalPderiv_C, zero_mul, zero_add]
      rw [formalPderiv_pow, formalPderiv_X, ite_eq_left_iff.mpr (fun h => absurd rfl h), mul_one]
      cases n with
      | zero => simp
      | succ k =>
        simp only [Nat.add_sub_cancel, map_natCast]
        ring
  have hD_x : formalExpand P hy₀ g (frameD0 (MvPolynomial.C (WeierstrassCoordRing.xGen A_c B_c))) =
      D_form (formalExpand P hy₀ g (MvPolynomial.C (WeierstrassCoordRing.xGen A_c B_c))) := by
    have h2eq : (2 : WeierstrassCoordRing ℂ A_c B_c) = WeierstrassCoordRing.ofBase A_c B_c 2 :=
      (map_ofNat (WeierstrassCoordRing.ofBase A_c B_c) 2).symm
    have hfx : frameD0 (MvPolynomial.C (WeierstrassCoordRing.xGen A_c B_c) : R_EA A_c B_c m) =
        MvPolynomial.C (2 * WeierstrassCoordRing.yGen A_c B_c) := by
      unfold frameD0
      simp only [MvPolynomial.pderiv_C, Finset.sum_const_zero, add_zero, deltaCoeff_C_eq]
      apply congrArg MvPolynomial.C
      rw [h2eq]
      apply WeierstrassCoordRing.ext
      · simp [WeierstrassCoordRing.delta_p, WeierstrassCoordRing.xGen,
          WeierstrassCoordRing.yGen, WeierstrassCoordRing.ofBase]
      · simp [WeierstrassCoordRing.delta_q, WeierstrassCoordRing.xGen,
          WeierstrassCoordRing.yGen, WeierstrassCoordRing.ofBase]
        exact (map_ofNat Polynomial.C 2).symm
    rw [hfx, map_mul, map_mul]
    have h2 : formalExpand P hy₀ g (MvPolynomial.C (2 : WeierstrassCoordRing ℂ A_c B_c)) = 2 := by
      rw [h2eq, formalExpand_C_ofBase]
      exact map_ofNat MvPowerSeries.C 2
    rw [h2]
    have hy_fe : formalExpand P hy₀ g (MvPolynomial.C (WeierstrassCoordRing.yGen A_c B_c)) = yS := by
      simp [formalExpand, formalExpandWeierstrass_yGen, yS]
    rw [hy_fe]
    have hx_fe : formalExpand P hy₀ g (MvPolynomial.C (WeierstrassCoordRing.xGen A_c B_c)) =
        MvPowerSeries.C P.x₀ + MvPowerSeries.X 0 := by
      simp [formalExpand, formalExpandWeierstrass_xGen]
    rw [hx_fe]
    dsimp only [D_form]
    simp only [formalPderiv_add, formalPderiv_C, formalPderiv_X, zero_add]
    have hsum0 : ∑ i : Fin m,
        (1 - 2 * yS * embedT0 m ((g i).derivative.eval₂ PowerSeries.C PowerSeries.X)) *
          (if i.succ = (0 : Fin (m + 1)) then (1 : MvPowerSeries (Fin (m + 1)) ℂ) else 0) = 0 := by
      refine Finset.sum_eq_zero fun i _ => by simp [Fin.succ_ne_zero i]
    rw [hsum0, add_zero]
    simp
  have hD_y : formalExpand P hy₀ g (frameD0 (MvPolynomial.C (WeierstrassCoordRing.yGen A_c B_c))) =
      D_form (formalExpand P hy₀ g (MvPolynomial.C (WeierstrassCoordRing.yGen A_c B_c))) := by
    have h3eq : (3 : WeierstrassCoordRing ℂ A_c B_c) = WeierstrassCoordRing.ofBase A_c B_c 3 :=
      (map_ofNat (WeierstrassCoordRing.ofBase A_c B_c) 3).symm
    have hfy : frameD0 (MvPolynomial.C (WeierstrassCoordRing.yGen A_c B_c) : R_EA A_c B_c m) =
        MvPolynomial.C (3 * (WeierstrassCoordRing.xGen A_c B_c) ^ 2 +
          WeierstrassCoordRing.ofBase A_c B_c A_c) := by
      unfold frameD0
      simp only [MvPolynomial.pderiv_C, Finset.sum_const_zero, add_zero, deltaCoeff_C_eq]
      apply congrArg MvPolynomial.C
      rw [h3eq]
      have hx2 : (WeierstrassCoordRing.xGen A_c B_c : WeierstrassCoordRing ℂ A_c B_c) ^ 2 =
          ⟨Polynomial.X ^ 2, 0⟩ := by
        rw [pow_two]; apply WeierstrassCoordRing.ext <;> simp [WeierstrassCoordRing.xGen, pow_two]
      rw [hx2]
      apply WeierstrassCoordRing.ext
      · simp [WeierstrassCoordRing.delta_p, WeierstrassCoordRing.yGen,
          WeierstrassCoordRing.ofBase, weierstrassCubicDeriv]
      · simp [WeierstrassCoordRing.delta_q, WeierstrassCoordRing.yGen,
          WeierstrassCoordRing.ofBase]
    rw [hfy]
    have hy_fe : formalExpand P hy₀ g (MvPolynomial.C (WeierstrassCoordRing.yGen A_c B_c)) = yS := by
      simp [formalExpand, formalExpandWeierstrass_yGen, yS]
    rw [hy_fe]
    dsimp only [D_form]
    have hsum0 : ∑ i : Fin m,
        (1 - 2 * yS * embedT0 m ((g i).derivative.eval₂ PowerSeries.C PowerSeries.X)) *
          formalPderiv i.succ yS = 0 := by
      refine Finset.sum_eq_zero fun i _ => by rw [formalPderiv_succ_embedT0, mul_zero]
    rw [hsum0, add_zero, hD_yS]
    have h3 : formalExpandWeierstrass (A := A_c) (B := B_c) m P.x₀ P.y₀ P.onCurve hy₀ 3 = 3 := map_ofNat _ 3
    simp [formalExpand, map_add, map_mul, map_pow, formalExpandWeierstrass_xGen,
      formalExpandWeierstrass_ofBase, h3]
  have hD_X : ∀ i : Fin m,
      formalExpand P hy₀ g (frameD0 (MvPolynomial.X i)) =
        D_form (formalExpand P hy₀ g (MvPolynomial.X i)) := by
    intro i
    have hfXi : frameD0 (MvPolynomial.X i : R_EA A_c B_c m) = 1 := by
      unfold frameD0
      rw [deltaCoeff_X_eq, zero_add]
      rw [Finset.sum_eq_single i]
      · simp [MvPolynomial.pderiv_X]
      · intro j _ hji; simp [MvPolynomial.pderiv_X, Ne.symm hji]
      · intro hi; exact absurd (Finset.mem_univ i) hi
    rw [hfXi, map_one]
    have hXi_fe : formalExpand P hy₀ g (MvPolynomial.X i) =
        MvPowerSeries.C (P.c i) + embedT0 m ((g i).eval₂ PowerSeries.C PowerSeries.X) +
          MvPowerSeries.X i.succ := by
      simp only [formalExpand, MvPolynomial.eval₂Hom_X']
      congr 1
      rw [Polynomial.hom_eval₂]
      have hc : (embedT0 m).comp PowerSeries.C = MvPowerSeries.C := by ext c; simp
      rw [hc, embedT0_X]
    rw [hXi_fe]
    dsimp only [D_form]
    rw [formalPderiv_add, formalPderiv_add, formalPderiv_C, hD_poly_X0 (g i), formalPderiv_X,
      ite_eq_right_iff.mpr (fun h => absurd h.symm (Fin.succ_ne_zero i)), zero_add, add_zero]
    have hsum : ∑ j : Fin m,
        (1 - 2 * yS * embedT0 m ((g j).derivative.eval₂ PowerSeries.C PowerSeries.X)) *
          formalPderiv j.succ
            (MvPowerSeries.C (P.c i) + embedT0 m ((g i).eval₂ PowerSeries.C PowerSeries.X) +
              MvPowerSeries.X i.succ) =
        1 - 2 * yS * embedT0 m ((g i).derivative.eval₂ PowerSeries.C PowerSeries.X) := by
      rw [Finset.sum_eq_single i]
      · rw [formalPderiv_add, formalPderiv_add, formalPderiv_C, formalPderiv_succ_embedT0,
          formalPderiv_X, ite_eq_left_iff.mpr (fun h => absurd rfl h), zero_add, zero_add, mul_one]
      · intro j _ hji
        rw [formalPderiv_add, formalPderiv_add, formalPderiv_C, formalPderiv_succ_embedT0,
          formalPderiv_X, ite_eq_right (fun h => hji (Fin.succ_injective _ h)), zero_add, zero_add, mul_zero]
      · intro hi; exact absurd (Finset.mem_univ i) hi
    rw [hsum]
    ring
  have hD_W : ∀ u : WeierstrassCoordRing ℂ A_c B_c,
      formalExpand P hy₀ g (frameD0 (MvPolynomial.C u)) =
        D_form (formalExpand P hy₀ g (MvPolynomial.C u)) := by
    intro u
    have hpoly : ∀ q : Polynomial ℂ,
        formalExpand P hy₀ g (frameD0 (MvPolynomial.C (⟨q, 0⟩ : WeierstrassCoordRing ℂ A_c B_c))) =
          D_form (formalExpand P hy₀ g (MvPolynomial.C (⟨q, 0⟩ : WeierstrassCoordRing ℂ A_c B_c))) := by
      intro q
      induction q using Polynomial.induction_on' with
      | add p₁ p₂ h1 h2 =>
        have hadd : (⟨p₁ + p₂, 0⟩ : WeierstrassCoordRing ℂ A_c B_c) = ⟨p₁, 0⟩ + ⟨p₂, 0⟩ := by
          apply WeierstrassCoordRing.ext <;> simp
        rw [hadd, map_add, frameD0_add, map_add, map_add, hD_add, h1, h2]
      | monomial n a =>
        have hpow : ∀ k : ℕ, (WeierstrassCoordRing.xGen A_c B_c : WeierstrassCoordRing ℂ A_c B_c) ^ k =
            ⟨Polynomial.X ^ k, 0⟩ := by
          intro k; induction k with
          | zero => apply WeierstrassCoordRing.ext <;> simp
          | succ k ih => rw [pow_succ, ih]; apply WeierstrassCoordRing.ext <;> simp [WeierstrassCoordRing.xGen, pow_succ]
        have hmon : (⟨Polynomial.monomial n a, 0⟩ : WeierstrassCoordRing ℂ A_c B_c) =
            WeierstrassCoordRing.ofBase A_c B_c a * (WeierstrassCoordRing.xGen A_c B_c) ^ n := by
          rw [hpow n]
          apply WeierstrassCoordRing.ext
          · change Polynomial.monomial n a = Polynomial.C a * Polynomial.X ^ n + _
            simp [Polynomial.C_mul_X_pow_eq_monomial]
          · change (0 : Polynomial ℂ) = Polynomial.C a * 0 + 0 * Polynomial.X ^ n; simp
        have hD_ofBase : formalExpand P hy₀ g (frameD0 (MvPolynomial.C (WeierstrassCoordRing.ofBase A_c B_c a))) =
            D_form (formalExpand P hy₀ g (MvPolynomial.C (WeierstrassCoordRing.ofBase A_c B_c a))) := by
          have hf0 : frameD0 (MvPolynomial.C (WeierstrassCoordRing.ofBase A_c B_c a) : R_EA A_c B_c m) = 0 := by
            unfold frameD0
            simp only [MvPolynomial.pderiv_C, Finset.sum_const_zero, add_zero, deltaCoeff_C_eq]
            have hd0 : (WeierstrassCoordRing.ofBase A_c B_c a).delta = 0 := by
              apply WeierstrassCoordRing.ext <;> simp [WeierstrassCoordRing.delta, WeierstrassCoordRing.ofBase]
            rw [hd0, map_zero]
          rw [hf0, map_zero, formalExpand_C_ofBase, hD_C]
        have hD_xpow : ∀ k : ℕ,
            formalExpand P hy₀ g (frameD0 ((MvPolynomial.C (WeierstrassCoordRing.xGen A_c B_c) : R_EA A_c B_c m) ^ k)) =
              D_form (formalExpand P hy₀ g ((MvPolynomial.C (WeierstrassCoordRing.xGen A_c B_c) : R_EA A_c B_c m) ^ k)) := by
          intro k; induction k with
          | zero =>
            rw [pow_zero]
            have h10 : frameD0 (1 : R_EA A_c B_c m) = 0 := by
              have h1eq : (1 : R_EA A_c B_c m) = MvPolynomial.C (WeierstrassCoordRing.ofBase A_c B_c 1) := rfl
              rw [h1eq]; unfold frameD0
              simp only [MvPolynomial.pderiv_C, Finset.sum_const_zero, add_zero, deltaCoeff_C_eq]
              have hd0 : (WeierstrassCoordRing.ofBase A_c B_c 1).delta = 0 := by
                apply WeierstrassCoordRing.ext <;> simp [WeierstrassCoordRing.delta, WeierstrassCoordRing.ofBase]
              rw [hd0, map_zero]
            rw [h10, map_zero, map_one]
            simpa using (hD_C 1).symm
          | succ k ih =>
            rw [pow_succ, frameD0_mul, map_add, map_mul, map_mul, map_mul, hD_mul, ih, hD_x]
        rw [hmon, map_mul, map_pow, frameD0_mul, map_add, map_mul, map_mul, map_mul, hD_mul,
          hD_ofBase, hD_xpow n]
    have hu : u = ⟨u.p, 0⟩ + ⟨u.q, 0⟩ * WeierstrassCoordRing.yGen A_c B_c := by
      apply WeierstrassCoordRing.ext <;> simp [WeierstrassCoordRing.yGen]
    rw [hu, map_add, map_mul, frameD0_add, frameD0_mul, map_add, map_add, map_mul, map_mul,
      map_add, map_mul, hD_add, hD_mul, hpoly u.p, hpoly u.q, hD_y]
  induction r using MvPolynomial.induction_on with
  | C u => exact hD_W u
  | add p q hp hq => rw [frameD0_add, map_add, map_add, hD_add, hp, hq]
  | mul_X p i hp => rw [frameD0_mul, map_add, map_mul, map_mul, map_mul, hD_mul, hp, hD_X i]

/-- **Frame-Derivative Weight-Drop Theorem (`formalExpand_frameIter_mem_weightGeIdeal`):**
Whenever `g i` matches the elliptic logarithm ODE `1 - 2 y(t₀) g_i'(t₀) = O(t₀^{N_g i})` with
`w i / θ ≤ v₀ * (N_g i + 1)`, if `formalExpand P hy₀ g F ∈ weightGeIdeal vFull M` then for EVERY
`γ : Fin (m + 1) → ℕ`:
`formalExpand P hy₀ g (frameIter γ F) ∈ weightGeIdeal vFull (M - jetCost vFull γ)`. -/
theorem formalExpand_frameIter_mem_weightGeIdeal
    (P : AffinePoint ℂ A_c B_c m) (hy₀ : P.y₀ ≠ 0)
    {v₀ θ : ℝ} (hv₀ : 0 < v₀) (hθ0 : 0 < θ) {w : Fin m → ℝ} (hw : ∀ i, 0 < w i)
    (g : Fin m → Polynomial ℂ)
    (hg_ode : ∀ i : Fin m, ∃ N_g : ℕ,
      w i / θ ≤ v₀ * ((N_g + 1 : ℕ) : ℝ) ∧
      ∀ j < N_g, PowerSeries.coeff j
        (1 - 2 * yPowerSeries A_c P.x₀ P.y₀ * ((g i).derivative.eval₂ PowerSeries.C PowerSeries.X)) = 0)
    {M : ℝ} {F : R_EA A_c B_c m}
    (hF : formalExpand P hy₀ g F ∈
      weightGeIdeal (Fin.cons v₀ (fun i => w i / θ))
        (Fin.cases hv₀.le (fun i => (div_pos (hw i) hθ0).le)) M)
    (γ : Fin (m + 1) → ℕ) :
    formalExpand P hy₀ g (frameIter γ F) ∈
      weightGeIdeal (Fin.cons v₀ (fun i => w i / θ))
        (Fin.cases hv₀.le (fun i => (div_pos (hw i) hθ0).le))
        (M - jetCost (Fin.cons v₀ (fun i => w i / θ)) γ) := by
  let vFull : Fin (m + 1) → ℝ := Fin.cons v₀ (fun i => w i / θ)
  let hvFull : ∀ a, 0 ≤ vFull a := Fin.cases hv₀.le (fun i => (div_pos (hw i) hθ0).le)
  have hstep : ∀ (a : Fin (m + 1)) (M' : ℝ) (r : R_EA A_c B_c m),
      formalExpand P hy₀ g r ∈ weightGeIdeal vFull hvFull M' →
      formalExpand P hy₀ g (frameD a r) ∈ weightGeIdeal vFull hvFull (M' - vFull a) := by
    intro a M' r hr
    refine Fin.cases ?_ (fun i => ?_) a
    · rw [frameD_zero, formalExpand_frameD0]
      refine Ideal.add_mem _ ?_ (Submodule.sum_mem _ fun i _ => ?_)
      · exact Ideal.mul_mem_left _ _ (formalPderiv_mem_weightGeIdeal hvFull 0 hr)
      · obtain ⟨N_g, hNg_bd, hNg_coeff⟩ := hg_ode i
        let err : PowerSeries ℂ :=
          1 - 2 * yPowerSeries A_c P.x₀ P.y₀ * ((g i).derivative.eval₂ PowerSeries.C PowerSeries.X)
        have herr_eq :
            1 - 2 * embedT0 m (yPowerSeries A_c P.x₀ P.y₀) *
              embedT0 m ((g i).derivative.eval₂ PowerSeries.C PowerSeries.X) =
            embedT0 m err := by
          simp [err, map_sub, map_mul, map_one, map_ofNat]
        rw [herr_eq]
        have herr_mem : embedT0 m err ∈ weightGeIdeal vFull hvFull (v₀ * (N_g : ℝ)) := by
          intro α hα
          change embedT0Fun m err α = 0
          dsimp only [embedT0Fun]
          split_ifs with hall
          · apply hNg_coeff (α 0)
            have hwt_eq : vWeight vFull α = v₀ * (α 0 : ℝ) := by
              unfold vWeight
              rw [Fin.sum_univ_succ]
              have hrest : ∑ j : Fin m, vFull j.succ * (α j.succ : ℝ) = 0 :=
                Finset.sum_eq_zero fun j _ => by simp [hall j]
              rw [hrest, add_zero]; rfl
            rw [hwt_eq] at hα
            have hlt : (α 0 : ℝ) < (N_g : ℝ) := by nlinarith
            exact_mod_cast hlt
          · rfl
        have hder_mem : formalPderiv i.succ (formalExpand P hy₀ g r) ∈
            weightGeIdeal vFull hvFull (M' - w i / θ) :=
          formalPderiv_mem_weightGeIdeal hvFull i.succ hr
        have hprod_mem : embedT0 m err * formalPderiv i.succ (formalExpand P hy₀ g r) ∈
            weightGeIdeal vFull hvFull (v₀ * (N_g : ℝ) + (M' - w i / θ)) :=
          weightGeIdeal_mul_le vFull hvFull _ _ (Ideal.mul_mem_mul herr_mem hder_mem)
        intro α hα
        apply hprod_mem α
        have hle : M' - vFull 0 ≤ v₀ * (N_g : ℝ) + (M' - w i / θ) := by
          have : vFull 0 = v₀ := rfl
          push_cast at hNg_bd
          linarith
        exact lt_of_lt_of_le hα hle
    · change formalExpand P hy₀ g (frameDPos i r) ∈ weightGeIdeal vFull hvFull (M' - vFull i.succ)
      rw [formalExpand_frameDPos]
      exact formalPderiv_mem_weightGeIdeal hvFull i.succ hr
  suffices h : ∀ k : ℕ, ∀ γ : Fin (m + 1) → ℕ, (∑ a : Fin (m + 1), γ a) = k →
      formalExpand P hy₀ g (frameIter γ F) ∈ weightGeIdeal vFull hvFull (M - jetCost vFull γ) by
    exact h (∑ a : Fin (m + 1), γ a) γ rfl
  intro k
  induction k with
  | zero =>
    intro γ hγ0
    have hγ : γ = 0 := by
      funext a
      exact (Finset.sum_eq_zero_iff.mp hγ0) a (Finset.mem_univ a)
    subst hγ
    have hiter0 : frameIter (0 : Fin (m + 1) → ℕ) F = F := by
      unfold frameIter pderivIter
      simp only [Pi.zero_apply, Function.iterate_zero, id_eq]
      have hfold : ∀ l : List (Fin m), l.foldr (fun _ acc => acc) F = F := by
        intro l; induction l with | nil => rfl | cons _ _ ih => exact ih
      exact hfold (List.finRange m)
    have hcost0 : jetCost vFull 0 = 0 := by simp [jetCost]
    rw [hiter0, hcost0, sub_zero]
    exact hF
  | succ k ih =>
    intro γ hγk
    have hpos : 0 < ∑ a : Fin (m + 1), γ a := by omega
    obtain ⟨a, _, ha_ne⟩ := Finset.exists_ne_zero_of_sum_ne_zero (Nat.ne_of_gt hpos)
    let γ' : Fin (m + 1) → ℕ := Function.update γ a (γ a - 1)
    have hγ_eq : Function.update γ' a (γ' a + 1) = γ := by
      funext b
      by_cases hba : b = a
      · subst hba; simp [γ']; omega
      · simp [γ', hba]
    have hsum' : ∑ b : Fin (m + 1), γ' b = k := by
      have h1 := Finset.add_sum_erase Finset.univ γ (Finset.mem_univ a)
      have h2 := Finset.add_sum_erase Finset.univ γ' (Finset.mem_univ a)
      have her : ∑ b ∈ Finset.univ.erase a, γ' b = ∑ b ∈ Finset.univ.erase a, γ b :=
        Finset.sum_congr rfl fun b hb => by simp [γ', Finset.ne_of_mem_erase hb]
      have ha' : γ' a = γ a - 1 := by simp [γ']
      omega
    have hcost_eq : jetCost vFull γ = jetCost vFull γ' + vFull a := by
      unfold jetCost
      have h1 := Finset.add_sum_erase Finset.univ (fun b => vFull b * (γ b : ℝ)) (Finset.mem_univ a)
      have h2 := Finset.add_sum_erase Finset.univ (fun b => vFull b * (γ' b : ℝ)) (Finset.mem_univ a)
      have her : ∑ b ∈ Finset.univ.erase a, vFull b * (γ' b : ℝ) =
          ∑ b ∈ Finset.univ.erase a, vFull b * (γ b : ℝ) :=
        Finset.sum_congr rfl fun b hb => by simp [γ', Finset.ne_of_mem_erase hb]
      have ha' : (γ' a : ℝ) + 1 = (γ a : ℝ) := by
        simp only [γ', Function.update_self]
        have : γ a - 1 + 1 = γ a := by omega
        exact_mod_cast this
      linear_combination -h1 + h2 - her - vFull a * ha'
    have hprev := ih γ' hsum'
    have hstep_r := hstep a (M - jetCost vFull γ') (frameIter γ' F) hprev
    rw [frameD_frameIter, hγ_eq] at hstep_r
    have hsub_eq : M - jetCost vFull γ' - vFull a = M - jetCost vFull γ := by linarith
    rwa [hsub_eq] at hstep_r

/-- Concrete formal jet evaluation map `formalJetEval` on `polarSectionSubmodule`. -/
def formalJetEval {K : ℕ} {w₀ v₀ θ σ : ℝ} (hw₀ : 0 < w₀) (hv₀ : 0 < v₀) (hθ0 : 0 < θ)
    {w : Fin m → ℝ} (hw : ∀ i, 0 < w i)
    (P_pts : Fin K → AffinePoint ℂ A_c B_c m) (hy₀ : ∀ lam, (P_pts lam).y₀ ≠ 0)
    (g_cent : Fin K → Fin m → Polynomial ℂ) (N : ℝ) :
    polarSectionSubmodule A_c B_c w₀ hw₀.le w N →ₗ[ℂ]
      (Fin K × {a // a ∈ strictWeightedSimplex (Fin.cons v₀ (fun i => w i / θ))
        (Fin.cases hv₀ (fun i => div_pos (hw i) hθ0)) ((1 + 3 * σ) * N)} → ℂ) where
  toFun F_N p :=
    MvPowerSeries.coeff (Finsupp.equivFunOnFinite.symm p.2.1)
      (formalExpand (P_pts p.1) (hy₀ p.1) (g_cent p.1) F_N.1)
  map_add' F G := by
    funext p
    change MvPowerSeries.coeff _ (formalExpand _ _ _ (F.1 + G.1)) = _
    rw [map_add, map_add]; rfl
  map_smul' c F := by
    funext p
    change MvPowerSeries.coeff _ (formalExpand _ _ _ (c • F.1)) = _
    have hsm : c • F.1 = MvPolynomial.C (WeierstrassCoordRing.ofBase A_c B_c c) * F.1 := by
      rw [Algebra.smul_def]; rfl
    rw [hsm, map_mul, formalExpand_C_ofBase, MvPowerSeries.coeff_C_mul]
    simp

/-- **Unconditional `hvan_order` Discharge (`concrete_hvan_order_unconditional`):**
Discharges the `hvan_order` hypothesis of `unconditional_concrete_curve_inequality_finset`
100% unconditionally on `S_cent = centresPlaceFinset Γ P_pts` with
`H_sum = ∑ v ∈ S_cent, localMult M gens Γ v`! -/
theorem concrete_hvan_order_unconditional
    {K : ℕ} {w₀ v₀ θ σ : ℝ} (hw₀ : 0 < w₀) (hv₀ : 0 < v₀) (hθ0 : 0 < θ)
    {w : Fin m → ℝ} (hw : ∀ i, 0 < w i) {R : ℝ} {hR : 0 < R}
    (M : ConcreteProjectiveModel A_c B_c m w₀ hw₀ w hw R hR)
    (hphi : Function.Surjective M.phi)
    (P_pts : Fin K → AffinePoint ℂ A_c B_c m) (hP_inj : Function.Injective P_pts)
    (hy₀ : ∀ lam, (P_pts lam).y₀ ≠ 0)
    (d₀ : Fin K → ℕ) (hd₀ : ∀ lam, 1 ≤ d₀ lam) (hd₀_le : ∀ lam, v₀ * (d₀ lam : ℝ) ≤ R)
    (d_aff : Fin K → Fin m → ℕ) (hd_aff : ∀ lam i, 1 ≤ d_aff lam i)
    (hd_aff_le : ∀ lam i, (w i / θ) * (d_aff lam i : ℝ) ≤ R)
    (g_cent : Fin K → Fin m → Polynomial ℂ)
    (hg_cent : ∀ lam i, (g_cent lam i).eval 0 = 0)
    (hg_ode : ∀ lam i, ∃ N_g : ℕ,
      w i / θ ≤ v₀ * ((N_g + 1 : ℕ) : ℝ) ∧
      ∀ j < N_g, PowerSeries.coeff j
        (1 - 2 * yPowerSeries A_c (P_pts lam).x₀ (P_pts lam).y₀ *
          ((g_cent lam i).derivative.eval₂ PowerSeries.C PowerSeries.X)) = 0)
    {k₀_gen : ℕ}
    (gens : Fin (M_gen + 1) → PolyRing ℂ M.N)
    (hspan : Ideal.span (Set.range gens) =
      idealTrunc (concreteCentreIdeal M P_pts d₀ d_aff g_cent 1) k₀_gen)
    (Γ : ConcreteCurveModel A_c B_c m) :
    ∀ (N : ℝ) (F_N : polarSectionSubmodule A_c B_c w₀ hw₀.le w N),
      formalJetEval (σ := σ) hw₀ hv₀ hθ0 hw P_pts hy₀ g_cent N F_N = 0 →
      ∀ (γ : Fin (m + 1) → ℕ),
        jetCost (Fin.cons v₀ (fun i => w i / θ)) γ ≤
          (σ / (1 + (1 + σ) * (w₀ / v₀))) * N →
        frameIter γ F_N.1 ∉ Γ.p →
        (1 + 3 * σ - σ / (1 + (1 + σ) * (w₀ / v₀))) * N *
            (∑ v ∈ centresPlaceFinset Γ P_pts, localMult M gens Γ v) ≤
          ∑ v ∈ centresPlaceFinset Γ P_pts,
            (zeroOrd Γ v (Γ.toFuncField (frameIter γ F_N.1)) : ℝ) := by
  apply prime_hvan_order_of_local_mult_finset Γ hw₀ hv₀ hθ0 hw
    (centresPlaceFinset Γ P_pts) (localMult M gens Γ)
    (formalJetEval (σ := σ) hw₀ hv₀ hθ0 hw P_pts hy₀ g_cent)
  intro N F_N hev γ hγ hnz v hv_mem
  obtain ⟨lam, hv_over⟩ := (mem_centresPlaceFinset Γ P_pts v).mp hv_mem
  let vFull : Fin (m + 1) → ℝ := Fin.cons v₀ (fun i => w i / θ)
  let hvFull : ∀ a, 0 ≤ vFull a := Fin.cases hv₀.le (fun i => (div_pos (hw i) hθ0).le)
  have hF_mem : formalExpand (P_pts lam) (hy₀ lam) (g_cent lam) F_N.1 ∈
      weightGeIdeal vFull hvFull ((1 + 3 * σ) * N) := by
    intro α hα
    have hmem_s : (α : Fin (m + 1) → ℕ) ∈
        strictWeightedSimplex vFull (Fin.cases hv₀ (fun i => div_pos (hw i) hθ0)) ((1 + 3 * σ) * N) :=
      (mem_strictWeightedSimplex _).mpr (by simpa [vWeight] using hα)
    have h0 := congrFun hev (lam, ⟨fun a => α a, hmem_s⟩)
    have hα_eq : Finsupp.equivFunOnFinite.symm (fun a => α a) = α := by ext a; rfl
    simpa [formalJetEval, hα_eq] using h0
  have hiter_mem := formalExpand_frameIter_mem_weightGeIdeal (P_pts lam) (hy₀ lam)
    hv₀ hθ0 hw (g_cent lam) (hg_ode lam) hF_mem γ
  have hiter_ge : formalExpand (P_pts lam) (hy₀ lam) (g_cent lam) (frameIter γ F_N.1) ∈
      weightGeIdeal vFull hvFull ((1 + 3 * σ - σ / (1 + (1 + σ) * (w₀ / v₀))) * N) := by
    intro α hα
    apply hiter_mem α
    have hle : (1 + 3 * σ - σ / (1 + (1 + σ) * (w₀ / v₀))) * N ≤
        (1 + 3 * σ) * N - jetCost vFull γ := by linarith
    exact lt_of_lt_of_le hα hle
  obtain ⟨hx_bd, hX_bd⟩ := vWeight_mul_localMult_le_orderTop hv₀ hθ0 M hphi P_pts hP_inj
    d₀ hd₀ hd₀_le d_aff hd_aff hd_aff_le g_cent hg_cent gens hspan Γ hv_over
  exact zeroOrd_ge_of_formalExpand_mem_weightGeIdeal Γ (hy₀ lam) (g_cent lam) (hg_cent lam)
    hv_over hvFull (localMult_nonneg M gens Γ v) hx_bd hX_bd hnz hiter_ge

end FormalEvalAndFrameWeightDrop

/-! ### Section 4: Non-Torsion Local Curve Inequality (`concrete_nonTorsion_curve_ineq_unconditional`) -/

section NonTorsionLocalCurveInequality

variable {A_c B_c : ℂ} {m M_gen : ℕ}

/-- **Unconditional Non-Torsion `hcoord_order` Discharge (`concrete_nonTorsion_hcoord_order_unconditional`):**
Whenever the elliptic projections `lam ↦ ((P_pts lam).x₀, (P_pts lam).y₀)` are injective, if
`IsConstOnCurve Γ` (`xCoord` is constant on `Γ`) and `0 < ∑ v ∈ S_cent, localMult M gens Γ v`,
then ALL places `v ∈ S_cent` lie over a single centre `P_pts lam₀` and `xShift (P_pts lam₀) ∈ Γ.p`,
so `coordShift (P_pts lam₀) (g_cent lam₀) l = X l - C (ofBase ((P_pts lam₀).c l))` in `Γ.FuncField`,
discharging `hcoord_order` 100% unconditionally! -/
theorem concrete_nonTorsion_hcoord_order_unconditional
    {K : ℕ} {w₀ v₀ θ : ℝ} {hw₀ : 0 < w₀} (hv₀ : 0 < v₀) (hθ0 : 0 < θ)
    {w : Fin m → ℝ} {hw : ∀ i, 0 < w i} {R : ℝ} {hR : 0 < R}
    (M : ConcreteProjectiveModel A_c B_c m w₀ hw₀ w hw R hR)
    (hphi : Function.Surjective M.phi)
    (P_pts : Fin K → AffinePoint ℂ A_c B_c m)
    (hP_ell_inj : Function.Injective fun lam : Fin K => ((P_pts lam).x₀, (P_pts lam).y₀))
    (d₀ : Fin K → ℕ) (hd₀ : ∀ lam, 1 ≤ d₀ lam) (hd₀_le : ∀ lam, v₀ * (d₀ lam : ℝ) ≤ R)
    (d_aff : Fin K → Fin m → ℕ) (hd_aff : ∀ lam i, 1 ≤ d_aff lam i)
    (hd_aff_le : ∀ lam i, (w i / θ) * (d_aff lam i : ℝ) ≤ R)
    (g_cent : Fin K → Fin m → Polynomial ℂ)
    (hg_cent : ∀ lam i, (g_cent lam i).eval 0 = 0)
    {k₀_gen : ℕ}
    (gens : Fin (M_gen + 1) → PolyRing ℂ M.N)
    (hspan : Ideal.span (Set.range gens) =
      idealTrunc (concreteCentreIdeal M P_pts d₀ d_aff g_cent 1) k₀_gen)
    (Γ : ConcreteCurveModel A_c B_c m) :
    0 < ∑ v ∈ centresPlaceFinset Γ P_pts, localMult M gens Γ v →
    IsConstOnCurve Γ →
    ∀ (l : Fin m),
      (∀ c : ℂ, MvPolynomial.X l - MvPolynomial.C (WeierstrassCoordRing.ofBase A_c B_c c) ∉ Γ.p) →
      ∃ c : ℂ, (w l / θ) * (∑ v ∈ centresPlaceFinset Γ P_pts, localMult M gens Γ v) ≤
        ∑ v ∈ centresPlaceFinset Γ P_pts,
          (zeroOrd Γ v
            (Γ.toFuncField (MvPolynomial.X l - MvPolynomial.C (WeierstrassCoordRing.ofBase A_c B_c c))) : ℝ) := by
  have hP_inj : Function.Injective P_pts := fun l₁ l₂ h => hP_ell_inj (by dsimp only; rw [h])
  intro hH_pos hx_const l hl_not
  have hS_ne : (centresPlaceFinset Γ P_pts).Nonempty := by
    by_contra hemp
    rw [Finset.not_nonempty_iff_eq_empty] at hemp
    rw [hemp, Finset.sum_empty] at hH_pos
    exact lt_irrefl _ hH_pos
  obtain ⟨v₀_pl, hv₀_mem⟩ := hS_ne
  obtain ⟨lam₀, hv₀_over⟩ := (mem_centresPlaceFinset Γ P_pts v₀_pl).mp hv₀_mem
  rcases hx_const with ⟨cx, hcx⟩
  have hy_const : ∃ cy : ℂ, Γ.yCoord = algebraMap ℂ Γ.FuncField cy := by
    have hy_int : IsIntegral ℂ Γ.yCoord := by
      refine ⟨Polynomial.X ^ 2 - Polynomial.C (cx ^ 3 + A_c * cx + B_c), ?_, ?_⟩
      · exact Polynomial.monic_X_pow_sub_C _ (by norm_num)
      · rw [Polynomial.eval₂_sub, Polynomial.eval₂_pow, Polynomial.eval₂_X, Polynomial.eval₂_C,
          Γ.weierstrass_rel, hcx]
        simp only [map_add, map_mul, map_pow, sub_self]
    exact eq_algebraMap_of_isIntegral_algClosed hy_int
  rcases hy_const with ⟨cy, hcy⟩
  have hres_const : ∀ (v : ProjPlace Γ) (lam : Fin K), LiesOverCentre Γ v (P_pts lam) →
      (P_pts lam).x₀ = cx ∧ (P_pts lam).y₀ = cy := by
    intro v lam ⟨haff, hx_v, hy_v, _⟩
    have hx_eq : placePowerSeries Γ v haff (MvPolynomial.C (WeierstrassCoordRing.xGen A_c B_c)) =
        PowerSeries.C cx := by
      apply HahnSeries.ofPowerSeries_injective (Γ := ℤ) (R := ℂ)
      rw [ofPowerSeries_placePowerSeries]
      change projEmbed Γ v Γ.xCoord = algebraMap ℂ (LaurentSeries ℂ) cx
      rw [hcx, AlgHom.commutes]
    have hy_eq : placePowerSeries Γ v haff (MvPolynomial.C (WeierstrassCoordRing.yGen A_c B_c)) =
        PowerSeries.C cy := by
      apply HahnSeries.ofPowerSeries_injective (Γ := ℤ) (R := ℂ)
      rw [ofPowerSeries_placePowerSeries]
      change projEmbed Γ v Γ.yCoord = algebraMap ℂ (LaurentSeries ℂ) cy
      rw [hcy, AlgHom.commutes]
    constructor
    · rw [← hx_v, placeResidue_apply, hx_eq]; simp
    · rw [← hy_v, placeResidue_apply, hy_eq]; simp
  obtain ⟨hx0_eq, hy0_eq⟩ := hres_const v₀_pl lam₀ hv₀_over
  have hxShift_zero : Γ.toFuncField (xShift (P_pts lam₀)) = 0 := by
    have hxs : xShift (P_pts lam₀) = MvPolynomial.C (WeierstrassCoordRing.xGen A_c B_c) -
        MvPolynomial.C (WeierstrassCoordRing.ofBase A_c B_c (P_pts lam₀).x₀) := by
      simp [xShift, map_sub]
    rw [hxs, map_sub]
    change Γ.xCoord - Γ.toFuncField (MvPolynomial.C (WeierstrassCoordRing.ofBase A_c B_c (P_pts lam₀).x₀)) = 0
    rw [hcx, hx0_eq]
    have hC : Γ.toFuncField (MvPolynomial.C (WeierstrassCoordRing.ofBase A_c B_c cx)) =
        algebraMap ℂ Γ.FuncField cx := Γ.toFuncField.commutes cx
    rw [hC, sub_self]
  have hpoly_g0 : Γ.toFuncField (polyOfXShift (P_pts lam₀) (g_cent lam₀ l)) = 0 := by
    unfold polyOfXShift
    change Γ.toFuncField.toRingHom (Polynomial.eval₂ _ _ _) = 0
    rw [Polynomial.hom_eval₂]
    have hcomp : Γ.toFuncField.toRingHom.comp (MvPolynomial.C.comp (WeierstrassCoordRing.ofBase A_c B_c)) =
        algebraMap ℂ Γ.FuncField := by
      ext c; exact Γ.toFuncField.commutes c
    have hx0' : Γ.toFuncField.toRingHom (xShift (P_pts lam₀)) = 0 := hxShift_zero
    rw [hcomp, hx0', Polynomial.eval₂_at_zero, Polynomial.coeff_zero_eq_eval_zero, hg_cent lam₀ l, map_zero]
  have hcoord_eq : Γ.toFuncField (coordShift (P_pts lam₀) (g_cent lam₀) l) =
      Γ.toFuncField (MvPolynomial.X l - MvPolynomial.C (WeierstrassCoordRing.ofBase A_c B_c ((P_pts lam₀).c l))) := by
    unfold coordShift
    rw [map_sub, hpoly_g0, sub_zero]
  have hcoord_not : coordShift (P_pts lam₀) (g_cent lam₀) l ∉ Γ.p := by
    intro hmem
    apply hl_not ((P_pts lam₀).c l)
    have h0 : Γ.toFuncField (coordShift (P_pts lam₀) (g_cent lam₀) l) = 0 := by
      change algebraMap Γ.CoordRing Γ.FuncField (Ideal.Quotient.mk Γ.p _) = 0
      rw [Ideal.Quotient.eq_zero_iff_mem.mpr hmem, map_zero]
    rw [hcoord_eq] at h0
    have hmk : Ideal.Quotient.mk Γ.p (MvPolynomial.X l - MvPolynomial.C (WeierstrassCoordRing.ofBase A_c B_c ((P_pts lam₀).c l))) = 0 :=
      IsFractionRing.injective Γ.CoordRing Γ.FuncField (by
        change algebraMap Γ.CoordRing Γ.FuncField (Ideal.Quotient.mk Γ.p _) = algebraMap Γ.CoordRing Γ.FuncField 0
        rw [map_zero]; exact h0)
    exact Ideal.Quotient.eq_zero_iff_mem.mp hmk
  refine ⟨(P_pts lam₀).c l, ?_⟩
  rw [Finset.mul_sum]
  refine Finset.sum_le_sum fun v hv_mem => ?_
  obtain ⟨lam, hv_over⟩ := (mem_centresPlaceFinset Γ P_pts v).mp hv_mem
  obtain ⟨hx_l, hy_l⟩ := hres_const v lam hv_over
  have hlam_eq : lam = lam₀ := hP_ell_inj (Prod.ext (hx_l.trans hx0_eq.symm) (hy_l.trans hy0_eq.symm))
  rw [hlam_eq] at hv_over
  have hbd := (vWeight_mul_localMult_le_orderTop hv₀ hθ0 M hphi P_pts hP_inj
    d₀ hd₀ hd₀_le d_aff hd_aff hd_aff_le g_cent hg_cent gens hspan Γ hv_over).2 l hcoord_not
  rwa [hcoord_eq] at hbd

/-- **Unconditional Non-Torsion Local Curve Inequality (`concrete_nonTorsion_curve_ineq_unconditional`):**
For ANY `Γ : ConcreteCurveModel A_c B_c P.m`, discharges `hvan_order`, `hcoord_order`, and
`hpersist_bezout` (from `hcolength` via `prime_hpersist_bezout_of_colength_bounds`), and concludes
via `unconditional_concrete_curve_inequality_finset`:
`(1 + (nonCircularSigma P : ℝ)) * (∑ v ∈ centresPlaceFinset Γ P_pts, localMult M gens Γ v) ≤ curveWeightedDegree Γ (P.w₀ : ℝ) w`. -/
theorem concrete_nonTorsion_curve_ineq_unconditional
    {e k₀_gen M_gen : ℕ} {ν C_cheb C_tot r_E' : ℝ} {C_ε R_2 : ℕ → ℝ}
    (P : NonCircularParams e ν C_cheb C_tot r_E' C_ε R_2)
    {A_c B_c : ℂ}
    {w : Fin P.m → ℝ} (hw : ∀ i, 0 < w i)
    {R : ℝ} (hR : 0 < R)
    (M : ConcreteProjectiveModel A_c B_c P.m (P.w₀ : ℝ) (nonCircular_hw₀_pos P) w hw R hR)
    (hphi : Function.Surjective M.phi)
    (P_pts : Fin P.K → AffinePoint ℂ A_c B_c P.m)
    (hP_ell_inj : Function.Injective fun lam : Fin P.K => ((P_pts lam).x₀, (P_pts lam).y₀))
    (hy₀ : ∀ lam, (P_pts lam).y₀ ≠ 0)
    (d₀ : Fin P.K → ℕ) (hd₀ : ∀ lam, 1 ≤ d₀ lam) (hd₀_le : ∀ lam, (P.v₀ : ℝ) * (d₀ lam : ℝ) ≤ R)
    (d_aff : Fin P.K → Fin P.m → ℕ) (hd_aff : ∀ lam i, 1 ≤ d_aff lam i)
    (hd_aff_le : ∀ lam i, (w i / (P.θ : ℝ)) * (d_aff lam i : ℝ) ≤ R)
    (g_cent : Fin P.K → Fin P.m → Polynomial ℂ)
    (hg_cent : ∀ lam i, (g_cent lam i).eval 0 = 0)
    (hg_ode : ∀ lam i, ∃ N_g : ℕ,
      w i / (P.θ : ℝ) ≤ (P.v₀ : ℝ) * ((N_g + 1 : ℕ) : ℝ) ∧
      ∀ j < N_g, PowerSeries.coeff j
        (1 - 2 * yPowerSeries A_c (P_pts lam).x₀ (P_pts lam).y₀ *
          ((g_cent lam i).derivative.eval₂ PowerSeries.C PowerSeries.X)) = 0)
    (gens : Fin (M_gen + 1) → PolyRing ℂ M.N)
    (hspan : Ideal.span (Set.range gens) =
      idealTrunc (concreteCentreIdeal M P_pts d₀ d_aff g_cent 1) k₀_gen)
    {C_star : ℝ}
    (hsep : SeparatedWeights (Fin.cons (P.w₀ : ℝ) w)
      (Fin.cons (P.v₀ : ℝ) (fun i => w i / (P.θ : ℝ))) C_star)
    (Γ : ConcreteCurveModel A_c B_c P.m)
    (hcolength : ∀ (N : ℝ) (F_N : polarSectionSubmodule A_c B_c (P.w₀ : ℝ) (nonCircular_hw₀_pos P).le w N),
      0 < N → F_N ≠ 0 →
      (∀ γ : Fin (P.m + 1) → ℕ,
        jetCost (Fin.cons (P.v₀ : ℝ) (fun i => w i / (P.θ : ℝ))) γ ≤
          ((nonCircularSigma P : ℝ) /
            (1 + (1 + (nonCircularSigma P : ℝ)) * ((P.w₀ : ℝ) / (P.v₀ : ℝ)))) * N →
        frameIter γ F_N.1 ∈ Γ.p) →
      ∀ (r : Fin (P.m + 2)) (Z : Ideal (EllipticAffineRing ℂ A_c B_c P.m)),
        Z ∈ (derivChain (Ideal.span {F_N.1}) r.val).minimalPrimes →
        Z ≤ Γ.p →
        derivStep (derivChain (Ideal.span {F_N.1}) r.val) ≤ Z →
        ∀ (n : ℕ) (g : Fin n → EllipticAffineRing ℂ A_c B_c P.m),
          Ideal.span (Set.range g) = Z →
          Submodule.span Γ.FuncField (Set.range (Γ.concreteJacobian g)) ≠ ⊥ ∧
          (∀ (k : ℕ) (M_mat : Matrix (Fin k) (Fin (P.m + 1)) Γ.FuncField)
            (piv : Fin k → Fin (P.m + 1)),
            IsDescRREF M_mat piv →
            Submodule.span Γ.FuncField (Set.range M_mat) =
              Submodule.span Γ.FuncField (Set.range (Γ.concreteJacobian g)) →
            ∀ B_set : Finset (Fin (P.m + 1)), IsFrameNormalBasis M_mat B_set →
              ∃ (eB : Fin k ≃ B_set) (N' σ' ℓ₀ C dim : ℝ),
                0 < N' ∧ 0 < σ' ∧ 0 < ℓ₀ ∧
                C * ((Nat.factorial k : ℕ) : ℝ) * (ℓ₀ / σ') ^ k ≤ C_star ∧
                (σ' * N' / ℓ₀) ^ k / (((Nat.factorial k : ℕ) : ℝ) *
                  ∏ j : Fin k, (Fin.cons (P.v₀ : ℝ) (fun i => w i / (P.θ : ℝ)) : Fin (P.m + 1) → ℝ) (eB j).1) ≤ dim ∧
                dim ≤ C * (N') ^ k / ∏ j : Fin k, (Fin.cons (P.w₀ : ℝ) w : Fin (P.m + 1) → ℝ) (piv j))) :
    (1 + (nonCircularSigma P : ℝ)) *
        (∑ v ∈ centresPlaceFinset Γ P_pts, localMult M gens Γ v) ≤
      curveWeightedDegree Γ (P.w₀ : ℝ) w := by
  have hP_inj : Function.Injective P_pts := fun l₁ l₂ h => hP_ell_inj (by dsimp only; rw [h])
  exact unconditional_concrete_curve_inequality_finset P.hm_ge1 P.hK_ge1 Γ
    (nonCircular_hw₀_pos P) P.hv₀_pos P.hθ0 P.hθ1 (nonCircularSigma_pos_real P) hw
    (nonCircular_hvol P) (nonCircular_hmargin P) hsep
    (centresPlaceFinset Γ P_pts)
    (formalJetEval (σ := (nonCircularSigma P : ℝ)) (nonCircular_hw₀_pos P) P.hv₀_pos P.hθ0 hw P_pts hy₀ g_cent)
    (concrete_hvan_order_unconditional (nonCircular_hw₀_pos P) P.hv₀_pos P.hθ0 hw M hphi
      P_pts hP_inj hy₀ d₀ hd₀ hd₀_le d_aff hd_aff hd_aff_le g_cent hg_cent hg_ode gens hspan Γ)
    (prime_hpersist_bezout_of_colength_bounds Γ (nonCircular_hw₀_pos P) P.hv₀_pos P.hθ0 hw hcolength)
    (concrete_nonTorsion_hcoord_order_unconditional P.hv₀_pos P.hθ0 M hphi
      P_pts hP_ell_inj d₀ hd₀ hd₀_le d_aff hd_aff hd_aff_le g_cent hg_cent gens hspan Γ)

end NonTorsionLocalCurveInequality

/-! ### Section 5: Origin-Period Local Curve Inequality (`concrete_originPeriod_curve_ineq_unconditional`) -/

section OriginPeriodLocalCurveInequality

variable {A_c B_c : ℂ} {m M_gen : ℕ}

/-- Helper: `xShift P ∈ InPolarSectionSpace w₀ w (2 * w₀)` for any `w₀ > 0`. -/
lemma inPolarSectionSpace_xShift {w₀ : ℝ} (hw₀ : 0 < w₀) (w : Fin m → ℝ)
    (P : AffinePoint ℂ A_c B_c m) :
    InPolarSectionSpace w₀ w (2 * w₀) (xShift P) := by
  intro d hd
  have hd0 : d = 0 := by
    by_contra hne
    apply hd
    change (MvPolynomial.C (WeierstrassCoordRing.xGen A_c B_c - WeierstrassCoordRing.ofBase A_c B_c P.x₀) :
      R_EA A_c B_c m).coeff d = 0
    rw [MvPolynomial.coeff_C, ite_eq_right (Ne.symm hne)]
  subst hd0
  simp only [Finsupp.coe_zero, Pi.zero_apply, Nat.cast_zero, mul_zero, Finset.sum_const_zero, add_zero]
  have hwt : WeierstrassCoordRing.polarWeight ((xShift P).coeff 0) ≤ 2 := by
    have hc : (xShift P).coeff 0 =
        WeierstrassCoordRing.xGen A_c B_c - WeierstrassCoordRing.ofBase A_c B_c P.x₀ := by
      simp [xShift]
    rw [hc]
    unfold WeierstrassCoordRing.polarWeight
    have hp : (WeierstrassCoordRing.xGen A_c B_c - WeierstrassCoordRing.ofBase A_c B_c P.x₀).p =
        Polynomial.X - Polynomial.C P.x₀ := rfl
    have hq : (WeierstrassCoordRing.xGen A_c B_c - WeierstrassCoordRing.ofBase A_c B_c P.x₀).q = 0 := by
      change (0 : Polynomial ℂ) - 0 = 0; simp
    rw [hp, hq, ite_eq_left_iff.mpr (fun h => absurd rfl h), max_eq_left (Nat.zero_le _)]
    have hdeg : (Polynomial.X - Polynomial.C P.x₀ : Polynomial ℂ).natDegree = 1 :=
      Polynomial.natDegree_X_sub_C P.x₀
    omega
  have hwtR : (WeierstrassCoordRing.polarWeight ((xShift P).coeff 0) : ℝ) ≤ 2 := by exact_mod_cast hwt
  nlinarith

/-- Helper: `X l - C (ofBase c) ∈ InPolarSectionSpace w₀ w (w l)`. -/
lemma inPolarSectionSpace_X_sub_const_local {w₀ : ℝ} (_hw₀ : 0 ≤ w₀) {w : Fin m → ℝ}
    (hw : ∀ i, 0 < w i) (l : Fin m) (c : ℂ) :
    InPolarSectionSpace w₀ w (w l)
      (MvPolynomial.X l - MvPolynomial.C (WeierstrassCoordRing.ofBase A_c B_c c) :
        EllipticAffineRing ℂ A_c B_c m) := by
  intro d hd
  by_cases hd0 : d = 0
  · subst hd0
    have hwt0 : WeierstrassCoordRing.polarWeight
        ((MvPolynomial.X l - MvPolynomial.C (WeierstrassCoordRing.ofBase A_c B_c c) :
          EllipticAffineRing ℂ A_c B_c m).coeff 0) = 0 := by
      have hc : (MvPolynomial.X l - MvPolynomial.C (WeierstrassCoordRing.ofBase A_c B_c c) :
          EllipticAffineRing ℂ A_c B_c m).coeff 0 = -(WeierstrassCoordRing.ofBase A_c B_c c) := by
        rw [MvPolynomial.coeff_sub, MvPolynomial.coeff_X, MvPolynomial.coeff_C]
        have hne : Finsupp.single l 1 ≠ (0 : Fin m →₀ ℕ) := by
          intro h; have := congrArg (fun f : Fin m →₀ ℕ => f l) h; simp at this
        simp [hne]
      rw [hc]
      unfold WeierstrassCoordRing.polarWeight
      have hp : (-(WeierstrassCoordRing.ofBase A_c B_c c)).p = -Polynomial.C c := rfl
      have hq : (-(WeierstrassCoordRing.ofBase A_c B_c c)).q = 0 := by change -(0 : Polynomial ℂ) = 0; simp
      rw [hp, hq, ite_eq_left_iff.mpr (fun h => absurd rfl h), max_eq_left (Nat.zero_le _)]
      have hdeg : (-Polynomial.C c : Polynomial ℂ).natDegree = 0 := by
        rw [← map_neg, Polynomial.natDegree_C]
      omega
    rw [hwt0]; simp [(hw l).le]
  · have hdl : d = Finsupp.single l 1 := by
      by_contra hne
      apply hd
      rw [MvPolynomial.coeff_sub, MvPolynomial.coeff_X, MvPolynomial.coeff_C,
        ite_eq_right (Ne.symm hne), ite_eq_right (Ne.symm hd0), sub_zero]
    subst hdl
    have hwt1 : WeierstrassCoordRing.polarWeight
        ((MvPolynomial.X l - MvPolynomial.C (WeierstrassCoordRing.ofBase A_c B_c c) :
          EllipticAffineRing ℂ A_c B_c m).coeff (Finsupp.single l 1)) = 0 := by
      have hc : (MvPolynomial.X l - MvPolynomial.C (WeierstrassCoordRing.ofBase A_c B_c c) :
          EllipticAffineRing ℂ A_c B_c m).coeff (Finsupp.single l 1) = 1 := by
        rw [MvPolynomial.coeff_sub, MvPolynomial.coeff_X, MvPolynomial.coeff_C,
          ite_eq_left rfl, ite_eq_right (Ne.symm hd0), sub_zero]
      rw [hc]
      unfold WeierstrassCoordRing.polarWeight
      have hp : (1 : WeierstrassCoordRing ℂ A_c B_c).p = 1 := rfl
      have hq : (1 : WeierstrassCoordRing ℂ A_c B_c).q = 0 := rfl
      rw [hp, hq, ite_eq_left_iff.mpr (fun h => absurd rfl h), max_eq_left (Nat.zero_le _)]
      simp
    rw [hwt1, Nat.cast_zero, mul_zero, zero_add, Finset.sum_eq_single l]
    · simp
    · intro i _ hil; simp [Finsupp.single_eq_of_ne hil]
    · intro hl; exact absurd (Finset.mem_univ l) hl

/-- Helper: if `q ∈ Polynomial ℂ` has `q.eval 0 = 0` and `q.coeff 1 ≠ 0`, then at a place `v`
lying over `P` with `xShift P ∉ Γ.p`, `polyOfXShift P q ∉ Γ.p` and
`zeroOrd Γ v (polyOfXShift P q) = zeroOrd Γ v (xShift P)`. -/
lemma zeroOrd_polyOfXShift_eq_of_coeff_one_ne_zero
    (Γ : ConcreteCurveModel A_c B_c m)
    {v : ProjPlace Γ} {P : AffinePoint ℂ A_c B_c m}
    (hv_over : LiesOverCentre Γ v P)
    {q : Polynomial ℂ} (hq0 : q.eval 0 = 0) (hq1 : q.coeff 1 ≠ 0)
    (hx_not : xShift P ∉ Γ.p) :
    polyOfXShift P q ∉ Γ.p ∧
    zeroOrd Γ v (Γ.toFuncField (polyOfXShift P q)) = zeroOrd Γ v (Γ.toFuncField (xShift P)) := by
  rcases hv_over with ⟨haff, hx, hy, hX⟩
  have hq_div : q = Polynomial.X * q.divX := by
    have h := Polynomial.X_mul_divX_add q
    have hc0 : q.coeff 0 = 0 := by rwa [Polynomial.coeff_zero_eq_eval_zero]
    rw [hc0, map_zero, add_zero] at h
    exact h.symm
  have hqdiv_c0 : q.divX.eval 0 = q.coeff 1 := by
    rw [← Polynomial.coeff_zero_eq_eval_zero, Polynomial.coeff_divX]
  have hpoly_fac : polyOfXShift P q = xShift P * polyOfXShift P q.divX := by
    conv_lhs => rw [hq_div]
    simp [polyOfXShift, Polynomial.eval₂_mul]
  have hres_div : placeResidue Γ v haff (polyOfXShift P q.divX) = q.coeff 1 := by
    rw [placeResidue_eq_evalPoint Γ haff hx hy hX, evalPoint_polyOfXShift, hqdiv_c0]
  have hdiv_not : polyOfXShift P q.divX ∉ Γ.p := by
    intro hmem
    have h0 : Γ.toFuncField (polyOfXShift P q.divX) = 0 := by
      change algebraMap Γ.CoordRing Γ.FuncField (Ideal.Quotient.mk Γ.p _) = 0
      rw [Ideal.Quotient.eq_zero_iff_mem.mpr hmem, map_zero]
    have hres0 : placeResidue Γ v haff (polyOfXShift P q.divX) = 0 := by
      rw [placeResidue_apply, ← PowerSeries.coeff_zero_eq_constantCoeff, coeff_placePowerSeries, h0, map_zero]
      simp
    exact hq1 (hres_div.symm.trans hres0)
  have hq_not : polyOfXShift P q ∉ Γ.p := by
    rw [hpoly_fac]
    exact fun h => (Γ.hp_prime.mem_or_mem h).elim hx_not hdiv_not
  refine ⟨hq_not, ?_⟩
  have hne_x : Γ.toFuncField (xShift P) ≠ 0 := by
    intro h0; apply hx_not
    have hmk : Ideal.Quotient.mk Γ.p (xShift P) = 0 :=
      IsFractionRing.injective Γ.CoordRing Γ.FuncField (by
        change algebraMap Γ.CoordRing Γ.FuncField (Ideal.Quotient.mk Γ.p _) = algebraMap Γ.CoordRing Γ.FuncField 0
        rw [map_zero]; exact h0)
    exact Ideal.Quotient.eq_zero_iff_mem.mp hmk
  have hne_d : Γ.toFuncField (polyOfXShift P q.divX) ≠ 0 := by
    intro h0; apply hdiv_not
    have hmk : Ideal.Quotient.mk Γ.p (polyOfXShift P q.divX) = 0 :=
      IsFractionRing.injective Γ.CoordRing Γ.FuncField (by
        change algebraMap Γ.CoordRing Γ.FuncField (Ideal.Quotient.mk Γ.p _) = algebraMap Γ.CoordRing Γ.FuncField 0
        rw [map_zero]; exact h0)
    exact Ideal.Quotient.eq_zero_iff_mem.mp hmk
  have hne_q : Γ.toFuncField (polyOfXShift P q) ≠ 0 := by
    rw [hpoly_fac, map_mul]; exact mul_ne_zero hne_x hne_d
  have hord_d0 : (projEmbed Γ v (Γ.toFuncField (polyOfXShift P q.divX))).orderTop = (0 : WithTop ℤ) := by
    apply le_antisymm
    · apply HahnSeries.orderTop_le_of_coeff_ne_zero
      change (projEmbed Γ v (Γ.toFuncField (polyOfXShift P q.divX))).coeff ((0 : ℕ) : ℤ) ≠ 0
      rw [← coeff_placePowerSeries Γ v haff _ 0, PowerSeries.coeff_zero_eq_constantCoeff]
      change placeResidue Γ v haff (polyOfXShift P q.divX) ≠ 0
      rw [hres_div]; exact hq1
    · exact isAffinePlace_orderTop_nonneg Γ haff _
  have hord_eq : (projEmbed Γ v (Γ.toFuncField (polyOfXShift P q))).orderTop =
      (projEmbed Γ v (Γ.toFuncField (xShift P))).orderTop := by
    rw [hpoly_fac, map_mul, map_mul, SmoothCurveModel.orderTop_mul_eq, hord_d0, add_zero]
  rw [projEmbed_orderTop_eq_placeOrder Γ v hne_q, projEmbed_orderTop_eq_placeOrder Γ v hne_x] at hord_eq
  have hpo : placeOrder Γ v (Γ.toFuncField (polyOfXShift P q)) =
      placeOrder Γ v (Γ.toFuncField (xShift P)) := WithTop.coe_injective hord_eq
  unfold zeroOrd
  rw [hpo]

/-- **Unconditional Vertical-Fiber Inequality (`concrete_originPeriod_vertical_fiber_ineq`):**
When ALL affine coordinates `X_j` are constant on `Γ` (so `Γ = E° × {c}` is a vertical fiber),
`Γ` hits at most 1 centre `P_pts lam₀`, `xCoord` is non-constant on `Γ`, and whenever
`(g_cent lam₀ j_max).coeff 1 ≠ 0` with `wₘ ≤ w j_max`, `(P.w₀ : ℝ) ≤ w₁`, and
`2 * P.K * P.θ * w₁ ≤ wₘ`:
`(1 + (nonCircularSigma P : ℝ)) * (∑ v ∈ centresPlaceFinset Γ P_pts, localMult M gens Γ v) ≤ curveWeightedDegree Γ (P.w₀ : ℝ) w`! -/
theorem concrete_originPeriod_vertical_fiber_ineq
    {e k₀_gen M_gen : ℕ} {ν C_cheb C_tot r_E' : ℝ} {C_ε R_2 : ℕ → ℝ}
    (P : NonCircularParams e ν C_cheb C_tot r_E' C_ε R_2)
    {A_c B_c : ℂ}
    {w : Fin P.m → ℝ} (hw : ∀ i, 0 < w i)
    {w₁ wₘ : ℝ} (hw₁ : 0 < w₁) (_hwₘ : 0 < wₘ)
    (hw₀_le : (P.w₀ : ℝ) ≤ w₁)
    (hsep2 : 2 * (P.K : ℝ) * (P.θ : ℝ) * w₁ ≤ wₘ)
    (j_max : Fin P.m) (hwₘ_le : wₘ ≤ w j_max)
    {R : ℝ} (hR : 0 < R)
    (M : ConcreteProjectiveModel A_c B_c P.m (P.w₀ : ℝ) (nonCircular_hw₀_pos P) w hw R hR)
    (hphi : Function.Surjective M.phi)
    (P_pts : Fin P.K → AffinePoint ℂ A_c B_c P.m)
    (hP_aff_inj : Function.Injective fun lam : Fin P.K => (P_pts lam).c)
    (d₀ : Fin P.K → ℕ) (hd₀ : ∀ lam, 1 ≤ d₀ lam) (hd₀_le : ∀ lam, (P.v₀ : ℝ) * (d₀ lam : ℝ) ≤ R)
    (d_aff : Fin P.K → Fin P.m → ℕ) (hd_aff : ∀ lam i, 1 ≤ d_aff lam i)
    (hd_aff_le : ∀ lam i, (w i / (P.θ : ℝ)) * (d_aff lam i : ℝ) ≤ R)
    (g_cent : Fin P.K → Fin P.m → Polynomial ℂ)
    (hg_cent : ∀ lam i, (g_cent lam i).eval 0 = 0)
    (hg_c1 : ∀ lam, (g_cent lam j_max).coeff 1 ≠ 0)
    (gens : Fin (M_gen + 1) → PolyRing ℂ M.N)
    (hspan : Ideal.span (Set.range gens) =
      idealTrunc (concreteCentreIdeal M P_pts d₀ d_aff g_cent 1) k₀_gen)
    (Γ : ConcreteCurveModel A_c B_c P.m)
    (hX_const : ∀ j : Fin P.m, ∃ c : ℂ, MvPolynomial.X j - MvPolynomial.C (WeierstrassCoordRing.ofBase A_c B_c c) ∈ Γ.p) :
    (1 + (nonCircularSigma P : ℝ)) *
        (∑ v ∈ centresPlaceFinset Γ P_pts, localMult M gens Γ v) ≤
      curveWeightedDegree Γ (P.w₀ : ℝ) w := by
  have hP_inj : Function.Injective P_pts := fun l₁ l₂ h => hP_aff_inj (by dsimp only; rw [h])
  set S_cent := centresPlaceFinset Γ P_pts
  set H_sum : ℝ := ∑ v ∈ S_cent, localMult M gens Γ v
  by_cases hH : H_sum ≤ 0
  · have h1σ : 0 ≤ 1 + (nonCircularSigma P : ℝ) := by linarith [nonCircularSigma_pos_real P]
    have hmul : (1 + (nonCircularSigma P : ℝ)) * H_sum ≤ 0 := mul_nonpos_of_nonneg_of_nonpos h1σ hH
    exact hmul.trans (curveWeightedDegree_nonneg Γ (nonCircular_hw₀_pos P))
  push Not at hH
  have hS_ne : S_cent.Nonempty := by
    by_contra hemp
    rw [Finset.not_nonempty_iff_eq_empty] at hemp
    simp only [H_sum, hemp, Finset.sum_empty] at hH
    exact lt_irrefl _ hH
  obtain ⟨v₀_pl, hv₀_mem⟩ := hS_ne
  obtain ⟨lam₀, hv₀_over⟩ := (mem_centresPlaceFinset Γ P_pts v₀_pl).mp hv₀_mem
  choose c_const hc_const using hX_const
  have hx_nc : ∀ c : ℂ, Γ.xCoord ≠ algebraMap ℂ Γ.FuncField c := by
    rcases exists_coord_nonconst_on_curve Γ with h | ⟨l, hl⟩
    · exact h
    · exact absurd (hc_const l) (hl (c_const l))
  have hxShift_not : xShift (P_pts lam₀) ∉ Γ.p := by
    intro hmem
    apply hx_nc (P_pts lam₀).x₀
    have h0 : Γ.toFuncField (xShift (P_pts lam₀)) = 0 := by
      change algebraMap Γ.CoordRing Γ.FuncField (Ideal.Quotient.mk Γ.p _) = 0
      rw [Ideal.Quotient.eq_zero_iff_mem.mpr hmem, map_zero]
    have hxs : xShift (P_pts lam₀) = MvPolynomial.C (WeierstrassCoordRing.xGen A_c B_c) -
        MvPolynomial.C (WeierstrassCoordRing.ofBase A_c B_c (P_pts lam₀).x₀) := by simp [xShift, map_sub]
    rw [hxs, map_sub] at h0
    have hC : Γ.toFuncField (MvPolynomial.C (WeierstrassCoordRing.ofBase A_c B_c (P_pts lam₀).x₀)) =
        algebraMap ℂ Γ.FuncField (P_pts lam₀).x₀ := Γ.toFuncField.commutes _
    rw [hC] at h0
    exact sub_eq_zero.mp h0
  have hc_eq : ∀ (v : ProjPlace Γ) (lam : Fin P.K), LiesOverCentre Γ v (P_pts lam) →
      (P_pts lam).c = c_const := by
    intro v lam ⟨haff, hx_v, hy_v, hX_v⟩
    funext j
    have h0 : Γ.toFuncField (MvPolynomial.X j - MvPolynomial.C (WeierstrassCoordRing.ofBase A_c B_c (c_const j))) = 0 := by
      change algebraMap Γ.CoordRing Γ.FuncField (Ideal.Quotient.mk Γ.p _) = 0
      rw [Ideal.Quotient.eq_zero_iff_mem.mpr (hc_const j), map_zero]
    have hres0 : placeResidue Γ v haff
        (MvPolynomial.X j - MvPolynomial.C (WeierstrassCoordRing.ofBase A_c B_c (c_const j))) = 0 := by
      rw [placeResidue_apply, ← PowerSeries.coeff_zero_eq_constantCoeff, coeff_placePowerSeries, h0, map_zero]
      simp
    rw [placeResidue_eq_evalPoint Γ haff hx_v hy_v hX_v, map_sub, evalPoint_X, evalPoint_C_ofBase] at hres0
    exact sub_eq_zero.mp hres0
  have hlam0_c : (P_pts lam₀).c = c_const := hc_eq v₀_pl lam₀ hv₀_over
  have hcoord_eq_neg : Γ.toFuncField (coordShift (P_pts lam₀) (g_cent lam₀) j_max) =
      -(Γ.toFuncField (polyOfXShift (P_pts lam₀) (g_cent lam₀ j_max))) := by
    unfold coordShift
    rw [map_sub]
    have hX0 : Γ.toFuncField (MvPolynomial.X j_max -
        MvPolynomial.C (WeierstrassCoordRing.ofBase A_c B_c ((P_pts lam₀).c j_max))) = 0 := by
      rw [hlam0_c]
      change algebraMap Γ.CoordRing Γ.FuncField (Ideal.Quotient.mk Γ.p _) = 0
      rw [Ideal.Quotient.eq_zero_iff_mem.mpr (hc_const j_max), map_zero]
    rw [hX0, zero_sub]
  have hsum_le_x : (w j_max / (P.θ : ℝ)) * H_sum ≤
      ∑ v ∈ S_cent, (zeroOrd Γ v (Γ.toFuncField (xShift (P_pts lam₀))) : ℝ) := by
    rw [Finset.mul_sum]
    refine Finset.sum_le_sum fun v hv_mem => ?_
    obtain ⟨lam, hv_over⟩ := (mem_centresPlaceFinset Γ P_pts v).mp hv_mem
    have hlam_eq : lam = lam₀ := hP_aff_inj ((hc_eq v lam hv_over).trans hlam0_c.symm)
    rw [hlam_eq] at hv_over
    obtain ⟨hq_not, hq_ord⟩ := zeroOrd_polyOfXShift_eq_of_coeff_one_ne_zero Γ hv_over
      (hg_cent lam₀ j_max) (hg_c1 lam₀) hxShift_not
    have hcoord_not : coordShift (P_pts lam₀) (g_cent lam₀) j_max ∉ Γ.p := by
      intro hmem
      apply hq_not
      have h0 : Γ.toFuncField (coordShift (P_pts lam₀) (g_cent lam₀) j_max) = 0 := by
        change algebraMap Γ.CoordRing Γ.FuncField (Ideal.Quotient.mk Γ.p _) = 0
        rw [Ideal.Quotient.eq_zero_iff_mem.mpr hmem, map_zero]
      rw [hcoord_eq_neg, neg_eq_zero] at h0
      have hmk : Ideal.Quotient.mk Γ.p (polyOfXShift (P_pts lam₀) (g_cent lam₀ j_max)) = 0 :=
        IsFractionRing.injective Γ.CoordRing Γ.FuncField (by
          change algebraMap Γ.CoordRing Γ.FuncField (Ideal.Quotient.mk Γ.p _) = algebraMap Γ.CoordRing Γ.FuncField 0
          rw [map_zero]; exact h0)
      exact Ideal.Quotient.eq_zero_iff_mem.mp hmk
    have hbd := (vWeight_mul_localMult_le_orderTop P.hv₀_pos P.hθ0 M hphi P_pts hP_inj
      d₀ hd₀ hd₀_le d_aff hd_aff hd_aff_le g_cent hg_cent gens hspan Γ hv_over).2 j_max hcoord_not
    have hord_neg : zeroOrd Γ v (Γ.toFuncField (coordShift (P_pts lam₀) (g_cent lam₀) j_max)) =
        zeroOrd Γ v (Γ.toFuncField (polyOfXShift (P_pts lam₀) (g_cent lam₀ j_max))) := by
      rw [hcoord_eq_neg]
      set f_p := Γ.toFuncField (polyOfXShift (P_pts lam₀) (g_cent lam₀ j_max))
      by_cases hf : f_p = 0
      · rw [hf, neg_zero]
      · have h1 := projEmbed_orderTop_eq_placeOrder Γ v (neg_ne_zero.mpr hf)
        have h2 := projEmbed_orderTop_eq_placeOrder Γ v hf
        rw [map_neg, HahnSeries.orderTop_neg, h2] at h1
        have hpo := WithTop.coe_injective h1
        unfold zeroOrd; rw [hpo]
    rw [hord_neg, hq_ord] at hbd
    exact hbd
  have hzp := concrete_curve_zero_pole_ineq_finset Γ (nonCircular_hw₀_pos P) hw
    (by positivity : (0 : ℝ) ≤ 2 * (P.w₀ : ℝ)) S_cent
    (inPolarSectionSpace_xShift (nonCircular_hw₀_pos P) w (P_pts lam₀)) hxShift_not hsum_le_x
  have hsep_line := nonCircular_hsep_line P hw₁ hsep2
  have hK4 : (4 : ℝ) ≤ (P.K : ℝ) := by exact_mod_cast P.hK_ge4
  have h1σ_pos : 0 < 1 + (nonCircularSigma P : ℝ) := by linarith [nonCircularSigma_pos_real P]
  have h2w0_le : (1 + (nonCircularSigma P : ℝ)) * (2 * (P.w₀ : ℝ) * (P.θ : ℝ)) ≤ w j_max := by
    have h2 : 2 * (P.w₀ : ℝ) * (P.θ : ℝ) ≤ (P.K : ℝ) * (P.θ : ℝ) * w₁ := by
      calc 2 * (P.w₀ : ℝ) * (P.θ : ℝ)
          ≤ 2 * w₁ * (P.θ : ℝ) := mul_le_mul_of_nonneg_right
              (mul_le_mul_of_nonneg_left hw₀_le two_pos.le) P.hθ0.le
        _ ≤ (P.K : ℝ) * w₁ * (P.θ : ℝ) := mul_le_mul_of_nonneg_right
              (mul_le_mul_of_nonneg_right (by linarith) hw₁.le) P.hθ0.le
        _ = (P.K : ℝ) * (P.θ : ℝ) * w₁ := by ring
    have h1 : (1 + (nonCircularSigma P : ℝ)) * (2 * (P.w₀ : ℝ) * (P.θ : ℝ)) ≤
        (1 + (nonCircularSigma P : ℝ)) * ((P.K : ℝ) * (P.θ : ℝ) * w₁) :=
      mul_le_mul_of_nonneg_left h2 h1σ_pos.le
    linarith
  have hmul_w : (w j_max / (P.θ : ℝ)) * ((1 + (nonCircularSigma P : ℝ)) * H_sum) ≤
      (w j_max / (P.θ : ℝ)) * curveWeightedDegree Γ (P.w₀ : ℝ) w := by
    calc (w j_max / (P.θ : ℝ)) * ((1 + (nonCircularSigma P : ℝ)) * H_sum)
        = (1 + (nonCircularSigma P : ℝ)) * ((w j_max / (P.θ : ℝ)) * H_sum) := by ring
      _ ≤ (1 + (nonCircularSigma P : ℝ)) * (2 * (P.w₀ : ℝ) * curveWeightedDegree Γ (P.w₀ : ℝ) w) :=
          mul_le_mul_of_nonneg_left hzp h1σ_pos.le
      _ = ((1 + (nonCircularSigma P : ℝ)) * (2 * (P.w₀ : ℝ) * (P.θ : ℝ)) / (P.θ : ℝ)) *
            curveWeightedDegree Γ (P.w₀ : ℝ) w := by
          field_simp [P.hθ0.ne']
      _ ≤ (w j_max / (P.θ : ℝ)) * curveWeightedDegree Γ (P.w₀ : ℝ) w :=
          mul_le_mul_of_nonneg_right (div_le_div_of_nonneg_right h2w0_le P.hθ0.le)
            (curveWeightedDegree_nonneg Γ (nonCircular_hw₀_pos P))
  have hwj_pos : 0 < w j_max / (P.θ : ℝ) := div_pos (hw j_max) P.hθ0
  exact le_of_mul_le_mul_left hmul_w hwj_pos

/-- **Unconditional Period-Line Inequality (`concrete_originPeriod_periodLine_ineq`):**
When `IsConstOnCurve Γ` (`xCoord = x₀` on `Γ`) and `Γ ⊂ {Q₀} × periodLine r`
(i.e. `∀ j, X j - (r j / r i₀) * X i₀ ∈ Γ.p` with `r i₀ ≠ 0` and `r j_max ≠ 0`),
proves **100% UNCONDITIONALLY**:
- `d_L / w₁ ≤ curveWeightedDegree Γ (P.w₀ : ℝ) w` (with `d_L = ∑ᶠ v, poleOrd Γ v (Γ.XCoord i₀) ≥ 1`),
- `H_sum ≤ ((P.K : ℝ) * (P.θ : ℝ) / wₘ) * d_L`, and
- `(1 + (nonCircularSigma P : ℝ)) * H_sum ≤ curveWeightedDegree Γ (P.w₀ : ℝ) w`! -/
theorem concrete_originPeriod_periodLine_ineq
    {e k₀_gen M_gen : ℕ} {ν C_cheb C_tot r_E' : ℝ} {C_ε R_2 : ℕ → ℝ}
    (P : NonCircularParams e ν C_cheb C_tot r_E' C_ε R_2)
    {A_c B_c : ℂ}
    {w : Fin P.m → ℝ} (hw : ∀ i, 0 < w i)
    {w₁ wₘ : ℝ} (hw₁ : 0 < w₁) (hwₘ : 0 < wₘ)
    (hsep2 : 2 * (P.K : ℝ) * (P.θ : ℝ) * w₁ ≤ wₘ)
    (i₀ j_max : Fin P.m) (hwi₀_le : w i₀ ≤ w₁) (hwₘ_le : wₘ ≤ w j_max)
    {R : ℝ} (hR : 0 < R)
    (M : ConcreteProjectiveModel A_c B_c P.m (P.w₀ : ℝ) (nonCircular_hw₀_pos P) w hw R hR)
    (hphi : Function.Surjective M.phi)
    (lam_val : Fin P.K → ℂ) (hlam_inj : Function.Injective lam_val)
    (r_vec : Fin P.m → ℂ) (hr_i0 : r_vec i₀ ≠ 0) (hr_jmax : r_vec j_max ≠ 0)
    (P_pts : Fin P.K → AffinePoint ℂ A_c B_c P.m)
    (hP_c : ∀ lam j, (P_pts lam).c j = lam_val lam * r_vec j)
    (d₀ : Fin P.K → ℕ) (hd₀ : ∀ lam, 1 ≤ d₀ lam) (hd₀_le : ∀ lam, (P.v₀ : ℝ) * (d₀ lam : ℝ) ≤ R)
    (d_aff : Fin P.K → Fin P.m → ℕ) (hd_aff : ∀ lam i, 1 ≤ d_aff lam i)
    (hd_aff_le : ∀ lam i, (w i / (P.θ : ℝ)) * (d_aff lam i : ℝ) ≤ R)
    (g_cent : Fin P.K → Fin P.m → Polynomial ℂ)
    (hg_cent : ∀ lam i, (g_cent lam i).eval 0 = 0)
    (gens : Fin (M_gen + 1) → PolyRing ℂ M.N)
    (hspan : Ideal.span (Set.range gens) =
      idealTrunc (concreteCentreIdeal M P_pts d₀ d_aff g_cent 1) k₀_gen)
    (Γ : ConcreteCurveModel A_c B_c P.m)
    (hx_const : IsConstOnCurve Γ)
    (h_on_line : ∀ j : Fin P.m,
      MvPolynomial.X j - MvPolynomial.C (WeierstrassCoordRing.ofBase A_c B_c (r_vec j / r_vec i₀)) *
        MvPolynomial.X i₀ ∈ Γ.p) :
    (1 + (nonCircularSigma P : ℝ)) *
        (∑ v ∈ centresPlaceFinset Γ P_pts, localMult M gens Γ v) ≤
      curveWeightedDegree Γ (P.w₀ : ℝ) w := by
  have hP_inj : Function.Injective P_pts := fun l₁ l₂ h => by
    have hc := congrFun (congrArg AffinePoint.c h) i₀
    rw [hP_c l₁ i₀, hP_c l₂ i₀] at hc
    exact hlam_inj (mul_right_cancel₀ hr_i0 hc)
  set S_cent := centresPlaceFinset Γ P_pts
  set H_sum : ℝ := ∑ v ∈ S_cent, localMult M gens Γ v
  by_cases hH : H_sum ≤ 0
  · have h1σ : 0 ≤ 1 + (nonCircularSigma P : ℝ) := by linarith [nonCircularSigma_pos_real P]
    exact (mul_nonpos_of_nonneg_of_nonpos h1σ hH).trans (curveWeightedDegree_nonneg Γ (nonCircular_hw₀_pos P))
  push Not at hH
  have hXi0_nc : ∀ c : ℂ, MvPolynomial.X i₀ - MvPolynomial.C (WeierstrassCoordRing.ofBase A_c B_c c) ∉ Γ.p := by
    intro c hmem
    rcases exists_coord_nonconst_on_curve Γ with hx_nc | ⟨l, hl_nc⟩
    · rcases hx_const with ⟨cx, hcx⟩; exact hx_nc cx hcx
    · apply hl_nc ((r_vec l / r_vec i₀) * c)
      have hlin := h_on_line l
      have hcomb :
          (MvPolynomial.X l - MvPolynomial.C (WeierstrassCoordRing.ofBase A_c B_c ((r_vec l / r_vec i₀) * c)) :
            R_EA A_c B_c P.m) =
          (MvPolynomial.X l - MvPolynomial.C (WeierstrassCoordRing.ofBase A_c B_c (r_vec l / r_vec i₀)) * MvPolynomial.X i₀) +
            MvPolynomial.C (WeierstrassCoordRing.ofBase A_c B_c (r_vec l / r_vec i₀)) *
              (MvPolynomial.X i₀ - MvPolynomial.C (WeierstrassCoordRing.ofBase A_c B_c c)) := by
        rw [map_mul, map_mul]; ring
      rw [hcomb]
      exact Γ.p.add_mem hlin (Γ.p.mul_mem_left _ hmem)
  have hXi0_ne : Γ.XCoord i₀ ≠ 0 := by
    intro h0
    apply hXi0_nc 0
    have hmk : Ideal.Quotient.mk Γ.p (MvPolynomial.X i₀ - MvPolynomial.C (WeierstrassCoordRing.ofBase A_c B_c 0)) = 0 :=
      IsFractionRing.injective Γ.CoordRing Γ.FuncField (by
        have hsub : Γ.toFuncField (MvPolynomial.X i₀ - MvPolynomial.C (WeierstrassCoordRing.ofBase A_c B_c 0)) = 0 := by
          rw [map_sub]
          have h1 : Γ.toFuncField (MvPolynomial.X i₀) = Γ.XCoord i₀ := rfl
          rw [h1, h0, map_zero, map_zero, map_zero, sub_self]
        simpa [ConcreteCurveModel.toFuncField, ConcreteCurveModel.coordMap] using hsub)
    exact Ideal.Quotient.eq_zero_iff_mem.mp hmk
  set d_L : ℝ := ((∑ᶠ v : ProjPlace Γ, poleOrd Γ v (Γ.XCoord i₀) : ℕ) : ℝ)
  have hdL_le_deg : d_L / w₁ ≤ curveWeightedDegree Γ (P.w₀ : ℝ) w := by
    have hsupp_p : (Function.support (fun v : ProjPlace Γ => poleOrd Γ v (Γ.XCoord i₀))).Finite :=
      (projPlace_sum_order_eq_zero Γ hXi0_ne).1.subset fun v hv => by
        rw [Function.mem_support] at hv ⊢; intro h0; apply hv; simp [poleOrd, h0]
    have hsupp_lp := localPolarWeight_support_finite Γ (nonCircular_hw₀_pos P) hw
    let U : Finset (ProjPlace Γ) := hsupp_p.toFinset ∪ hsupp_lp.toFinset
    have h1 : (∑ᶠ v : ProjPlace Γ, poleOrd Γ v (Γ.XCoord i₀)) = ∑ v ∈ U, poleOrd Γ v (Γ.XCoord i₀) :=
      finsum_eq_sum_of_support_subset _ fun v hv =>
        Finset.mem_coe.mpr (Finset.mem_union_left _ (hsupp_p.mem_toFinset.mpr hv))
    have h2 : curveWeightedDegree Γ (P.w₀ : ℝ) w = ∑ v ∈ U, localPolarWeight Γ (P.w₀ : ℝ) w v :=
      finsum_eq_sum_of_support_subset _ fun v hv =>
        Finset.mem_coe.mpr (Finset.mem_union_right _ (hsupp_lp.mem_toFinset.mpr hv))
    rw [h2]
    dsimp only [d_L]
    rw [h1, Nat.cast_sum, Finset.sum_div]
    refine Finset.sum_le_sum fun v _ => ?_
    have hle1 : (poleOrd Γ v (Γ.XCoord i₀) : ℝ) / w₁ ≤ (poleOrd Γ v (Γ.XCoord i₀) : ℝ) / w i₀ :=
      div_le_div_of_nonneg_left (Nat.cast_nonneg _) (hw i₀) hwi₀_le
    exact hle1.trans (XCoord_div_w_le_localPolarWeight Γ (P.w₀ : ℝ) w v i₀)
  have hfiber_le : ∀ lam : Fin P.K,
      ∑ v ∈ S_cent.filter (fun v => LiesOverCentre Γ v (P_pts lam)), localMult M gens Γ v ≤
        ((P.θ : ℝ) / wₘ) * d_L := by
    intro lam
    let S_lam := S_cent.filter (fun v => LiesOverCentre Γ v (P_pts lam))
    change ∑ v ∈ S_lam, localMult M gens Γ v ≤ ((P.θ : ℝ) / wₘ) * d_L
    by_cases hemp : S_lam = ∅
    · rw [hemp, Finset.sum_empty]
      exact mul_nonneg (div_nonneg P.hθ0.le hwₘ.le) (Nat.cast_nonneg _)
    have hS_lam_ne : S_lam.Nonempty := Finset.nonempty_iff_ne_empty.mpr hemp
    obtain ⟨v_ex, hv_ex⟩ := hS_lam_ne
    have hv_ex_over : LiesOverCentre Γ v_ex (P_pts lam) := (Finset.mem_filter.mp hv_ex).2
    rcases hx_const with ⟨cx, hcx⟩
    rcases hv_ex_over with ⟨haff_ex, hx_ex, _, _⟩
    have hx0_eq : (P_pts lam).x₀ = cx := by
      have hx_eq : placePowerSeries Γ v_ex haff_ex (MvPolynomial.C (WeierstrassCoordRing.xGen A_c B_c)) =
          PowerSeries.C cx := by
        apply HahnSeries.ofPowerSeries_injective (Γ := ℤ) (R := ℂ)
        rw [ofPowerSeries_placePowerSeries]
        change projEmbed Γ v_ex Γ.xCoord = algebraMap ℂ (LaurentSeries ℂ) cx
        rw [hcx, AlgHom.commutes]
      rw [← hx_ex, placeResidue_apply, hx_eq]; simp
    have hxShift_zero : Γ.toFuncField (xShift (P_pts lam)) = 0 := by
      have hxs : xShift (P_pts lam) = MvPolynomial.C (WeierstrassCoordRing.xGen A_c B_c) -
          MvPolynomial.C (WeierstrassCoordRing.ofBase A_c B_c (P_pts lam).x₀) := by simp [xShift, map_sub]
      rw [hxs, map_sub]
      change Γ.xCoord - Γ.toFuncField (MvPolynomial.C (WeierstrassCoordRing.ofBase A_c B_c (P_pts lam).x₀)) = 0
      rw [hcx, hx0_eq]
      have hC : Γ.toFuncField (MvPolynomial.C (WeierstrassCoordRing.ofBase A_c B_c cx)) =
          algebraMap ℂ Γ.FuncField cx := Γ.toFuncField.commutes cx
      rw [hC, sub_self]
    have hpoly_g0 : Γ.toFuncField (polyOfXShift (P_pts lam) (g_cent lam j_max)) = 0 := by
      unfold polyOfXShift
      change Γ.toFuncField.toRingHom (Polynomial.eval₂ _ _ _) = 0
      rw [Polynomial.hom_eval₂]
      have hcomp : Γ.toFuncField.toRingHom.comp (MvPolynomial.C.comp (WeierstrassCoordRing.ofBase A_c B_c)) =
          algebraMap ℂ Γ.FuncField := by ext c; exact Γ.toFuncField.commutes c
      have hx0' : Γ.toFuncField.toRingHom (xShift (P_pts lam)) = 0 := hxShift_zero
      rw [hcomp, hx0', Polynomial.eval₂_at_zero, Polynomial.coeff_zero_eq_eval_zero, hg_cent lam j_max, map_zero]
    have hcoord_eq : Γ.toFuncField (coordShift (P_pts lam) (g_cent lam) j_max) =
        algebraMap ℂ Γ.FuncField (r_vec j_max / r_vec i₀) *
          Γ.toFuncField (MvPolynomial.X i₀ - MvPolynomial.C (WeierstrassCoordRing.ofBase A_c B_c (lam_val lam * r_vec i₀))) := by
      unfold coordShift
      rw [map_sub, map_sub, hpoly_g0, sub_zero, hP_c lam j_max]
      have hlin0 : Γ.toFuncField (MvPolynomial.X j_max -
          MvPolynomial.C (WeierstrassCoordRing.ofBase A_c B_c (r_vec j_max / r_vec i₀)) * MvPolynomial.X i₀) = 0 := by
        change algebraMap Γ.CoordRing Γ.FuncField (Ideal.Quotient.mk Γ.p _) = 0
        rw [Ideal.Quotient.eq_zero_iff_mem.mpr (h_on_line j_max), map_zero]
      rw [map_sub, map_mul] at hlin0
      have hXj : Γ.toFuncField (MvPolynomial.X j_max) =
          algebraMap ℂ Γ.FuncField (r_vec j_max / r_vec i₀) * Γ.toFuncField (MvPolynomial.X i₀) := by
        have hC : Γ.toFuncField (MvPolynomial.C (WeierstrassCoordRing.ofBase A_c B_c (r_vec j_max / r_vec i₀))) =
            algebraMap ℂ Γ.FuncField (r_vec j_max / r_vec i₀) := Γ.toFuncField.commutes _
        rw [hC] at hlin0
        exact sub_eq_zero.mp hlin0
      have hC1 : Γ.toFuncField (MvPolynomial.C (WeierstrassCoordRing.ofBase A_c B_c (lam_val lam * r_vec j_max))) =
          algebraMap ℂ Γ.FuncField (lam_val lam * r_vec j_max) := Γ.toFuncField.commutes _
      have hC2 : Γ.toFuncField (MvPolynomial.C (WeierstrassCoordRing.ofBase A_c B_c (lam_val lam * r_vec i₀))) =
          algebraMap ℂ Γ.FuncField (lam_val lam * r_vec i₀) := Γ.toFuncField.commutes _
      rw [hXj, hC1, map_sub, hC2, mul_sub, ← map_mul]
      congr 2
      field_simp [hr_i0]
    have hXi0_sub_ne : Γ.toFuncField (MvPolynomial.X i₀ -
        MvPolynomial.C (WeierstrassCoordRing.ofBase A_c B_c (lam_val lam * r_vec i₀))) ≠ 0 := by
      intro h0
      apply hXi0_nc (lam_val lam * r_vec i₀)
      have hmk : Ideal.Quotient.mk Γ.p (MvPolynomial.X i₀ -
          MvPolynomial.C (WeierstrassCoordRing.ofBase A_c B_c (lam_val lam * r_vec i₀))) = 0 :=
        IsFractionRing.injective Γ.CoordRing Γ.FuncField (by
          change algebraMap Γ.CoordRing Γ.FuncField (Ideal.Quotient.mk Γ.p _) = algebraMap Γ.CoordRing Γ.FuncField 0
          rw [map_zero]; exact h0)
      exact Ideal.Quotient.eq_zero_iff_mem.mp hmk
    have hrat_ne : (r_vec j_max / r_vec i₀) ≠ 0 := div_ne_zero hr_jmax hr_i0
    have hcoord_not : coordShift (P_pts lam) (g_cent lam) j_max ∉ Γ.p := by
      intro hmem
      have h0 : Γ.toFuncField (coordShift (P_pts lam) (g_cent lam) j_max) = 0 := by
        change algebraMap Γ.CoordRing Γ.FuncField (Ideal.Quotient.mk Γ.p _) = 0
        rw [Ideal.Quotient.eq_zero_iff_mem.mpr hmem, map_zero]
      rw [hcoord_eq] at h0
      have hrat_L : algebraMap ℂ Γ.FuncField (r_vec j_max / r_vec i₀) ≠ 0 :=
        (_root_.map_ne_zero _).mpr hrat_ne
      exact mul_ne_zero hrat_L hXi0_sub_ne h0
    have hsum_lam : (wₘ / (P.θ : ℝ)) * (∑ v ∈ S_lam, localMult M gens Γ v) ≤
        ∑ v ∈ S_lam, (zeroOrd Γ v (Γ.toFuncField (MvPolynomial.X i₀ -
          MvPolynomial.C (WeierstrassCoordRing.ofBase A_c B_c (lam_val lam * r_vec i₀)))) : ℝ) := by
      rw [Finset.mul_sum]
      refine Finset.sum_le_sum fun v hv => ?_
      have hv_over : LiesOverCentre Γ v (P_pts lam) := (Finset.mem_filter.mp hv).2
      have hbd := (vWeight_mul_localMult_le_orderTop P.hv₀_pos P.hθ0 M hphi P_pts hP_inj
        d₀ hd₀ hd₀_le d_aff hd_aff hd_aff_le g_cent hg_cent gens hspan Γ hv_over).2 j_max hcoord_not
      have hord_scale : zeroOrd Γ v (Γ.toFuncField (coordShift (P_pts lam) (g_cent lam) j_max)) =
          zeroOrd Γ v (Γ.toFuncField (MvPolynomial.X i₀ -
            MvPolynomial.C (WeierstrassCoordRing.ofBase A_c B_c (lam_val lam * r_vec i₀)))) := by
        rw [hcoord_eq]
        have hrat_L : algebraMap ℂ Γ.FuncField (r_vec j_max / r_vec i₀) ≠ 0 :=
          (_root_.map_ne_zero _).mpr hrat_ne
        have h1 := projEmbed_orderTop_eq_placeOrder Γ v (mul_ne_zero hrat_L hXi0_sub_ne)
        have h2 := projEmbed_orderTop_eq_placeOrder Γ v hXi0_sub_ne
        rw [map_mul, SmoothCurveModel.orderTop_mul_eq, AlgHom.commutes] at h1
        have hc0 : (algebraMap ℂ (LaurentSeries ℂ) (r_vec j_max / r_vec i₀)).orderTop = (0 : WithTop ℤ) := by
          have hsing : algebraMap ℂ (LaurentSeries ℂ) (r_vec j_max / r_vec i₀) =
              HahnSeries.single 0 (r_vec j_max / r_vec i₀) := by
            change HahnSeries.ofPowerSeries ℤ ℂ (PowerSeries.C _) = _; rw [HahnSeries.ofPowerSeries_C]; rfl
          rw [hsing, HahnSeries.orderTop_single hrat_ne]; rfl
        rw [hc0, zero_add, h2] at h1
        have hpo := WithTop.coe_injective h1
        unfold zeroOrd; rw [hpo]
      rw [hord_scale] at hbd
      have hwm : (wₘ / (P.θ : ℝ)) * localMult M gens Γ v ≤ (w j_max / (P.θ : ℝ)) * localMult M gens Γ v :=
        mul_le_mul_of_nonneg_right (div_le_div_of_nonneg_right hwₘ_le P.hθ0.le) (localMult_nonneg M gens Γ v)
      exact hwm.trans hbd
    set f_sub : Γ.FuncField := Γ.toFuncField (MvPolynomial.X i₀ -
      MvPolynomial.C (WeierstrassCoordRing.ofBase A_c B_c (lam_val lam * r_vec i₀)))
    obtain ⟨hsupp_ord, _, hzp_f⟩ := projPlace_sum_order_eq_zero Γ hXi0_sub_ne
    have hsupp_z : (Function.support (fun v : ProjPlace Γ => zeroOrd Γ v f_sub)).Finite :=
      hsupp_ord.subset fun v hv => by rw [Function.mem_support] at hv ⊢; intro h0; apply hv; simp [zeroOrd, h0]
    have hsupp_p1 : (Function.support (fun v : ProjPlace Γ => poleOrd Γ v f_sub)).Finite :=
      hsupp_ord.subset fun v hv => by rw [Function.mem_support] at hv ⊢; intro h0; apply hv; simp [poleOrd, h0]
    have hsupp_p2 : (Function.support (fun v : ProjPlace Γ => poleOrd Γ v (Γ.XCoord i₀))).Finite :=
      (projPlace_sum_order_eq_zero Γ hXi0_ne).1.subset fun v hv => by
        rw [Function.mem_support] at hv ⊢; intro h0; apply hv; simp [poleOrd, h0]
    have hpole_le : ∀ v : ProjPlace Γ, poleOrd Γ v f_sub ≤ poleOrd Γ v (Γ.XCoord i₀) := by
      intro v
      apply poleOrd_le_of_neg_le_orderTop
      have hf_eq : projEmbed Γ v f_sub =
          projEmbed Γ v (Γ.XCoord i₀) - algebraMap ℂ (LaurentSeries ℂ) (lam_val lam * r_vec i₀) := by
        dsimp only [f_sub]
        rw [map_sub, map_sub]
        have hC : Γ.toFuncField (MvPolynomial.C (WeierstrassCoordRing.ofBase A_c B_c (lam_val lam * r_vec i₀))) =
            algebraMap ℂ Γ.FuncField (lam_val lam * r_vec i₀) := Γ.toFuncField.commutes _
        rw [hC, AlgHom.commutes]; rfl
      rw [hf_eq, sub_eq_add_neg]
      refine le_trans (le_min (neg_poleOrd_le_orderTop Γ v (Γ.XCoord i₀)) ?_)
        HahnSeries.min_orderTop_le_orderTop_add
      rw [HahnSeries.orderTop_neg]
      exact le_trans (WithTop.coe_le_coe.mpr (by omega)) (orderTop_algebraMap_C_nonneg _)
    let U : Finset (ProjPlace Γ) := S_lam ∪ hsupp_z.toFinset ∪ hsupp_p1.toFinset ∪ hsupp_p2.toFinset
    have hzero_le_dL :
        (∑ v ∈ S_lam, (zeroOrd Γ v f_sub : ℝ)) ≤ d_L := by
      have h1 : ∑ v ∈ S_lam, zeroOrd Γ v f_sub ≤ ∑ v ∈ U, zeroOrd Γ v f_sub :=
        Finset.sum_le_sum_of_subset fun v hv =>
          Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_union_left _ hv))
      have h2 : (∑ᶠ v : ProjPlace Γ, zeroOrd Γ v f_sub) = ∑ v ∈ U, zeroOrd Γ v f_sub :=
        finsum_eq_sum_of_support_subset _ fun v hv =>
          Finset.mem_coe.mpr (Finset.mem_union_left _ (Finset.mem_union_left _
            (Finset.mem_union_right _ (hsupp_z.mem_toFinset.mpr hv))))
      have h3 : (∑ᶠ v : ProjPlace Γ, poleOrd Γ v f_sub) = ∑ v ∈ U, poleOrd Γ v f_sub :=
        finsum_eq_sum_of_support_subset _ fun v hv =>
          Finset.mem_coe.mpr (Finset.mem_union_left _
            (Finset.mem_union_right _ (hsupp_p1.mem_toFinset.mpr hv)))
      have h4 : (∑ᶠ v : ProjPlace Γ, poleOrd Γ v (Γ.XCoord i₀)) = ∑ v ∈ U, poleOrd Γ v (Γ.XCoord i₀) :=
        finsum_eq_sum_of_support_subset _ fun v hv =>
          Finset.mem_coe.mpr (Finset.mem_union_right _ (hsupp_p2.mem_toFinset.mpr hv))
      have hnat : ∑ v ∈ S_lam, zeroOrd Γ v f_sub ≤ ∑ᶠ v : ProjPlace Γ, poleOrd Γ v (Γ.XCoord i₀) := by
        calc ∑ v ∈ S_lam, zeroOrd Γ v f_sub
            ≤ ∑ v ∈ U, zeroOrd Γ v f_sub := h1
          _ = ∑ᶠ v : ProjPlace Γ, zeroOrd Γ v f_sub := h2.symm
          _ = ∑ᶠ v : ProjPlace Γ, poleOrd Γ v f_sub := hzp_f
          _ = ∑ v ∈ U, poleOrd Γ v f_sub := h3
          _ ≤ ∑ v ∈ U, poleOrd Γ v (Γ.XCoord i₀) := Finset.sum_le_sum fun v _ => hpole_le v
          _ = ∑ᶠ v : ProjPlace Γ, poleOrd Γ v (Γ.XCoord i₀) := h4.symm
      dsimp only [d_L]
      exact_mod_cast hnat
    have hcomb := hsum_lam.trans hzero_le_dL
    have hdiv : (∑ v ∈ S_lam, localMult M gens Γ v) ≤ d_L / (wₘ / (P.θ : ℝ)) :=
      (le_div_iff₀' (div_pos hwₘ P.hθ0)).mpr hcomb
    have heq_rhs : d_L / (wₘ / (P.θ : ℝ)) = ((P.θ : ℝ) / wₘ) * d_L := by
      field_simp [hwₘ.ne', P.hθ0.ne']
    rwa [heq_rhs] at hdiv
  have hH_le : H_sum ≤ ((P.K : ℝ) * (P.θ : ℝ) / wₘ) * d_L := by
    have hpart : H_sum = ∑ lam : Fin P.K,
        ∑ v ∈ S_cent.filter (fun v => LiesOverCentre Γ v (P_pts lam)), localMult M gens Γ v := by
      have hdisj : Set.PairwiseDisjoint (↑(Finset.univ : Finset (Fin P.K)) : Set (Fin P.K))
          (fun lam => S_cent.filter (fun v => LiesOverCentre Γ v (P_pts lam))) := by
        intro l₁ _ l₂ _ hne
        dsimp only [Function.onFun]
        rw [Finset.disjoint_left]
        intro v hv1 hv2
        exact hne (liesOverCentre_unique hP_inj Γ (Finset.mem_filter.mp hv1).2 (Finset.mem_filter.mp hv2).2)
      rw [← Finset.sum_biUnion hdisj]
      refine Finset.sum_congr ?_ fun _ _ => rfl
      ext v
      simp only [Finset.mem_biUnion, Finset.mem_univ, true_and, Finset.mem_filter]
      constructor
      · intro hv
        obtain ⟨lam, hlam⟩ := (mem_centresPlaceFinset Γ P_pts v).mp hv
        exact ⟨lam, hv, hlam⟩
      · rintro ⟨_, hv, _⟩; exact hv
    rw [hpart]
    calc ∑ lam : Fin P.K,
            ∑ v ∈ S_cent.filter (fun v => LiesOverCentre Γ v (P_pts lam)), localMult M gens Γ v
        ≤ ∑ _lam : Fin P.K, ((P.θ : ℝ) / wₘ) * d_L := Finset.sum_le_sum fun lam _ => hfiber_le lam
      _ = ((P.K : ℝ) * (P.θ : ℝ) / wₘ) * d_L := by simp [Finset.sum_const, nsmul_eq_mul]; ring
  have hsep_line := nonCircular_hsep_line P hw₁ hsep2
  have hper := periodLine_curve_ineq hw₁ hwₘ hsep_line
  have hdL_nn : 0 ≤ d_L := Nat.cast_nonneg _
  have h1σ_nn : 0 ≤ 1 + (nonCircularSigma P : ℝ) := by linarith [nonCircularSigma_pos_real P]
  calc (1 + (nonCircularSigma P : ℝ)) * H_sum
      ≤ (1 + (nonCircularSigma P : ℝ)) * (((P.K : ℝ) * (P.θ : ℝ) / wₘ) * d_L) :=
        mul_le_mul_of_nonneg_left hH_le h1σ_nn
    _ = ((1 + (nonCircularSigma P : ℝ)) * ((P.K : ℝ) * (P.θ : ℝ) / wₘ)) * d_L := by ring
    _ ≤ (1 / w₁) * d_L := mul_le_mul_of_nonneg_right hper.le hdL_nn
    _ = d_L / w₁ := by ring
    _ ≤ curveWeightedDegree Γ (P.w₀ : ℝ) w := hdL_le_deg

/-- **Unconditional Single-Centre Origin-Period Inequality (`concrete_originPeriod_singleCentre_ineq`):**
When `IsConstOnCurve Γ` (`xCoord` is constant on `Γ`) and all places in `centresPlaceFinset Γ P_pts`
lie over a single centre `P_pts lam₀`, proves **100% UNCONDITIONALLY**:
`∃ j : Fin P.m, (w j / (P.θ : ℝ)) * H_sum ≤ w j * curveWeightedDegree Γ (P.w₀ : ℝ) w`,
and concludes `(1 + (nonCircularSigma P : ℝ)) * H_sum ≤ curveWeightedDegree Γ (P.w₀ : ℝ) w`! -/
theorem concrete_originPeriod_singleCentre_ineq
    {e k₀_gen M_gen : ℕ} {ν C_cheb C_tot r_E' : ℝ} {C_ε R_2 : ℕ → ℝ}
    (P : NonCircularParams e ν C_cheb C_tot r_E' C_ε R_2)
    {A_c B_c : ℂ}
    {w : Fin P.m → ℝ} (hw : ∀ i, 0 < w i)
    {R : ℝ} (hR : 0 < R)
    (M : ConcreteProjectiveModel A_c B_c P.m (P.w₀ : ℝ) (nonCircular_hw₀_pos P) w hw R hR)
    (hphi : Function.Surjective M.phi)
    (P_pts : Fin P.K → AffinePoint ℂ A_c B_c P.m) (hP_inj : Function.Injective P_pts)
    (d₀ : Fin P.K → ℕ) (hd₀ : ∀ lam, 1 ≤ d₀ lam) (hd₀_le : ∀ lam, (P.v₀ : ℝ) * (d₀ lam : ℝ) ≤ R)
    (d_aff : Fin P.K → Fin P.m → ℕ) (hd_aff : ∀ lam i, 1 ≤ d_aff lam i)
    (hd_aff_le : ∀ lam i, (w i / (P.θ : ℝ)) * (d_aff lam i : ℝ) ≤ R)
    (g_cent : Fin P.K → Fin P.m → Polynomial ℂ)
    (hg_cent : ∀ lam i, (g_cent lam i).eval 0 = 0)
    (gens : Fin (M_gen + 1) → PolyRing ℂ M.N)
    (hspan : Ideal.span (Set.range gens) =
      idealTrunc (concreteCentreIdeal M P_pts d₀ d_aff g_cent 1) k₀_gen)
    (Γ : ConcreteCurveModel A_c B_c P.m)
    (hx_const : IsConstOnCurve Γ)
    (hsingle : ∃ lam₀ : Fin P.K, ∀ v ∈ centresPlaceFinset Γ P_pts, LiesOverCentre Γ v (P_pts lam₀)) :
    (1 + (nonCircularSigma P : ℝ)) *
        (∑ v ∈ centresPlaceFinset Γ P_pts, localMult M gens Γ v) ≤
      curveWeightedDegree Γ (P.w₀ : ℝ) w := by
  set S_cent := centresPlaceFinset Γ P_pts
  set H_sum : ℝ := ∑ v ∈ S_cent, localMult M gens Γ v
  by_cases hH : H_sum ≤ 0
  · have h1σ : 0 ≤ 1 + (nonCircularSigma P : ℝ) := by linarith [nonCircularSigma_pos_real P]
    exact (mul_nonpos_of_nonneg_of_nonpos h1σ hH).trans (curveWeightedDegree_nonneg Γ (nonCircular_hw₀_pos P))
  push Not at hH
  obtain ⟨lam₀, hlam₀⟩ := hsingle
  have hS_ne : S_cent.Nonempty := by
    by_contra hemp
    rw [Finset.not_nonempty_iff_eq_empty] at hemp
    simp only [H_sum, hemp, Finset.sum_empty] at hH
    exact lt_irrefl _ hH
  obtain ⟨v₀_pl, hv₀_mem⟩ := hS_ne
  rcases hx_const with ⟨cx, hcx⟩
  rcases hlam₀ v₀_pl hv₀_mem with ⟨haff0, hx0_v, _, _⟩
  have hx0_eq : (P_pts lam₀).x₀ = cx := by
    have hx_eq : placePowerSeries Γ v₀_pl haff0 (MvPolynomial.C (WeierstrassCoordRing.xGen A_c B_c)) =
        PowerSeries.C cx := by
      apply HahnSeries.ofPowerSeries_injective (Γ := ℤ) (R := ℂ)
      rw [ofPowerSeries_placePowerSeries]
      change projEmbed Γ v₀_pl Γ.xCoord = algebraMap ℂ (LaurentSeries ℂ) cx
      rw [hcx, AlgHom.commutes]
    rw [← hx0_v, placeResidue_apply, hx_eq]; simp
  have hxShift_zero : Γ.toFuncField (xShift (P_pts lam₀)) = 0 := by
    have hxs : xShift (P_pts lam₀) = MvPolynomial.C (WeierstrassCoordRing.xGen A_c B_c) -
        MvPolynomial.C (WeierstrassCoordRing.ofBase A_c B_c (P_pts lam₀).x₀) := by simp [xShift, map_sub]
    rw [hxs, map_sub]
    change Γ.xCoord - Γ.toFuncField (MvPolynomial.C (WeierstrassCoordRing.ofBase A_c B_c (P_pts lam₀).x₀)) = 0
    rw [hcx, hx0_eq]
    have hC : Γ.toFuncField (MvPolynomial.C (WeierstrassCoordRing.ofBase A_c B_c cx)) =
        algebraMap ℂ Γ.FuncField cx := Γ.toFuncField.commutes cx
    rw [hC, sub_self]
  obtain ⟨l, hl_nc⟩ : ∃ l : Fin P.m,
      ∀ c : ℂ, MvPolynomial.X l - MvPolynomial.C (WeierstrassCoordRing.ofBase A_c B_c c) ∉ Γ.p := by
    rcases exists_coord_nonconst_on_curve Γ with hx_nc | h
    · exact absurd hcx (hx_nc cx)
    · exact h
  have hpoly_g0 : Γ.toFuncField (polyOfXShift (P_pts lam₀) (g_cent lam₀ l)) = 0 := by
    unfold polyOfXShift
    change Γ.toFuncField.toRingHom (Polynomial.eval₂ _ _ _) = 0
    rw [Polynomial.hom_eval₂]
    have hcomp : Γ.toFuncField.toRingHom.comp (MvPolynomial.C.comp (WeierstrassCoordRing.ofBase A_c B_c)) =
        algebraMap ℂ Γ.FuncField := by ext c; exact Γ.toFuncField.commutes c
    have hx0' : Γ.toFuncField.toRingHom (xShift (P_pts lam₀)) = 0 := hxShift_zero
    rw [hcomp, hx0', Polynomial.eval₂_at_zero, Polynomial.coeff_zero_eq_eval_zero, hg_cent lam₀ l, map_zero]
  have hcoord_eq : Γ.toFuncField (coordShift (P_pts lam₀) (g_cent lam₀) l) =
      Γ.toFuncField (MvPolynomial.X l - MvPolynomial.C (WeierstrassCoordRing.ofBase A_c B_c ((P_pts lam₀).c l))) := by
    unfold coordShift; rw [map_sub, hpoly_g0, sub_zero]
  have hcoord_not : coordShift (P_pts lam₀) (g_cent lam₀) l ∉ Γ.p := by
    intro hmem
    apply hl_nc ((P_pts lam₀).c l)
    have h0 : Γ.toFuncField (coordShift (P_pts lam₀) (g_cent lam₀) l) = 0 := by
      change algebraMap Γ.CoordRing Γ.FuncField (Ideal.Quotient.mk Γ.p _) = 0
      rw [Ideal.Quotient.eq_zero_iff_mem.mpr hmem, map_zero]
    rw [hcoord_eq] at h0
    have hmk : Ideal.Quotient.mk Γ.p (MvPolynomial.X l - MvPolynomial.C (WeierstrassCoordRing.ofBase A_c B_c ((P_pts lam₀).c l))) = 0 :=
      IsFractionRing.injective Γ.CoordRing Γ.FuncField (by
        change algebraMap Γ.CoordRing Γ.FuncField (Ideal.Quotient.mk Γ.p _) = algebraMap Γ.CoordRing Γ.FuncField 0
        rw [map_zero]; exact h0)
    exact Ideal.Quotient.eq_zero_iff_mem.mp hmk
  have hsum_le : (w l / (P.θ : ℝ)) * H_sum ≤
      ∑ v ∈ S_cent, (zeroOrd Γ v (Γ.toFuncField (MvPolynomial.X l -
        MvPolynomial.C (WeierstrassCoordRing.ofBase A_c B_c ((P_pts lam₀).c l)))) : ℝ) := by
    rw [Finset.mul_sum]
    refine Finset.sum_le_sum fun v hv => ?_
    have hbd := (vWeight_mul_localMult_le_orderTop P.hv₀_pos P.hθ0 M hphi P_pts hP_inj
      d₀ hd₀ hd₀_le d_aff hd_aff hd_aff_le g_cent hg_cent gens hspan Γ (hlam₀ v hv)).2 l hcoord_not
    rwa [hcoord_eq] at hbd
  have hpol : InPolarSectionSpace (P.w₀ : ℝ) w (w l)
      (MvPolynomial.X l - MvPolynomial.C (WeierstrassCoordRing.ofBase A_c B_c ((P_pts lam₀).c l)) :
        EllipticAffineRing ℂ A_c B_c P.m) :=
    inPolarSectionSpace_X_sub_const_local (nonCircular_hw₀_pos P).le hw l ((P_pts lam₀).c l)
  have hbound := concrete_curve_zero_pole_ineq_finset Γ (nonCircular_hw₀_pos P) hw (hw l).le
    S_cent hpol (hl_nc ((P_pts lam₀).c l)) hsum_le
  exact (step4_single_fiber_contradiction (hw l) P.hθ0 (nonCircular_hmargin P) hH hbound).le

/-- **Origin-Period Local Curve Inequality (`concrete_originPeriod_curve_ineq_unconditional`):**
For ANY `Γ : ConcreteCurveModel A_c B_c P.m` in the origin-period setup (where all centres
`P_pts lam` have distinct affine coordinates `lam_val lam * r_vec j` with `r_vec i₀ ≠ 0`,
`r_vec j_max ≠ 0`):
- **Vertical fiber (`∀ j, X j` constant on `Γ`)**: discharged **100% unconditionally** via
  `concrete_originPeriod_vertical_fiber_ineq`.
- **Period line (`IsConstOnCurve Γ` and `Γ ⊂ {Q₀} × periodLine r_vec`)**: discharged **100%
  unconditionally** via `concrete_originPeriod_periodLine_ineq`.
- **Single-centre fiber (`IsConstOnCurve Γ` and `Γ` hits ≤ 1 centre)**: discharged **100%
  unconditionally** via `concrete_originPeriod_singleCentre_ineq`.
- **Remaining non-vertical off-line curves**: discharged via `PeriodInterpolationBridge.single_fiber_curve_bound_period`
  from the off-line coordinate bound `hoff_line`.

In ALL cases, concludes:
`(1 + (nonCircularSigma P : ℝ)) * (∑ v ∈ centresPlaceFinset Γ P_pts, localMult M gens Γ v) ≤ curveWeightedDegree Γ (P.w₀ : ℝ) w`. -/
theorem concrete_originPeriod_curve_ineq_unconditional
    {e k₀_gen M_gen : ℕ} {ν C_cheb C_tot r_E' : ℝ} {C_ε R_2 : ℕ → ℝ}
    (P : NonCircularParams e ν C_cheb C_tot r_E' C_ε R_2)
    {A_c B_c : ℂ}
    {w : Fin P.m → ℝ} (hw : ∀ i, 0 < w i)
    {w₁ wₘ : ℝ} (hw₁ : 0 < w₁) (hwₘ : 0 < wₘ)
    (hw₀_le : (P.w₀ : ℝ) ≤ w₁)
    (hsep2 : 2 * (P.K : ℝ) * (P.θ : ℝ) * w₁ ≤ wₘ)
    (i₀ j_max : Fin P.m) (hwi₀_le : w i₀ ≤ w₁) (hwₘ_le : wₘ ≤ w j_max)
    {R : ℝ} (hR : 0 < R)
    (M : ConcreteProjectiveModel A_c B_c P.m (P.w₀ : ℝ) (nonCircular_hw₀_pos P) w hw R hR)
    (hphi : Function.Surjective M.phi)
    (lam_val : Fin P.K → ℂ) (hlam_inj : Function.Injective lam_val)
    (r_vec : Fin P.m → ℂ) (hr_i0 : r_vec i₀ ≠ 0) (hr_jmax : r_vec j_max ≠ 0)
    (P_pts : Fin P.K → AffinePoint ℂ A_c B_c P.m)
    (hP_c : ∀ lam j, (P_pts lam).c j = lam_val lam * r_vec j)
    (d₀ : Fin P.K → ℕ) (hd₀ : ∀ lam, 1 ≤ d₀ lam) (hd₀_le : ∀ lam, (P.v₀ : ℝ) * (d₀ lam : ℝ) ≤ R)
    (d_aff : Fin P.K → Fin P.m → ℕ) (hd_aff : ∀ lam i, 1 ≤ d_aff lam i)
    (hd_aff_le : ∀ lam i, (w i / (P.θ : ℝ)) * (d_aff lam i : ℝ) ≤ R)
    (g_cent : Fin P.K → Fin P.m → Polynomial ℂ)
    (hg_cent : ∀ lam i, (g_cent lam i).eval 0 = 0)
    (hg_c1 : ∀ lam, (g_cent lam j_max).coeff 1 ≠ 0)
    (gens : Fin (M_gen + 1) → PolyRing ℂ M.N)
    (hspan : Ideal.span (Set.range gens) =
      idealTrunc (concreteCentreIdeal M P_pts d₀ d_aff g_cent 1) k₀_gen)
    (Γ : ConcreteCurveModel A_c B_c P.m)
    (hoff_line :
      0 < ∑ v ∈ centresPlaceFinset Γ P_pts, localMult M gens Γ v →
      (∃ j : Fin P.m, ∀ c : ℂ,
        MvPolynomial.X j - MvPolynomial.C (WeierstrassCoordRing.ofBase A_c B_c c) ∉ Γ.p) →
      ¬ (IsConstOnCurve Γ ∧ ∀ j : Fin P.m,
        MvPolynomial.X j - MvPolynomial.C (WeierstrassCoordRing.ofBase A_c B_c (r_vec j / r_vec i₀)) *
          MvPolynomial.X i₀ ∈ Γ.p) →
      ¬ (IsConstOnCurve Γ ∧ ∃ lam₀ : Fin P.K,
        ∀ v ∈ centresPlaceFinset Γ P_pts, LiesOverCentre Γ v (P_pts lam₀)) →
      ∃ w_j : ℝ, 0 < w_j ∧
        ((w_j / (P.θ : ℝ)) * (∑ v ∈ centresPlaceFinset Γ P_pts, localMult M gens Γ v) ≤
          w_j * curveWeightedDegree Γ (P.w₀ : ℝ) w)) :
    (1 + (nonCircularSigma P : ℝ)) *
        (∑ v ∈ centresPlaceFinset Γ P_pts, localMult M gens Γ v) ≤
      curveWeightedDegree Γ (P.w₀ : ℝ) w := by
  have hP_aff_inj : Function.Injective fun lam : Fin P.K => (P_pts lam).c := fun l₁ l₂ h => by
    have hc : (P_pts l₁).c i₀ = (P_pts l₂).c i₀ := congrFun h i₀
    rw [hP_c l₁ i₀, hP_c l₂ i₀] at hc
    exact hlam_inj (mul_right_cancel₀ hr_i0 hc)
  have hP_inj : Function.Injective P_pts := fun l₁ l₂ h => hP_aff_inj (by dsimp only; rw [h])
  by_cases hH : ∑ v ∈ centresPlaceFinset Γ P_pts, localMult M gens Γ v ≤ 0
  · have h1σ : 0 ≤ 1 + (nonCircularSigma P : ℝ) := by linarith [nonCircularSigma_pos_real P]
    exact (mul_nonpos_of_nonneg_of_nonpos h1σ hH).trans (curveWeightedDegree_nonneg Γ (nonCircular_hw₀_pos P))
  push Not at hH
  by_cases hX_all_const :
      ∀ j : Fin P.m, ∃ c : ℂ, MvPolynomial.X j - MvPolynomial.C (WeierstrassCoordRing.ofBase A_c B_c c) ∈ Γ.p
  · exact concrete_originPeriod_vertical_fiber_ineq P hw hw₁ hwₘ hw₀_le hsep2 j_max hwₘ_le
      hR M hphi P_pts hP_aff_inj d₀ hd₀ hd₀_le d_aff hd_aff hd_aff_le g_cent hg_cent hg_c1
      gens hspan Γ hX_all_const
  · push Not at hX_all_const
    by_cases h_line :
        IsConstOnCurve Γ ∧ ∀ j : Fin P.m,
          MvPolynomial.X j - MvPolynomial.C (WeierstrassCoordRing.ofBase A_c B_c (r_vec j / r_vec i₀)) *
            MvPolynomial.X i₀ ∈ Γ.p
    · exact concrete_originPeriod_periodLine_ineq P hw hw₁ hwₘ hsep2 i₀ j_max hwi₀_le hwₘ_le
        hR M hphi lam_val hlam_inj r_vec hr_i0 hr_jmax P_pts hP_c d₀ hd₀ hd₀_le d_aff hd_aff hd_aff_le
        g_cent hg_cent gens hspan Γ h_line.1 h_line.2
    · by_cases h_single :
          IsConstOnCurve Γ ∧ ∃ lam₀ : Fin P.K,
            ∀ v ∈ centresPlaceFinset Γ P_pts, LiesOverCentre Γ v (P_pts lam₀)
      · exact concrete_originPeriod_singleCentre_ineq P hw hR M hphi P_pts hP_inj
          d₀ hd₀ hd₀_le d_aff hd_aff hd_aff_le g_cent hg_cent gens hspan Γ h_single.1 h_single.2
      · obtain ⟨w_j, hw_j, hoff⟩ := hoff_line hH hX_all_const h_line h_single
        exact (single_fiber_curve_bound_period hw₁ hwₘ hw_j P.hθ0 (nonCircularSigma_pos_real P).le
          (nonCircular_hmargin P) hH (nonCircular_hsep_line P hw₁ hsep2) (Or.inl hoff)).le

end OriginPeriodLocalCurveInequality

end EllipticLog.ConcreteLocalCurveData
