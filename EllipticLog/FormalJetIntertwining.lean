import Mathlib.Analysis.SpecialFunctions.Elliptic.Weierstrass
import Mathlib.Analysis.Calculus.Deriv.Polynomial
import EllipticLog.InvariantFrame
import EllipticLog.UniformizationCore
import Mathlib.Tactic

/-!
# Analytic Intertwining of the Global Invariant Frame (Section 4.2, Proposition 4.2(a))

Proves directly from Mathlib's `PeriodPair.deriv_weierstrassP` and `PeriodPair.derivWeierstrassP_sq`:
1. `hasDerivAt_half_derivWeierstrassP`: when `L.g₂ = -4 * A` and `L.g₃ = -4 * B`,
   for every `z ∉ L.lattice` with `L.derivWeierstrassP z ≠ 0`,
   `HasDerivAt (fun w => L.derivWeierstrassP w / 2) (3 * (L.weierstrassP z) ^ 2 + A) z`.
2. `hasDerivAt_evalWeierstrass_eq_delta`: for every element `f` of
   `InvariantFrame.WeierstrassCoordRing ℂ A B` (representing `p(x) + y q(x)` on `E°`),
   evaluating `f` at `(℘(z), ½℘'(z))` satisfies
   `HasDerivAt (evalWeierstrass L f) (evalWeierstrass L (WeierstrassCoordRing.delta f) z) z`!
-/

namespace EllipticLog.FormalJetIntertwining

open EllipticLog.InvariantFrame

/-- Derivative of `℘'(z) / 2` equals `3 ℘(z)² + A` whenever `L.g₂ = -4 * A`, `L.g₃ = -4 * B`,
    `z ∉ L.lattice`, and `L.derivWeierstrassP z ≠ 0`. -/
theorem hasDerivAt_half_derivWeierstrassP (L : PeriodPair) (A B : ℂ)
    (hg₂ : L.g₂ = -4 * A) (hg₃ : L.g₃ = -4 * B)
    {z : ℂ} (hz : z ∉ L.lattice) (hdy : L.derivWeierstrassP z ≠ 0) :
    HasDerivAt (fun w => L.derivWeierstrassP w / 2) (3 * (L.weierstrassP z) ^ 2 + A) z := by
  have hopen : IsOpen (L.lattice : Set ℂ)ᶜ := L.isClosed_lattice.isOpen_compl
  have hmem : (L.lattice : Set ℂ)ᶜ ∈ nhds z := hopen.mem_nhds hz
  have hP_diff : DifferentiableAt ℂ L.weierstrassP z :=
    L.differentiableOn_weierstrassP.differentiableAt hmem
  have hP'_diff : DifferentiableAt ℂ L.derivWeierstrassP z :=
    L.differentiableOn_derivWeierstrassP.differentiableAt hmem
  have hP_deriv : HasDerivAt L.weierstrassP (L.derivWeierstrassP z) z := by
    have h := hP_diff.hasDerivAt
    rwa [L.deriv_weierstrassP] at h
  have hY_deriv : HasDerivAt (fun w => L.derivWeierstrassP w / 2)
      (deriv (fun w => L.derivWeierstrassP w / 2) z) z :=
    (hP'_diff.div_const 2).hasDerivAt
  have hev : (fun w => (L.derivWeierstrassP w / 2) ^ 2) =ᶠ[nhds z]
      (fun w => (L.weierstrassP w) ^ 3 + A * L.weierstrassP w + B) := by
    filter_upwards [hmem] with w hw
    exact UniformizationCore.short_weierstrass_eq_of_weierstrassP L A B hg₂ hg₃ w hw
  have hlhs : HasDerivAt (fun w => (L.derivWeierstrassP w / 2) ^ 2)
      (2 * (L.derivWeierstrassP z / 2) * deriv (fun w => L.derivWeierstrassP w / 2) z) z := by
    have h := hY_deriv.fun_pow 2
    convert h using 1
    ring
  have hrhs : HasDerivAt (fun w => (L.weierstrassP w) ^ 3 + A * L.weierstrassP w + B)
      ((3 * (L.weierstrassP z) ^ 2 + A) * L.derivWeierstrassP z) z := by
    have h1 := (hP_deriv.fun_pow 3).add (hP_deriv.const_mul A)
    have h2 := h1.add (hasDerivAt_const z B)
    convert h2 using 1
    ring
  have hrhs' : HasDerivAt (fun w => (L.derivWeierstrassP w / 2) ^ 2)
      ((3 * (L.weierstrassP z) ^ 2 + A) * L.derivWeierstrassP z) z :=
    hrhs.congr_of_eventuallyEq hev
  have heq := hlhs.unique hrhs'
  have heq' : L.derivWeierstrassP z * deriv (fun w => L.derivWeierstrassP w / 2) z =
      L.derivWeierstrassP z * (3 * (L.weierstrassP z) ^ 2 + A) := by
    linear_combination heq
  have hval := mul_left_cancel₀ hdy heq'
  rwa [hval] at hY_deriv

/-- Evaluation of an element `f = (p, q)` of `WeierstrassCoordRing ℂ A B` at `(℘(w), ½℘'(w))`. -/
noncomputable def evalWeierstrass (L : PeriodPair) {A B : ℂ}
    (f : WeierstrassCoordRing ℂ A B) (w : ℂ) : ℂ :=
  f.p.eval (L.weierstrassP w) + (L.derivWeierstrassP w / 2) * f.q.eval (L.weierstrassP w)

/-- Proposition 4.2(a): Evaluating `f ∈ ℂ[E°]` along `w ↦ (℘(w), ½℘'(w))` intertwines `d/dw`
    with the invariant derivation `WeierstrassCoordRing.delta`! -/
theorem hasDerivAt_evalWeierstrass_eq_delta (L : PeriodPair) {A B : ℂ}
    (hg₂ : L.g₂ = -4 * A) (hg₃ : L.g₃ = -4 * B)
    (f : WeierstrassCoordRing ℂ A B)
    {z : ℂ} (hz : z ∉ L.lattice) (hdy : L.derivWeierstrassP z ≠ 0) :
    HasDerivAt (evalWeierstrass L f) (evalWeierstrass L (WeierstrassCoordRing.delta f) z) z := by
  have hopen : IsOpen (L.lattice : Set ℂ)ᶜ := L.isClosed_lattice.isOpen_compl
  have hmem : (L.lattice : Set ℂ)ᶜ ∈ nhds z := hopen.mem_nhds hz
  have hP_deriv : HasDerivAt L.weierstrassP (L.derivWeierstrassP z) z := by
    have h := (L.differentiableOn_weierstrassP.differentiableAt hmem).hasDerivAt
    rwa [L.deriv_weierstrassP] at h
  have hY_deriv := hasDerivAt_half_derivWeierstrassP L A B hg₂ hg₃ hz hdy
  have hp_deriv : HasDerivAt (fun w => f.p.eval (L.weierstrassP w))
      (f.p.derivative.eval (L.weierstrassP z) * L.derivWeierstrassP z) z := by
    have h := (f.p.hasDerivAt_aeval (L.weierstrassP z)).comp z hP_deriv
    simpa [Function.comp_def, Polynomial.aeval_def, Polynomial.eval₂_eq_eval_map, Polynomial.map_id] using h
  have hq_deriv : HasDerivAt (fun w => f.q.eval (L.weierstrassP w))
      (f.q.derivative.eval (L.weierstrassP z) * L.derivWeierstrassP z) z := by
    have h := (f.q.hasDerivAt_aeval (L.weierstrassP z)).comp z hP_deriv
    simpa [Function.comp_def, Polynomial.aeval_def, Polynomial.eval₂_eq_eval_map, Polynomial.map_id] using h
  have hprod_deriv := hY_deriv.fun_mul hq_deriv
  have hsum_deriv := hp_deriv.fun_add hprod_deriv
  have hsq := UniformizationCore.short_weierstrass_eq_of_weierstrassP L A B hg₂ hg₃ z hz
  have hEq : evalWeierstrass L (WeierstrassCoordRing.delta f) z =
      f.p.derivative.eval (L.weierstrassP z) * L.derivWeierstrassP z +
        ((3 * (L.weierstrassP z) ^ 2 + A) * f.q.eval (L.weierstrassP z) +
          L.derivWeierstrassP z / 2 * (f.q.derivative.eval (L.weierstrassP z) * L.derivWeierstrassP z)) := by
    unfold evalWeierstrass WeierstrassCoordRing.delta weierstrassCubic weierstrassCubicDeriv
    simp only [Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_pow, Polynomial.eval_X,
      Polynomial.eval_C, Polynomial.eval_ofNat]
    linear_combination 2 * f.q.derivative.eval (L.weierstrassP z) * (-hsq)
  rw [hEq]
  exact hsum_deriv

end EllipticLog.FormalJetIntertwining
