import Mathlib.Analysis.SpecialFunctions.Elliptic.Weierstrass
import Mathlib.Analysis.Complex.Liouville
import Mathlib.Analysis.Complex.RemovableSingularity
import Mathlib.Tactic

/-!
# Weierstrass `℘`-Function Addition Theorem

Proves on top of Mathlib's `PeriodPair` (`Mathlib.Analysis.SpecialFunctions.Elliptic.Weierstrass`),
`Mathlib.Analysis.Complex.Liouville`, and `Mathlib.Analysis.Complex.RemovableSingularity`:

1. `eq_const_of_doubly_periodic_differentiable`: Every doubly periodic entire function is constant.
2. `weierstrassP_add`: The Weierstrass `℘`-function addition formula:
   `℘(z + v) = ((℘'(z) - ℘'(v)) / (2 (℘(z) - ℘(v))))² - ℘(z) - ℘(v)`.
3. `derivWeierstrassP_add`: The derivative addition formula:
   `℘'(z + v) / 2 = ((℘'(z) - ℘'(v)) / (2 (℘(z) - ℘(v)))) (℘(v) - ℘(z + v)) - ℘'(v) / 2`.
-/

namespace EllipticLog.WeierstrassAddition

open Complex Filter Topology Set

/-! ### 1. Doubly periodic entire functions are constant -/

/-- Every doubly periodic entire function on `ℂ` is constant. -/
theorem eq_const_of_doubly_periodic_differentiable (L : PeriodPair) (f : ℂ → ℂ)
    (hf : Differentiable ℂ f)
    (hper : ∀ ω : L.lattice, ∀ z : ℂ, f (z + ω) = f z) :
    ∀ z : ℂ, f z = f 0 := by
  intro z
  have hbdd : Bornology.IsBounded (Set.range f) :=
    (IsZLattice.isCompact_range_of_periodic L.lattice f hf.continuous
      (fun w l hl => hper ⟨l, hl⟩ w)).isBounded
  exact hf.apply_eq_apply_of_bounded hbdd z 0

/-! ### 2. Connectedness of the complement of a countable set in `ℂ` -/

/-- The complement of a countable subset of `ℂ` is preconnected. -/
private lemma isPreconnected_compl_countable {s : Set ℂ} (hs : s.Countable) :
    IsPreconnected sᶜ := by
  by_cases hne : sᶜ.Nonempty
  · obtain ⟨x₀, hx₀⟩ := hne
    have hpc : IsPathConnected sᶜ := ⟨x₀, hx₀, fun y hy => by
      by_cases hxy : x₀ = y
      · subst hxy; exact JoinedIn.refl hx₀
      have hsub : y - x₀ ≠ 0 := sub_ne_zero.mpr (Ne.symm hxy)
      let m : ℝ → ℂ := fun t => (x₀ + y) / 2 + (t : ℂ) * I * (y - x₀)
      let f₁ : ℂ → ℝ := fun c => ((c - x₀) / (y - x₀)).im / (2 * ((c - x₀) / (y - x₀)).re)
      let f₂ : ℂ → ℝ := fun c => -((c - y) / (y - x₀)).im / (2 * ((c - y) / (y - x₀)).re)
      have hbad : (f₁ '' s ∪ f₂ '' s).Countable := (hs.image f₁).union (hs.image f₂)
      have hnot_univ : f₁ '' s ∪ f₂ '' s ≠ Set.univ := by
        intro huniv
        have hrc : (Set.univ : Set ℝ).Countable := huniv ▸ hbad
        exact not_countable (Set.countable_univ_iff.mp hrc)
      obtain ⟨t, ht⟩ := Set.nonempty_compl.mpr hnot_univ
      rw [Set.mem_compl_iff, Set.mem_union, not_or] at ht
      have hseg1 : segment ℝ x₀ (m t) ⊆ sᶜ := by
        intro c hc hcs
        apply ht.1
        refine ⟨c, hcs, ?_⟩
        rw [segment_eq_image] at hc
        obtain ⟨u, ⟨_, _⟩, rfl⟩ := hc
        have hu_ne : u ≠ 0 := by
          intro hu
          subst hu
          simp only [sub_zero, one_smul, zero_smul, add_zero] at hcs
          exact hx₀ hcs
        have hdiff : ((1 - u) • x₀ + u • m t - x₀) / (y - x₀) =
            (u : ℂ) * (1 / 2 + (t : ℂ) * I) := by
          simp only [m, Complex.real_smul, Complex.ofReal_sub, Complex.ofReal_one]
          field_simp [hsub]
          ring
        simp only [f₁, hdiff]
        have hre : ((u : ℂ) * (1 / 2 + (t : ℂ) * I)).re = u / 2 := by
          simp [Complex.mul_re, Complex.add_re, Complex.ofReal_re, Complex.ofReal_im]; ring
        have him : ((u : ℂ) * (1 / 2 + (t : ℂ) * I)).im = u * t := by
          simp [Complex.mul_im, Complex.add_im, Complex.ofReal_re, Complex.ofReal_im]
        rw [hre, him]
        field_simp [hu_ne]
      have hseg2 : segment ℝ (m t) y ⊆ sᶜ := by
        intro c hc hcs
        apply ht.2
        refine ⟨c, hcs, ?_⟩
        rw [segment_eq_image'] at hc
        obtain ⟨u, ⟨_, _⟩, rfl⟩ := hc
        have hu_ne : 1 - u ≠ 0 := by
          intro hu
          have hu' : u = 1 := by linarith
          subst hu'
          simp only [one_smul, add_sub_cancel] at hcs
          exact hy hcs
        have hdiff : (m t + u • (y - m t) - y) / (y - x₀) =
            ((1 - u : ℝ) : ℂ) * (-(1 / 2) + (t : ℂ) * I) := by
          simp only [m, Complex.real_smul, Complex.ofReal_sub, Complex.ofReal_one]
          field_simp [hsub]
          ring
        simp only [f₂, hdiff]
        have hre : (((1 - u : ℝ) : ℂ) * (-(1 / 2) + (t : ℂ) * I)).re = -(1 - u) / 2 := by
          simp [Complex.mul_re, Complex.add_re, Complex.ofReal_re, Complex.ofReal_im]; ring
        have him : (((1 - u : ℝ) : ℂ) * (-(1 / 2) + (t : ℂ) * I)).im = (1 - u) * t := by
          simp [Complex.mul_im, Complex.add_im, Complex.ofReal_re, Complex.ofReal_im]
        rw [hre, him]
        field_simp [hu_ne]
      have hj1 : JoinedIn sᶜ x₀ (m t) :=
        ((convex_segment x₀ (m t)).isPathConnected ⟨x₀, left_mem_segment ℝ x₀ (m t)⟩).joinedIn
          x₀ (left_mem_segment ℝ x₀ (m t)) (m t) (right_mem_segment ℝ x₀ (m t)) |>.mono hseg1
      have hj2 : JoinedIn sᶜ (m t) y :=
        ((convex_segment (m t) y).isPathConnected ⟨y, right_mem_segment ℝ (m t) y⟩).joinedIn
          (m t) (left_mem_segment ℝ (m t) y) y (right_mem_segment ℝ (m t) y) |>.mono hseg2
      exact hj1.trans hj2⟩
    exact hpc.isConnected.isPreconnected
  · rw [Set.not_nonempty_iff_eq_empty.mp hne]
    exact isPreconnected_empty

private lemma countable_lattice (L : PeriodPair) : (L.lattice : Set ℂ).Countable := by
  have : Countable L.lattice := Equiv.countable_iff L.latticeEquivProd.toEquiv |>.mpr inferInstance
  exact Set.countable_coe_iff.mp this

/-! ### 3. Second derivative of `℘` on `L.latticeᶜ` -/

private lemma hasDerivAt_weierstrassP (L : PeriodPair) {z : ℂ} (hz : z ∉ L.lattice) :
    HasDerivAt L.weierstrassP (L.derivWeierstrassP z) z := by
  have hd : DifferentiableAt ℂ L.weierstrassP z :=
    (L.differentiableOn_weierstrassP z hz).differentiableAt
      (L.isClosed_lattice.isOpen_compl.mem_nhds hz)
  simpa [L.deriv_weierstrassP] using hd.hasDerivAt

private lemma deriv_derivWeierstrassP_eq (L : PeriodPair) {z : ℂ} (hz : z ∉ L.lattice) :
    deriv L.derivWeierstrassP z = 6 * L.weierstrassP z ^ 2 - L.g₂ / 2 := by
  have hne_imp : ∀ w ∉ L.lattice, L.derivWeierstrassP w ≠ 0 →
      deriv L.derivWeierstrassP w = 6 * L.weierstrassP w ^ 2 - L.g₂ / 2 := by
    intro w hw hdw
    have hopen : (L.lattice : Set ℂ)ᶜ ∈ 𝓝 w := L.isClosed_lattice.isOpen_compl.mem_nhds hw
    have heq : (fun u => L.derivWeierstrassP u ^ 2) =ᶠ[𝓝 w]
        (fun u => 4 * L.weierstrassP u ^ 3 - L.g₂ * L.weierstrassP u - L.g₃) := by
      filter_upwards [hopen] with u hu
      exact L.derivWeierstrassP_sq u hu
    have hd1 : HasDerivAt L.weierstrassP (L.derivWeierstrassP w) w :=
      hasDerivAt_weierstrassP L hw
    have hd2 : HasDerivAt L.derivWeierstrassP (deriv L.derivWeierstrassP w) w :=
      ((L.differentiableOn_derivWeierstrassP w hw).differentiableAt hopen).hasDerivAt
    have hL : HasDerivAt (fun u => L.derivWeierstrassP u ^ 2)
        (2 * L.derivWeierstrassP w ^ (2 - 1) * deriv L.derivWeierstrassP w) w := hd2.pow 2
    have hR : HasDerivAt (fun u => 4 * L.weierstrassP u ^ 3 - L.g₂ * L.weierstrassP u - L.g₃)
        (4 * ((3 : ℕ) * L.weierstrassP w ^ (3 - 1) * L.derivWeierstrassP w) -
          L.g₂ * L.derivWeierstrassP w) w :=
      (((hd1.pow 3).const_mul 4).sub (hd1.const_mul L.g₂)).sub_const L.g₃
    have huniq := (hL.congr_of_eventuallyEq heq.symm).unique hR
    have hfac : L.derivWeierstrassP w *
        (deriv L.derivWeierstrassP w - (6 * L.weierstrassP w ^ 2 - L.g₂ / 2)) = 0 := by
      norm_num at huniq
      linear_combination huniq / 2
    exact sub_eq_zero.mp ((mul_eq_zero.mp hfac).resolve_left hdw)
  have hcont_aux : ContinuousAt (fun u : ℂ => u ^ 3 * L.derivWeierstrassPExcept 0 u - 2) 0 := by
    have ha := (L.analyticAt_derivWeierstrassPExcept 0).continuousAt
    fun_prop
  have hval0 : ((0 : ℂ) ^ 3 * L.derivWeierstrassPExcept 0 0 - 2) ≠ 0 := by norm_num
  have hnz_nhds : ∀ᶠ u in 𝓝 (0 : ℂ), u ^ 3 * L.derivWeierstrassPExcept 0 u - 2 ≠ 0 :=
    hcont_aux.eventually_ne hval0
  have hmem : ((L.lattice : Set ℂ) \ {0})ᶜ ∩
      {u : ℂ | u ^ 3 * L.derivWeierstrassPExcept 0 u - 2 ≠ 0} ∈ 𝓝 (0 : ℂ) :=
    Filter.inter_mem (L.compl_lattice_sdiff_singleton_mem_nhds 0) hnz_nhds
  obtain ⟨r, hr0, hr_sub⟩ := Metric.nhds_basis_ball.mem_iff.mp hmem
  let z₀ : ℂ := (r / 2 : ℝ)
  have hz₀_ne : z₀ ≠ 0 := Complex.ofReal_ne_zero.mpr (by linarith)
  have hz₀_ball : z₀ ∈ Metric.ball (0 : ℂ) r := by
    simp only [Metric.mem_ball, dist_zero_right, z₀, Complex.norm_real, Real.norm_eq_abs,
      abs_of_pos (half_pos hr0)]
    linarith
  have hz₀_not_lat : z₀ ∉ L.lattice := by
    have h1 := (hr_sub hz₀_ball).1
    simp only [Set.mem_compl_iff, Set.mem_sdiff, Set.mem_singleton_iff, not_and, not_not] at h1
    intro hmem_lat
    exact hz₀_ne (h1 hmem_lat)
  have hEv : deriv L.derivWeierstrassP =ᶠ[𝓝 z₀] (fun u => 6 * L.weierstrassP u ^ 2 - L.g₂ / 2) := by
    have hball_mem : Metric.ball (0 : ℂ) r \ {0} ∈ 𝓝 z₀ :=
      (Metric.isOpen_ball.sdiff isClosed_singleton).mem_nhds ⟨hz₀_ball, hz₀_ne⟩
    filter_upwards [hball_mem] with u ⟨hu_ball, hu_ne⟩
    have hu_ne' : u ≠ 0 := Set.mem_singleton_iff.not.mp hu_ne
    have hu_not_lat : u ∉ L.lattice := by
      have h1 := (hr_sub hu_ball).1
      simp only [Set.mem_compl_iff, Set.mem_sdiff, Set.mem_singleton_iff, not_and, not_not] at h1
      intro hm; exact hu_ne' (h1 hm)
    have hmul_ne : u ^ 3 * L.derivWeierstrassP u ≠ 0 := by
      have h2 := (hr_sub hu_ball).2
      have hdef := L.derivWeierstrassPExcept_sub 0 u
      simp only [ZeroMemClass.coe_zero, sub_zero] at hdef
      rw [← hdef]
      have : u ^ 3 * (L.derivWeierstrassPExcept 0 u - 2 / u ^ 3) =
          u ^ 3 * L.derivWeierstrassPExcept 0 u - 2 := by
        field_simp [hu_ne']
      rw [this]
      exact h2
    exact hne_imp u hu_not_lat (right_ne_zero_of_mul hmul_ne)
  have hA1 : AnalyticOnNhd ℂ (deriv L.derivWeierstrassP) (L.lattice : Set ℂ)ᶜ :=
    fun w hw => (L.analyticOnNhd_derivWeierstrassP w hw).deriv
  have hA2 : AnalyticOnNhd ℂ (fun u => 6 * L.weierstrassP u ^ 2 - L.g₂ / 2) (L.lattice : Set ℂ)ᶜ :=
    fun w hw => by
      have := L.analyticOnNhd_weierstrassP w hw
      fun_prop
  have hconn : IsPreconnected (L.lattice : Set ℂ)ᶜ :=
    isPreconnected_compl_countable (countable_lattice L)
  exact hA1.eqOn_of_preconnected_of_eventuallyEq hA2 hconn hz₀_not_lat hEv hz

private lemma hasDerivAt_derivWeierstrassP (L : PeriodPair) {z : ℂ} (hz : z ∉ L.lattice) :
    HasDerivAt L.derivWeierstrassP (6 * L.weierstrassP z ^ 2 - L.g₂ / 2) z := by
  have hd : DifferentiableAt ℂ L.derivWeierstrassP z :=
    (L.differentiableOn_derivWeierstrassP z hz).differentiableAt
      (L.isClosed_lattice.isOpen_compl.mem_nhds hz)
  rw [← deriv_derivWeierstrassP_eq L hz]
  exact hd.hasDerivAt

/-! ### 4. Pure algebraic differential identities for the addition formula -/

private lemma alg_dg {x y x₀ y₀ g₂ g₃ : ℂ} (hx : x ≠ x₀)
    (hy : y ^ 2 = 4 * x ^ 3 - g₂ * x - g₃)
    (hy₀ : y₀ ^ 2 = 4 * x₀ ^ 3 - g₂ * x₀ - g₃) :
    let lam := (y - y₀) / (2 * (x - x₀))
    let g := lam ^ 2 - x - x₀
    let lam' := ((6 * x ^ 2 - g₂ / 2) * (x - x₀) - (y - y₀) * y) / (2 * (x - x₀) ^ 2)
    2 * lam * lam' - y = 2 * lam * (x₀ - g) - y₀ := by
  intro lam g lam'
  have hx' : x - x₀ ≠ 0 := sub_ne_zero.mpr hx
  dsimp only [lam, g, lam']
  field_simp [hx']
  linear_combination -(y - y₀) * (hy - hy₀)

private lemma alg_ddg {x y x₀ y₀ g₂ g₃ : ℂ} (hx : x ≠ x₀)
    (hy : y ^ 2 = 4 * x ^ 3 - g₂ * x - g₃)
    (hy₀ : y₀ ^ 2 = 4 * x₀ ^ 3 - g₂ * x₀ - g₃) :
    let lam := (y - y₀) / (2 * (x - x₀))
    let g := lam ^ 2 - x - x₀
    let lam' := ((6 * x ^ 2 - g₂ / 2) * (x - x₀) - (y - y₀) * y) / (2 * (x - x₀) ^ 2)
    2 * lam' * (x₀ - g) - 2 * lam * (2 * lam * (x₀ - g) - y₀) = 6 * g ^ 2 - g₂ / 2 := by
  intro lam g lam'
  have hx' : x - x₀ ≠ 0 := sub_ne_zero.mpr hx
  dsimp only [lam, g, lam']
  field_simp [hx']
  linear_combination
    2 * (-g₂ * x₀ - g₃ - 12 * x ^ 2 * x₀ + 24 * x * x₀ ^ 2 - 8 * x₀ ^ 3 + y ^ 2 - 2 * y * y₀) * hy +
    2 * (g₂ * x + g₃ - 4 * x ^ 3 + 12 * x ^ 2 * x₀ - 24 * x * x₀ ^ 2 + 12 * x₀ ^ 3 + 2 * y * y₀ - y₀ ^ 2) * hy₀

/-! ### 5. Uniqueness of analytic solutions to `u'' = 6 u² - c` -/

private lemma analytic_ode_unique {f h : ℂ → ℂ} {c : ℂ}
    (hf : AnalyticAt ℂ f 0) (hh : AnalyticAt ℂ h 0)
    (h0 : f 0 = h 0) (h1 : deriv f 0 = deriv h 0)
    (hf2 : iteratedDeriv 2 f =ᶠ[𝓝 0] fun z => 6 * f z ^ 2 - c)
    (hh2 : iteratedDeriv 2 h =ᶠ[𝓝 0] fun z => 6 * h z ^ 2 - c) :
    f =ᶠ[𝓝 0] h := by
  have hiter : ∀ n : ℕ, iteratedDeriv n f 0 = iteratedDeriv n h 0 := by
    intro n
    induction n using Nat.strong_induction_on with
    | h n ih =>
      match n with
      | 0 => simpa using h0
      | 1 => simpa using h1
      | k + 2 =>
        have hfk : iteratedDeriv (k + 2) f 0 = iteratedDeriv k (fun z => 6 * f z ^ 2 - c) 0 := by
          have hcomp : iteratedDeriv (k + 2) f = iteratedDeriv k (iteratedDeriv 2 f) := by
            simp only [iteratedDeriv_eq_iterate, Function.iterate_add_apply]
          rw [hcomp]
          exact hf2.iteratedDeriv_eq k
        have hhk : iteratedDeriv (k + 2) h 0 = iteratedDeriv k (fun z => 6 * h z ^ 2 - c) 0 := by
          have hcomp : iteratedDeriv (k + 2) h = iteratedDeriv k (iteratedDeriv 2 h) := by
            simp only [iteratedDeriv_eq_iterate, Function.iterate_add_apply]
          rw [hcomp]
          exact hh2.iteratedDeriv_eq k
        rw [hfk, hhk]
        have hfcd : ContDiffAt ℂ k f 0 := hf.contDiffAt.of_le le_top
        have hhcd : ContDiffAt ℂ k h 0 := hh.contDiffAt.of_le le_top
        have hsq : ∀ (u : ℂ → ℂ), (fun z => 6 * u z ^ 2 - c) =
            (fun z => (6 : ℂ) * (u z * u z) - c) := by
          intro u; ext z; ring
        rw [hsq f, hsq h]
        rw [iteratedDeriv_fun_sub (contDiffAt_const.mul (hfcd.mul hfcd)) contDiffAt_const,
            iteratedDeriv_fun_sub (contDiffAt_const.mul (hhcd.mul hhcd)) contDiffAt_const]
        congr 1
        rw [iteratedDeriv_const_mul_field, iteratedDeriv_const_mul_field]
        congr 1
        rw [iteratedDeriv_fun_mul hfcd hfcd, iteratedDeriv_fun_mul hhcd hhcd]
        refine Finset.sum_congr rfl fun i hi => ?_
        have hi_le : i ≤ k := Nat.le_of_lt_succ (Finset.mem_range.mp hi)
        have hki_le : k - i ≤ k := Nat.sub_le k i
        rw [ih i (by omega), ih (k - i) (by omega)]
  have hsub_zero : ∀ n : ℕ, iteratedDeriv n (f - h) 0 = 0 := by
    intro n
    have hfcd : ContDiffAt ℂ n f 0 := hf.contDiffAt.of_le le_top
    have hhcd : ContDiffAt ℂ n h 0 := hh.contDiffAt.of_le le_top
    change iteratedDeriv n (fun z => f z - h z) 0 = 0
    rw [iteratedDeriv_fun_sub hfcd hhcd, hiter n, sub_self]
  have hord : analyticOrderAt (f - h) 0 = ⊤ := by
    by_contra hne
    obtain ⟨m, hm⟩ := ENat.ne_top_iff_exists.mp hne
    have hle : ((m + 1 : ℕ) : ℕ∞) ≤ analyticOrderAt (f - h) 0 :=
      (natCast_le_analyticOrderAt_iff_iteratedDeriv_eq_zero (hf.sub hh)).mpr
        (fun i _ => hsub_zero i)
    rw [← hm] at hle
    exact Nat.not_succ_le_self m (Nat.cast_le.mp hle)
  have hev0 : ∀ᶠ z in 𝓝 (0 : ℂ), (f - h) z = 0 := analyticOrderAt_eq_top.mp hord
  filter_upwards [hev0] with z hz
  exact sub_eq_zero.mp hz

/-! ### 6. Derivatives of the addition-formula RHS -/

private lemma hasDerivAt_addRhs (L : PeriodPair) (v : ℂ) (hv : v ∉ L.lattice)
    {z : ℂ} (hz : z ∉ L.lattice) (hneq : L.weierstrassP z ≠ L.weierstrassP v) :
    let lam := fun w => (L.derivWeierstrassP w - L.derivWeierstrassP v) /
      (2 * (L.weierstrassP w - L.weierstrassP v))
    let g := fun w => lam w ^ 2 - L.weierstrassP w - L.weierstrassP v
    HasDerivAt g (2 * lam z * (L.weierstrassP v - g z) - L.derivWeierstrassP v) z := by
  intro lam g
  have hsub_ne : L.weierstrassP z - L.weierstrassP v ≠ 0 := sub_ne_zero.mpr hneq
  have hden_ne : 2 * (L.weierstrassP z - L.weierstrassP v) ≠ 0 :=
    mul_ne_zero (by norm_num) hsub_ne
  have hdx : HasDerivAt L.weierstrassP (L.derivWeierstrassP z) z :=
    hasDerivAt_weierstrassP L hz
  have hdy : HasDerivAt L.derivWeierstrassP (6 * L.weierstrassP z ^ 2 - L.g₂ / 2) z :=
    hasDerivAt_derivWeierstrassP L hz
  have hnum : HasDerivAt (fun w => L.derivWeierstrassP w - L.derivWeierstrassP v)
      (6 * L.weierstrassP z ^ 2 - L.g₂ / 2) z := hdy.sub_const _
  have hden : HasDerivAt (fun w => 2 * (L.weierstrassP w - L.weierstrassP v))
      (2 * L.derivWeierstrassP z) z := (hdx.sub_const _).const_mul 2
  have hlam : HasDerivAt lam
      (((6 * L.weierstrassP z ^ 2 - L.g₂ / 2) * (2 * (L.weierstrassP z - L.weierstrassP v)) -
        (L.derivWeierstrassP z - L.derivWeierstrassP v) * (2 * L.derivWeierstrassP z)) /
        (2 * (L.weierstrassP z - L.weierstrassP v)) ^ 2) z :=
    hnum.div hden hden_ne
  have hlam' : HasDerivAt lam
      (((6 * L.weierstrassP z ^ 2 - L.g₂ / 2) * (L.weierstrassP z - L.weierstrassP v) -
        (L.derivWeierstrassP z - L.derivWeierstrassP v) * L.derivWeierstrassP z) /
        (2 * (L.weierstrassP z - L.weierstrassP v) ^ 2)) z := by
    convert hlam using 1
    field_simp [hsub_ne]
  have hg : HasDerivAt g
      (2 * lam z ^ (2 - 1) *
        (((6 * L.weierstrassP z ^ 2 - L.g₂ / 2) * (L.weierstrassP z - L.weierstrassP v) -
          (L.derivWeierstrassP z - L.derivWeierstrassP v) * L.derivWeierstrassP z) /
          (2 * (L.weierstrassP z - L.weierstrassP v) ^ 2)) -
        L.derivWeierstrassP z) z := ((hlam'.pow 2).sub hdx).sub_const _
  convert hg using 1
  simp only [Nat.reduceSub, pow_one]
  exact (alg_dg hneq (L.derivWeierstrassP_sq z hz) (L.derivWeierstrassP_sq v hv)).symm

private lemma hasDerivAt_deriv_addRhs (L : PeriodPair) (v : ℂ) (hv : v ∉ L.lattice)
    {z : ℂ} (hz : z ∉ L.lattice) (hneq : L.weierstrassP z ≠ L.weierstrassP v) :
    let lam := fun w => (L.derivWeierstrassP w - L.derivWeierstrassP v) /
      (2 * (L.weierstrassP w - L.weierstrassP v))
    let g := fun w => lam w ^ 2 - L.weierstrassP w - L.weierstrassP v
    HasDerivAt (fun w => 2 * lam w * (L.weierstrassP v - g w) - L.derivWeierstrassP v)
      (6 * g z ^ 2 - L.g₂ / 2) z := by
  intro lam g
  have hsub_ne : L.weierstrassP z - L.weierstrassP v ≠ 0 := sub_ne_zero.mpr hneq
  have hden_ne : 2 * (L.weierstrassP z - L.weierstrassP v) ≠ 0 :=
    mul_ne_zero (by norm_num) hsub_ne
  have hdx : HasDerivAt L.weierstrassP (L.derivWeierstrassP z) z :=
    hasDerivAt_weierstrassP L hz
  have hdy : HasDerivAt L.derivWeierstrassP (6 * L.weierstrassP z ^ 2 - L.g₂ / 2) z :=
    hasDerivAt_derivWeierstrassP L hz
  have hlam : HasDerivAt lam
      (((6 * L.weierstrassP z ^ 2 - L.g₂ / 2) * (L.weierstrassP z - L.weierstrassP v) -
        (L.derivWeierstrassP z - L.derivWeierstrassP v) * L.derivWeierstrassP z) /
        (2 * (L.weierstrassP z - L.weierstrassP v) ^ 2)) z := by
    convert (hdy.sub_const _).div ((hdx.sub_const _).const_mul 2) hden_ne using 1
    field_simp [hsub_ne]
  have hdg : HasDerivAt g (2 * lam z * (L.weierstrassP v - g z) - L.derivWeierstrassP v) z :=
    hasDerivAt_addRhs L v hv hz hneq
  have hprod := (hlam.const_mul 2).mul (hdg.const_sub (L.weierstrassP v))
  have hres := hprod.sub_const (L.derivWeierstrassP v)
  convert hres using 1
  have halg := alg_ddg hneq (L.derivWeierstrassP_sq z hz) (L.derivWeierstrassP_sq v hv)
  dsimp only [lam, g] at halg ⊢
  linear_combination -halg

/-! ### 7. Local equality near `0` and global Weierstrass `℘`-function addition theorem -/

private lemma weierstrassP_add_punct_nhds (L : PeriodPair) (v : ℂ) (hv : v ∉ L.lattice) :
    ∀ᶠ w in 𝓝[≠] (0 : ℂ),
      w ∉ L.lattice ∧ w + v ∉ L.lattice ∧ L.weierstrassP w ≠ L.weierstrassP v ∧
        L.weierstrassP (w + v) =
          ((L.derivWeierstrassP w - L.derivWeierstrassP v) /
            (2 * (L.weierstrassP w - L.weierstrassP v))) ^ 2 -
          L.weierstrassP w - L.weierstrassP v := by
  let P₀ : ℂ → ℂ := L.weierstrassPExcept 0
  let Q₀ : ℂ → ℂ := L.derivWeierstrassPExcept 0
  let A : ℂ → ℂ := fun w => P₀ w - L.weierstrassP v
  let B : ℂ → ℂ := fun w => Q₀ w - L.derivWeierstrassP v
  let num : ℂ → ℂ := fun w =>
    -w * B w + w ^ 4 * B w ^ 2 / 4 - (P₀ w + L.weierstrassP v) -
      (2 * A w + w ^ 2 * A w ^ 2) * (1 + w ^ 2 * (P₀ w + L.weierstrassP v))
  let den : ℂ → ℂ := fun w => (1 + w ^ 2 * A w) ^ 2
  let gtilde : ℂ → ℂ := fun w => num w / den w
  let lam : ℂ → ℂ := fun w => (L.derivWeierstrassP w - L.derivWeierstrassP v) /
    (2 * (L.weierstrassP w - L.weierstrassP v))
  let g : ℂ → ℂ := fun w => lam w ^ 2 - L.weierstrassP w - L.weierstrassP v
  let h : ℂ → ℂ := fun w => L.weierstrassP (w + v)
  have hP₀0 : P₀ 0 = 0 := L.weierstrassPExcept_zero 0
  have hQ₀0 : Q₀ 0 = 0 := by
    have h0 := L.iteratedDeriv_derivWeierstrassPExcept_self 0 (n := 0)
    simp only [iteratedDeriv_zero, zero_add, Nat.factorial_two, Nat.cast_ofNat,
      L.sumInvPow_zero, L.G_eq_zero_of_odd 3 (by decide), mul_zero] at h0
    exact h0
  have hP₀_an : AnalyticAt ℂ P₀ 0 := L.analyticAt_weierstrassPExcept 0
  have hQ₀_an : AnalyticAt ℂ Q₀ 0 := L.analyticAt_derivWeierstrassPExcept 0
  have hP₀_deriv : HasDerivAt P₀ 0 0 := by
    have hd := hP₀_an.differentiableAt.hasDerivAt
    have hder : deriv P₀ 0 = 0 := by
      rw [L.deriv_weierstrassPExcept_same 0]
      exact hQ₀0
    rwa [hder] at hd
  have hQ₀_deriv : HasDerivAt Q₀ (deriv Q₀ 0) 0 := hQ₀_an.differentiableAt.hasDerivAt
  have hA_an : AnalyticAt ℂ A 0 := hP₀_an.sub analyticAt_const
  have hB_an : AnalyticAt ℂ B 0 := hQ₀_an.sub analyticAt_const
  have hden0 : den 0 = 1 := by simp [den]
  have hgtilde_an : AnalyticAt ℂ gtilde 0 := by
    have hnum_an : AnalyticAt ℂ num 0 := by
      dsimp only [num]
      fun_prop
    have hden_an : AnalyticAt ℂ den 0 := by
      dsimp only [den]
      fun_prop
    exact hnum_an.div hden_an (by rw [hden0]; exact one_ne_zero)
  have hgtilde0 : gtilde 0 = L.weierstrassP v := by
    simp only [gtilde, num, den, A, B, hP₀0]
    ring
  have hgtilde_deriv : deriv gtilde 0 = L.derivWeierstrassP v := by
    have hA_d : HasDerivAt A 0 0 := hP₀_deriv.sub_const (L.weierstrassP v)
    have hB_d : HasDerivAt B (deriv Q₀ 0) 0 := hQ₀_deriv.sub_const (L.derivWeierstrassP v)
    have hB0 : B 0 = -L.derivWeierstrassP v := by simp [B, hQ₀0]
    have ht1 : HasDerivAt (fun w => -w * B w) (-B 0) 0 := by
      have h1 : HasDerivAt (fun w : ℂ => -w) (-1) 0 := (hasDerivAt_id (0 : ℂ)).neg
      convert h1.fun_mul hB_d using 1
      ring
    have ht2 : HasDerivAt (fun w => w ^ 4 * B w ^ 2 / 4) 0 0 := by
      have h1 : HasDerivAt (fun w : ℂ => w ^ 4) 0 0 := by
        convert (hasDerivAt_id (0 : ℂ)).fun_pow 4 using 1
        simp only [id_eq]; norm_num
      convert (h1.fun_mul (hB_d.fun_pow 2)).div_const 4 using 1
      ring
    have ht3 : HasDerivAt (fun w => P₀ w + L.weierstrassP v) 0 0 :=
      hP₀_deriv.add_const (L.weierstrassP v)
    have hw2 : HasDerivAt (fun w : ℂ => w ^ 2) 0 0 := by
      convert (hasDerivAt_id (0 : ℂ)).fun_pow 2 using 1
      simp only [id_eq]; norm_num
    have ht4a : HasDerivAt (fun w => 2 * A w + w ^ 2 * A w ^ 2) 0 0 := by
      convert (hA_d.const_mul 2).fun_add (hw2.fun_mul (hA_d.fun_pow 2)) using 1
      ring
    have ht4b : HasDerivAt (fun w => 1 + w ^ 2 * (P₀ w + L.weierstrassP v)) 0 0 := by
      convert (hw2.fun_mul ht3).const_add 1 using 1
      ring
    have ht4 : HasDerivAt (fun w => (2 * A w + w ^ 2 * A w ^ 2) *
        (1 + w ^ 2 * (P₀ w + L.weierstrassP v))) 0 0 := by
      convert ht4a.fun_mul ht4b using 1
      ring
    have hnum_d : HasDerivAt num (L.derivWeierstrassP v) 0 := by
      convert ((ht1.fun_add ht2).fun_sub ht3).fun_sub ht4 using 1
      rw [hB0]; ring
    have hden_d : HasDerivAt den 0 0 := by
      have h1 : HasDerivAt (fun w => 1 + w ^ 2 * A w) 0 0 := by
        convert (hw2.fun_mul hA_d).const_add 1 using 1
        ring
      convert h1.fun_pow 2 using 1
      ring
    have hdiv : HasDerivAt gtilde (L.derivWeierstrassP v) 0 := by
      convert hnum_d.fun_div hden_d (by rw [hden0]; exact one_ne_zero) using 1
      rw [hden0]; ring
    exact hdiv.deriv
  have hden_ne_nhds : ∀ᶠ w in 𝓝 (0 : ℂ), 1 + w ^ 2 * A w ≠ 0 := by
    have hc : ContinuousAt (fun w => 1 + w ^ 2 * A w) 0 :=
      (analyticAt_const.add ((analyticAt_id.pow 2).mul hA_an)).continuousAt
    exact hc.eventually_ne (by simp)
  have hnhds_punct : ∀ᶠ w in 𝓝[≠] (0 : ℂ),
      w ∉ L.lattice ∧ w + v ∉ L.lattice ∧ L.weierstrassP w ≠ L.weierstrassP v ∧ gtilde w = g w := by
    have h1 : ∀ᶠ w in 𝓝 (0 : ℂ), w ∈ ((L.lattice : Set ℂ) \ {0})ᶜ :=
      L.compl_lattice_sdiff_singleton_mem_nhds 0
    have h2 : ∀ᶠ w in 𝓝 (0 : ℂ), w + v ∉ L.lattice := by
      have hc : ContinuousAt (fun w : ℂ => w + v) 0 := continuousAt_id.add continuousAt_const
      exact hc.eventually (L.isClosed_lattice.isOpen_compl.mem_nhds (by simpa using hv))
    filter_upwards [self_mem_nhdsWithin, mem_nhdsWithin_of_mem_nhds h1,
      mem_nhdsWithin_of_mem_nhds h2, mem_nhdsWithin_of_mem_nhds hden_ne_nhds] with w hw0 hw1 hw2 hw3
    have hw_ne : w ≠ 0 := hw0
    have hw_lat : w ∉ L.lattice := by
      simp only [Set.mem_compl_iff, Set.mem_sdiff, Set.mem_singleton_iff, not_and, not_not] at hw1
      intro hm; exact hw_ne (hw1 hm)
    have hPdef : L.weierstrassP w = P₀ w + 1 / w ^ 2 := by
      have := L.weierstrassPExcept_add 0 w
      simp only [ZeroMemClass.coe_zero, sub_zero, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true,
        zero_pow, div_zero, sub_zero] at this
      exact this.symm
    have hQdef : L.derivWeierstrassP w = Q₀ w - 2 / w ^ 3 := by
      have := L.derivWeierstrassPExcept_sub 0 w
      simp only [ZeroMemClass.coe_zero, sub_zero] at this
      exact this.symm
    have hw_neq : L.weierstrassP w ≠ L.weierstrassP v := by
      rw [hPdef]
      intro heq
      apply hw3
      have : w ^ 2 * (P₀ w + 1 / w ^ 2 - L.weierstrassP v) = 1 + w ^ 2 * A w := by
        dsimp only [A]
        field_simp [hw_ne]
        ring
      rw [← this, sub_eq_zero.mpr heq, mul_zero]
    refine ⟨hw_lat, hw2, hw_neq, ?_⟩
    have hden_g : L.weierstrassP w - L.weierstrassP v = (1 + w ^ 2 * A w) / w ^ 2 := by
      rw [hPdef]; dsimp only [A]; field_simp [hw_ne]; ring
    have hnum_g : L.derivWeierstrassP w - L.derivWeierstrassP v = (-2 + w ^ 3 * B w) / w ^ 3 := by
      rw [hQdef]; dsimp only [B]; field_simp [hw_ne]; ring
    dsimp only [gtilde, num, den, g, lam]
    rw [hden_g, hnum_g, hPdef]
    field_simp [hw_ne, hw3]
    ring
  have hgtilde_ode_punct : ∀ᶠ w in 𝓝[≠] (0 : ℂ),
      iteratedDeriv 2 gtilde w = 6 * gtilde w ^ 2 - L.g₂ / 2 := by
    have hnhds' := hnhds_punct
    rw [eventually_nhdsWithin_iff] at hnhds'
    obtain ⟨δ, hδ0, hδ⟩ := Metric.nhds_basis_ball.mem_iff.mp hnhds'
    rw [eventually_nhdsWithin_iff, Metric.nhds_basis_ball.eventually_iff]
    refine ⟨δ, hδ0, fun w hw_ball hw_ne => ?_⟩
    have hball_nhds : Metric.ball (0 : ℂ) δ \ {0} ∈ 𝓝 w :=
      (Metric.isOpen_ball.sdiff isClosed_singleton).mem_nhds ⟨hw_ball, hw_ne⟩
    have heq_g : gtilde =ᶠ[𝓝 w] g := by
      filter_upwards [hball_nhds] with u ⟨hu_b, hu_ne⟩
      exact (hδ hu_b (Set.mem_singleton_iff.not.mp hu_ne)).2.2.2
    have hdg_ev : deriv gtilde =ᶠ[𝓝 w]
        (fun u => 2 * lam u * (L.weierstrassP v - g u) - L.derivWeierstrassP v) := by
      have heq_d : deriv gtilde =ᶠ[𝓝 w] deriv g := heq_g.deriv
      filter_upwards [heq_d, hball_nhds] with u hu_d ⟨hu_b, hu_ne⟩
      have hu := hδ hu_b (Set.mem_singleton_iff.not.mp hu_ne)
      rw [hu_d, (hasDerivAt_addRhs L v hv hu.1 hu.2.2.1).deriv]
    have hw := hδ hw_ball hw_ne
    have hdd := (hasDerivAt_deriv_addRhs L v hv hw.1 hw.2.2.1).congr_of_eventuallyEq hdg_ev
    have hiter2 : iteratedDeriv 2 gtilde w = deriv (deriv gtilde) w := by
      simp [iteratedDeriv_succ]
    rw [hiter2, hdd.deriv, hw.2.2.2]
  have hgtilde_ode : iteratedDeriv 2 gtilde =ᶠ[𝓝 0] (fun w => 6 * gtilde w ^ 2 - L.g₂ / 2) := by
    have hc1 : ContinuousAt (iteratedDeriv 2 gtilde) 0 := by
      have h2 : iteratedDeriv 2 gtilde = deriv (deriv gtilde) := by
        ext u; simp [iteratedDeriv_succ]
      rw [h2]
      exact hgtilde_an.deriv.deriv.continuousAt
    have hc2 : ContinuousAt (fun w => 6 * gtilde w ^ 2 - L.g₂ / 2) 0 := by
      have : AnalyticAt ℂ (fun w => 6 * gtilde w ^ 2 - L.g₂ / 2) 0 := by fun_prop
      exact this.continuousAt
    have h0_eq : iteratedDeriv 2 gtilde 0 = 6 * gtilde 0 ^ 2 - L.g₂ / 2 := by
      have hlim1 : Tendsto (iteratedDeriv 2 gtilde) (𝓝[≠] 0) (𝓝 (iteratedDeriv 2 gtilde 0)) :=
        hc1.tendsto.mono_left nhdsWithin_le_nhds
      have hlim2 : Tendsto (fun w => 6 * gtilde w ^ 2 - L.g₂ / 2) (𝓝[≠] 0)
          (𝓝 (6 * gtilde 0 ^ 2 - L.g₂ / 2)) :=
        hc2.tendsto.mono_left nhdsWithin_le_nhds
      exact tendsto_nhds_unique hlim1 (hlim2.congr' (hgtilde_ode_punct.mono fun _ hw => hw.symm))
    rw [eventually_nhdsWithin_iff] at hgtilde_ode_punct
    filter_upwards [hgtilde_ode_punct] with w hw
    by_cases hw0 : w = 0
    · subst hw0; exact h0_eq
    · exact hw hw0
  have hh_an : AnalyticAt ℂ h 0 := by
    have htrans : AnalyticAt ℂ (fun w : ℂ => w + v) 0 := analyticAt_id.fun_add analyticAt_const
    exact (L.analyticOnNhd_weierstrassP (0 + v) (by simpa using hv)).fun_comp (f := fun w => w + v) htrans
  have hh0 : h 0 = L.weierstrassP v := by simp [h]
  have hh_deriv : deriv h 0 = L.derivWeierstrassP v := by
    have hd1 : HasDerivAt (fun w : ℂ => w + v) 1 0 := (hasDerivAt_id (0 : ℂ)).add_const v
    have hd2 : HasDerivAt L.weierstrassP (L.derivWeierstrassP (0 + v)) (0 + v) :=
      hasDerivAt_weierstrassP L (by simpa using hv)
    simpa [h, Function.comp_def] using (hd2.comp (0 : ℂ) hd1).deriv
  have hh_ode : iteratedDeriv 2 h =ᶠ[𝓝 0] (fun w => 6 * h w ^ 2 - L.g₂ / 2) := by
    have hopen : ∀ᶠ w in 𝓝 (0 : ℂ), w + v ∉ L.lattice := by
      have hc : ContinuousAt (fun w : ℂ => w + v) 0 := continuousAt_id.add continuousAt_const
      exact hc.eventually (L.isClosed_lattice.isOpen_compl.mem_nhds (by simpa using hv))
    have hdh : deriv h =ᶠ[𝓝 0] (fun w => L.derivWeierstrassP (w + v)) := by
      filter_upwards [hopen] with w hw
      have hd1 : HasDerivAt (fun u : ℂ => u + v) 1 w := (hasDerivAt_id w).add_const v
      have hd2 : HasDerivAt L.weierstrassP (L.derivWeierstrassP (w + v)) (w + v) :=
        hasDerivAt_weierstrassP L hw
      simpa [h, Function.comp_def] using (hd2.comp w hd1).deriv
    filter_upwards [hopen, hdh.deriv] with w hw hdd
    have hiter2 : iteratedDeriv 2 h w = deriv (deriv h) w := by simp [iteratedDeriv_succ]
    rw [hiter2, hdd]
    have hd1 : HasDerivAt (fun u : ℂ => u + v) 1 w := (hasDerivAt_id w).add_const v
    have hd2 : HasDerivAt L.derivWeierstrassP (6 * L.weierstrassP (w + v) ^ 2 - L.g₂ / 2) (w + v) :=
      hasDerivAt_derivWeierstrassP L hw
    simpa [h, Function.comp_def] using (hd2.comp w hd1).deriv
  have hlocal : gtilde =ᶠ[𝓝 0] h :=
    analytic_ode_unique hgtilde_an hh_an (hgtilde0.trans hh0.symm)
      (hgtilde_deriv.trans hh_deriv.symm) hgtilde_ode hh_ode
  filter_upwards [hnhds_punct, mem_nhdsWithin_of_mem_nhds hlocal] with w hw hloc
  exact ⟨hw.1, hw.2.1, hw.2.2.1, hloc.symm.trans hw.2.2.2⟩

/-- The Weierstrass `℘`-function addition theorem: for `z, v ∉ L.lattice` with
    `z + v ∉ L.lattice` and `℘(z) ≠ ℘(v)`,
    `℘(z + v) = ((℘'(z) - ℘'(v)) / (2 (℘(z) - ℘(v))))² - ℘(z) - ℘(v)`. -/
theorem weierstrassP_add (L : PeriodPair) (z v : ℂ)
    (hz : z ∉ L.lattice) (hv : v ∉ L.lattice) (hzv : z + v ∉ L.lattice)
    (hneq : L.weierstrassP z ≠ L.weierstrassP v) :
    L.weierstrassP (z + v) =
      ((L.derivWeierstrassP z - L.derivWeierstrassP v) /
        (2 * (L.weierstrassP z - L.weierstrassP v))) ^ 2 -
      L.weierstrassP z - L.weierstrassP v := by
  let G : ℂ → ℂ := fun w =>
    (L.weierstrassP (w + v) + L.weierstrassP w + L.weierstrassP v) *
      (2 * (L.weierstrassP w - L.weierstrassP v)) ^ 2 -
      (L.derivWeierstrassP w - L.derivWeierstrassP v) ^ 2
  let S : Set ℂ := (L.lattice : Set ℂ) ∪ (fun l => l - v) '' (L.lattice : Set ℂ)
  have hS_cnt : S.Countable :=
    (countable_lattice L).union ((countable_lattice L).image _)
  have hΩ_conn : IsPreconnected Sᶜ := isPreconnected_compl_countable hS_cnt
  have hG_an : AnalyticOnNhd ℂ G Sᶜ := by
    intro w hw
    have hw_lat : w ∉ L.lattice := fun hm => hw (Or.inl hm)
    have hwv_lat : w + v ∉ L.lattice := fun hm =>
      hw (Or.inr ⟨w + v, hm, by ring⟩)
    have ha1 : AnalyticAt ℂ (fun u => L.weierstrassP (u + v)) w :=
      (L.analyticOnNhd_weierstrassP (w + v) hwv_lat).fun_comp (f := fun u => u + v)
        (analyticAt_id.fun_add analyticAt_const)
    have ha2 : AnalyticAt ℂ L.weierstrassP w := L.analyticOnNhd_weierstrassP w hw_lat
    have ha3 : AnalyticAt ℂ L.derivWeierstrassP w := L.analyticOnNhd_derivWeierstrassP w hw_lat
    dsimp only [G]
    fun_prop
  have hG_punct : ∀ᶠ w in 𝓝[≠] (0 : ℂ), w ∈ Sᶜ ∧ G w = 0 := by
    filter_upwards [weierstrassP_add_punct_nhds L v hv] with w hw
    have hwS : w ∈ Sᶜ := by
      rintro (hm | ⟨l, hl, rfl⟩)
      · exact hw.1 hm
      · exact hw.2.1 (by simpa using hl)
    refine ⟨hwS, ?_⟩
    have hden_ne : 2 * (L.weierstrassP w - L.weierstrassP v) ≠ 0 :=
      mul_ne_zero (by norm_num) (sub_ne_zero.mpr hw.2.2.1)
    dsimp only [G]
    rw [hw.2.2.2]
    have hsimp : ((L.derivWeierstrassP w - L.derivWeierstrassP v) /
        (2 * (L.weierstrassP w - L.weierstrassP v))) ^ 2 - L.weierstrassP w - L.weierstrassP v +
        L.weierstrassP w + L.weierstrassP v =
        ((L.derivWeierstrassP w - L.derivWeierstrassP v) /
        (2 * (L.weierstrassP w - L.weierstrassP v))) ^ 2 := by ring
    rw [hsimp, div_pow, div_mul_cancel₀ _ (pow_ne_zero 2 hden_ne), sub_self]
  rw [eventually_nhdsWithin_iff, Metric.nhds_basis_ball.eventually_iff] at hG_punct
  obtain ⟨δ, hδ0, hδ⟩ := hG_punct
  let w₀ : ℂ := (δ / 2 : ℝ)
  have hw₀_ne : w₀ ≠ 0 := Complex.ofReal_ne_zero.mpr (by linarith)
  have hw₀_ball : w₀ ∈ Metric.ball (0 : ℂ) δ := by
    simp only [Metric.mem_ball, dist_zero_right, w₀, Complex.norm_real, Real.norm_eq_abs,
      abs_of_pos (half_pos hδ0)]
    linarith
  have hw₀_S : w₀ ∈ Sᶜ := (hδ hw₀_ball hw₀_ne).1
  have hG_ev0 : G =ᶠ[𝓝 w₀] 0 := by
    have hball_nhds : Metric.ball (0 : ℂ) δ \ {0} ∈ 𝓝 w₀ :=
      (Metric.isOpen_ball.sdiff isClosed_singleton).mem_nhds ⟨hw₀_ball, hw₀_ne⟩
    filter_upwards [hball_nhds] with u ⟨hu_b, hu_ne⟩
    exact (hδ hu_b (Set.mem_singleton_iff.not.mp hu_ne)).2
  have hzS : z ∈ Sᶜ := by
    rintro (hm | ⟨l, hl, rfl⟩)
    · exact hz hm
    · exact hzv (by simpa using hl)
  have hGz : G z = 0 :=
    hG_an.eqOn_zero_of_preconnected_of_eventuallyEq_zero hΩ_conn hw₀_S hG_ev0 hzS
  have hden_ne : 2 * (L.weierstrassP z - L.weierstrassP v) ≠ 0 :=
    mul_ne_zero (by norm_num) (sub_ne_zero.mpr hneq)
  dsimp only [G] at hGz
  have hEq : (L.weierstrassP (z + v) + L.weierstrassP z + L.weierstrassP v) *
      (2 * (L.weierstrassP z - L.weierstrassP v)) ^ 2 =
      (L.derivWeierstrassP z - L.derivWeierstrassP v) ^ 2 := sub_eq_zero.mp hGz
  field_simp [hden_ne]
  linear_combination hEq

/-! ### 8. Derivative addition formula -/

/-- The Weierstrass `℘'`-function addition formula (chord-line formula):
    `℘'(z + v) / 2 = ((℘'(z) - ℘'(v)) / (2 (℘(z) - ℘(v)))) (℘(v) - ℘(z + v)) - ℘'(v) / 2`. -/
theorem derivWeierstrassP_add (L : PeriodPair) (z v : ℂ)
    (hz : z ∉ L.lattice) (hv : v ∉ L.lattice) (hzv : z + v ∉ L.lattice)
    (hneq : L.weierstrassP z ≠ L.weierstrassP v) :
    L.derivWeierstrassP (z + v) / 2 =
      ((L.derivWeierstrassP z - L.derivWeierstrassP v) /
        (2 * (L.weierstrassP z - L.weierstrassP v))) *
        (L.weierstrassP v - L.weierstrassP (z + v)) -
      L.derivWeierstrassP v / 2 := by
  let lam : ℂ → ℂ := fun w => (L.derivWeierstrassP w - L.derivWeierstrassP v) /
    (2 * (L.weierstrassP w - L.weierstrassP v))
  let g : ℂ → ℂ := fun w => lam w ^ 2 - L.weierstrassP w - L.weierstrassP v
  have h1 : ∀ᶠ w in 𝓝 z, w ∉ L.lattice :=
    L.isClosed_lattice.isOpen_compl.mem_nhds hz
  have h2 : ∀ᶠ w in 𝓝 z, w + v ∉ L.lattice :=
    (continuousAt_id.add continuousAt_const).eventually
      (L.isClosed_lattice.isOpen_compl.mem_nhds hzv)
  have h3 : ∀ᶠ w in 𝓝 z, L.weierstrassP w ≠ L.weierstrassP v :=
    ((L.analyticOnNhd_weierstrassP z hz).continuousAt).eventually_ne hneq
  have heq : (fun w => L.weierstrassP (w + v)) =ᶠ[𝓝 z] g := by
    filter_upwards [h1, h2, h3] with w hw1 hw2 hw3
    exact weierstrassP_add L w v hw1 hv hw2 hw3
  have hdL : HasDerivAt (fun w => L.weierstrassP (w + v)) (L.derivWeierstrassP (z + v)) z := by
    have htr : HasDerivAt (fun w : ℂ => w + v) 1 z := (hasDerivAt_id z).add_const v
    have hc := (hasDerivAt_weierstrassP L hzv).comp z htr
    simpa [Function.comp_def] using hc
  have hdR : HasDerivAt g (2 * lam z * (L.weierstrassP v - g z) - L.derivWeierstrassP v) z :=
    hasDerivAt_addRhs L v hv hz hneq
  have huniq := (hdL.congr_of_eventuallyEq heq.symm).unique hdR
  have hgz : g z = L.weierstrassP (z + v) := (weierstrassP_add L z v hz hv hzv hneq).symm
  rw [hgz] at huniq
  dsimp only [lam] at huniq
  linear_combination huniq / 2

end EllipticLog.WeierstrassAddition
