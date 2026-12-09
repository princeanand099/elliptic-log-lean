import Mathlib.Analysis.SpecialFunctions.Elliptic.Weierstrass
import Mathlib.Analysis.SpecialFunctions.Log.Summable
import Mathlib.Analysis.Complex.LocallyUniformLimit
import Mathlib.Analysis.Complex.RemovableSingularity
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Normed.Module.Connected
import Mathlib.Tactic

/-!
# Weierstrass σ-Function and Global Entire Theta Coordinates (Section 2.1 & Lemma 3.1(c))

Constructs the Weierstrass σ-function and global entire functions `Θ₀, Θ₁, Θ₂` directly on top of
Mathlib's `PeriodPair` (`Mathlib.Analysis.SpecialFunctions.Elliptic.Weierstrass`):

1. Primary factor `weierstrassFactor z ω = (1 - z / ω) * exp (z / ω + (z / ω)² / 2)` and the
   elementary bound `‖(1 - u) * exp (u + u² / 2) - 1‖ ≤ 4 * ‖u‖ ^ 3` for `‖u‖ ≤ 1 / 2`.
2. Lattice summability `Summable (fun ω : {x : L.lattice // (x : ℂ) ≠ 0} => ‖(ω.val : ℂ)‖ ^ (-3 : ℝ))`.
3. Definition of `sigma L z`, zero characterization `sigma_zero_iff`, entirety `differentiable_sigma`,
   and logarithmic derivative `deriv (logDeriv (sigma L)) z = -L.weierstrassP z`.
4. Quasi-periodicity of `sigma L` and the order-2 growth bound `sigma_growth_bound`.
5. Global entire functions `Theta0, Theta1, Theta2` with uniform order-2 growth bound.
6. Lower bound `sigma_lower_bound` on `‖sigma L z‖` (Lemma 3.1(c)).
-/

open Filter Topology Complex
open scoped BigOperators Classical

namespace EllipticLog.WeierstrassSigma

noncomputable section

/-! ### Section 1: Weierstrass Primary Factor and Elementary Bound -/

/-- The genus-2 Weierstrass primary factor
`E₂(z / ω) = (1 - z / ω) * exp (z / ω + (z / ω)² / 2)`. -/
def weierstrassFactor (z ω : ℂ) : ℂ :=
  (1 - z / ω) * Complex.exp (z / ω + (z / ω) ^ 2 / 2)

@[simp]
lemma weierstrassFactor_zero (ω : ℂ) : weierstrassFactor 0 ω = 1 := by
  simp [weierstrassFactor]

lemma weierstrassFactor_eq_zero_iff {z ω : ℂ} (hω : ω ≠ 0) :
    weierstrassFactor z ω = 0 ↔ z = ω := by
  simp only [weierstrassFactor, mul_eq_zero, Complex.exp_ne_zero, or_false, sub_eq_zero]
  constructor
  · intro h
    exact (div_eq_one_iff_eq hω).mp h.symm
  · intro h
    subst h
    exact (div_self hω).symm

lemma weierstrassFactor_neg_neg (z ω : ℂ) :
    weierstrassFactor (-z) (-ω) = weierstrassFactor z ω := by
  simp [weierstrassFactor, neg_div_neg_eq]

/-- Elementary bound on the genus-2 primary factor:
for `‖u‖ ≤ 1 / 2`, `‖(1 - u) * exp (u + u² / 2) - 1‖ ≤ 4 * ‖u‖ ^ 3`. -/
theorem weierstrassFactor_sub_one_norm_le {u : ℂ} (hu : ‖u‖ ≤ 1 / 2) :
    ‖(1 - u) * Complex.exp (u + u ^ 2 / 2) - 1‖ ≤ 4 * ‖u‖ ^ 3 := by
  let g : ℝ → ℂ := fun t =>
    (1 - (t : ℂ) * u) * Complex.exp ((t : ℂ) * u + ((t : ℂ) * u) ^ 2 / 2)
  have hg_deriv : ∀ t : ℝ, HasDerivAt g
      (-((t : ℂ) ^ 2 * u ^ 3) * Complex.exp ((t : ℂ) * u + ((t : ℂ) * u) ^ 2 / 2)) t := by
    intro t
    have ht : HasDerivAt (fun s : ℝ => (s : ℂ)) 1 t := Complex.ofRealCLM.hasDerivAt
    have htu : HasDerivAt (fun s : ℝ => (s : ℂ) * u) u t := by
      simpa using ht.mul_const u
    have h1 : HasDerivAt (fun s : ℝ => 1 - (s : ℂ) * u) (-u) t := by
      simpa using (hasDerivAt_const t (1 : ℂ)).fun_sub htu
    have h2 : HasDerivAt (fun s : ℝ => (s : ℂ) * u + ((s : ℂ) * u) ^ 2 / 2)
        (u + (t : ℂ) * u ^ 2) t := by
      have hsq : HasDerivAt (fun s : ℝ => ((s : ℂ) * u) ^ 2 / 2) ((t : ℂ) * u ^ 2) t := by
        have := (htu.pow 2).div_const (2 : ℂ)
        convert this using 1
        ring
      exact htu.fun_add hsq
    have hexp : HasDerivAt (fun s : ℝ => Complex.exp ((s : ℂ) * u + ((s : ℂ) * u) ^ 2 / 2))
        (Complex.exp ((t : ℂ) * u + ((t : ℂ) * u) ^ 2 / 2) * (u + (t : ℂ) * u ^ 2)) t :=
      h2.cexp
    have hprod := h1.fun_mul hexp
    convert hprod using 1
    ring
  have hbound : ∀ t ∈ Set.Icc (0 : ℝ) 1, ‖deriv g t‖ ≤ 4 * ‖u‖ ^ 3 := by
    intro t ht
    rw [(hg_deriv t).deriv]
    rw [norm_mul, norm_neg, norm_mul, norm_pow, norm_pow, Complex.norm_real,
      Real.norm_eq_abs, abs_of_nonneg ht.1, Complex.norm_exp]
    have ht1 : t ^ 2 ≤ 1 := by nlinarith [ht.1, ht.2]
    have htu_nonneg : 0 ≤ t * ‖u‖ := mul_nonneg ht.1 (norm_nonneg u)
    have htu_le : t * ‖u‖ ≤ 1 / 2 := by
      have := mul_le_mul ht.2 hu (norm_nonneg u) (by positivity)
      linarith
    have hre : ((t : ℂ) * u + ((t : ℂ) * u) ^ 2 / 2).re ≤ 5 / 8 := by
      calc ((t : ℂ) * u + ((t : ℂ) * u) ^ 2 / 2).re
          ≤ ‖(t : ℂ) * u + ((t : ℂ) * u) ^ 2 / 2‖ := Complex.re_le_norm _
        _ ≤ ‖(t : ℂ) * u‖ + ‖((t : ℂ) * u) ^ 2 / 2‖ := norm_add_le _ _
        _ = t * ‖u‖ + (t * ‖u‖) ^ 2 / 2 := by
            simp [abs_of_nonneg ht.1]
        _ ≤ 1 / 2 + (1 / 2) ^ 2 / 2 := by nlinarith
        _ = 5 / 8 := by norm_num
    have hexp_le : Real.exp ((t : ℂ) * u + ((t : ℂ) * u) ^ 2 / 2).re ≤ 4 := by
      have hpos : 0 < Real.exp (5 / 8 : ℝ) := Real.exp_pos _
      have hinv : (3 / 8 : ℝ) ≤ Real.exp (-(5 / 8 : ℝ)) := by
        linarith [Real.add_one_le_exp (-(5 / 8 : ℝ))]
      rw [Real.exp_neg] at hinv
      have h58 : Real.exp (5 / 8 : ℝ) ≤ 8 / 3 := by
        rw [le_inv_comm₀ (by norm_num) hpos] at hinv
        linarith
      calc Real.exp ((t : ℂ) * u + ((t : ℂ) * u) ^ 2 / 2).re
          ≤ Real.exp (5 / 8 : ℝ) := Real.exp_le_exp.mpr hre
        _ ≤ 4 := by linarith
    have h0 : 0 ≤ ‖u‖ ^ 3 := by positivity
    have h1 : t ^ 2 * ‖u‖ ^ 3 ≤ ‖u‖ ^ 3 := mul_le_of_le_one_left h0 ht1
    calc t ^ 2 * ‖u‖ ^ 3 * Real.exp ((t : ℂ) * u + ((t : ℂ) * u) ^ 2 / 2).re
        ≤ ‖u‖ ^ 3 * 4 := mul_le_mul h1 hexp_le (Real.exp_nonneg _) h0
      _ = 4 * ‖u‖ ^ 3 := by ring
  have hmvt := Convex.norm_image_sub_le_of_norm_deriv_le
    (s := Set.Icc (0 : ℝ) 1) (f := g) (C := 4 * ‖u‖ ^ 3)
    (fun t _ => (hg_deriv t).differentiableAt)
    hbound (convex_Icc 0 1) (x := 0) (y := 1) (by simp) (by simp)
  simpa [g] using hmvt

lemma weierstrassFactor_sub_one_norm_le_div {z ω : ℂ} (hω : ω ≠ 0) (h : 2 * ‖z‖ ≤ ‖ω‖) :
    ‖weierstrassFactor z ω - 1‖ ≤ 4 * ‖z‖ ^ 3 * ‖ω‖ ^ (-3 : ℝ) := by
  have hω_pos : 0 < ‖ω‖ := norm_pos_iff.mpr hω
  have hu : ‖z / ω‖ ≤ 1 / 2 := by
    rw [norm_div, div_le_iff₀ hω_pos]
    linarith
  have h1 := weierstrassFactor_sub_one_norm_le hu
  calc ‖weierstrassFactor z ω - 1‖
      ≤ 4 * ‖z / ω‖ ^ 3 := h1
    _ = 4 * (‖z‖ ^ 3 / ‖ω‖ ^ 3) := by rw [norm_div, div_pow]
    _ = 4 * ‖z‖ ^ 3 * ‖ω‖ ^ (-3 : ℝ) := by
        rw [Real.rpow_neg hω_pos.le, show (3 : ℝ) = ((3 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]
        ring

lemma hasDerivAt_weierstrassFactor (z ω : ℂ) :
    HasDerivAt (fun w => weierstrassFactor w ω)
      (-(z / ω) ^ 2 / ω * Complex.exp (z / ω + (z / ω) ^ 2 / 2)) z := by
  have hdiv : HasDerivAt (fun w : ℂ => w / ω) (1 / ω) z :=
    (hasDerivAt_id' z).div_const ω
  have h1 : HasDerivAt (fun w : ℂ => 1 - w / ω) (-(1 / ω)) z := by
    simpa using (hasDerivAt_const z (1 : ℂ)).fun_sub hdiv
  have h2 : HasDerivAt (fun w : ℂ => w / ω + (w / ω) ^ 2 / 2)
      (1 / ω + (z / ω) * (1 / ω)) z := by
    have hsq : HasDerivAt (fun w : ℂ => (w / ω) ^ 2 / 2) ((z / ω) * (1 / ω)) z := by
      have := (hdiv.pow 2).div_const (2 : ℂ)
      convert this using 1
      ring
    exact hdiv.fun_add hsq
  have hexp := h2.cexp
  have hprod := h1.fun_mul hexp
  refine hprod.congr_deriv ?_
  ring

lemma differentiable_weierstrassFactor (ω : ℂ) :
    Differentiable ℂ (fun z => weierstrassFactor z ω) :=
  fun z => (hasDerivAt_weierstrassFactor z ω).differentiableAt

lemma logDeriv_weierstrassFactor {z ω : ℂ} (hω : ω ≠ 0) (hzω : z ≠ ω) :
    logDeriv (fun w => weierstrassFactor w ω) z = 1 / (z - ω) + 1 / ω + z / ω ^ 2 := by
  rw [logDeriv_apply, (hasDerivAt_weierstrassFactor z ω).deriv]
  simp only [weierstrassFactor]
  have hsub : z - ω ≠ 0 := sub_ne_zero.mpr hzω
  have h1sub : 1 - z / ω ≠ 0 := by
    intro h
    exact hzω ((div_eq_one_iff_eq hω).mp (sub_eq_zero.mp h).symm)
  have hexp : Complex.exp (z / ω + (z / ω) ^ 2 / 2) ≠ 0 := Complex.exp_ne_zero _
  field_simp [hω, hsub, h1sub, hexp]
  ring

/-! ### Section 2: Lattice Summability & Uniform Infinite Product Convergence -/

/-- Summability of `‖ω‖ ^ (-3 : ℝ)` over all nonzero lattice points of `L : PeriodPair`. -/
theorem summable_nonzeroLattice_norm_rpow_neg_three (L : PeriodPair) :
    Summable (fun ω : {x : L.lattice // (x : ℂ) ≠ 0} => ‖(ω.val : ℂ)‖ ^ (-3 : ℝ)) := by
  have h : Summable (fun l : L.lattice => ‖(l : ℂ)‖ ^ (-3 : ℝ)) :=
    ZLattice.summable_norm_rpow L.lattice (-3 : ℝ) (by simp; norm_num)
  exact h.subtype _

/-- Uniform convergence of finite products `∏ i ∈ s, (1 + f i w)` to `∏' i, (1 + f i w)`
on a set `U`, given a uniform summable bound `‖f i w‖ ≤ u i`. -/
lemma tendstoUniformlyOn_tprod_one_add {ι : Type*} {f : ι → ℂ → ℂ} {u : ι → ℝ} {U : Set ℂ}
    (hu : Summable u) (hf : ∀ i w, w ∈ U → ‖f i w‖ ≤ u i) :
    TendstoUniformlyOn (fun s : Finset ι => fun w => ∏ i ∈ s, (1 + f i w))
      (fun w => ∏' i, (1 + f i w)) atTop U := by
  classical
  rcases U.eq_empty_or_nonempty with rfl | ⟨w₀, hw₀⟩
  · simp [TendstoUniformlyOn]
  have hu0 : ∀ i, 0 ≤ u i := fun i => (norm_nonneg _).trans (hf i w₀ hw₀)
  rw [Metric.tendstoUniformlyOn_iff]
  intro ε hε
  let M : ℝ := Real.exp (∑' i, u i)
  have hM : 0 < M := Real.exp_pos _
  have hεM : 0 < ε / (2 * M) := by positivity
  have hvan : {x : ℝ | Real.exp x - 1 < ε / (2 * M)} ∈ 𝓝 (0 : ℝ) := by
    have hcont : ContinuousAt (fun x : ℝ => Real.exp x - 1) 0 := by fun_prop
    have hmem : Set.Iio (ε / (2 * M)) ∈ 𝓝 (Real.exp 0 - 1) := by
      simpa using Iio_mem_nhds hεM
    exact hcont.preimage_mem_nhds hmem
  obtain ⟨s₀, hs₀⟩ := hu.vanishing hvan
  rw [Filter.eventually_atTop]
  refine ⟨s₀, fun s hs w hw => ?_⟩
  have hf_sum : Summable (fun i => ‖f i w‖) :=
    hu.of_nonneg_of_le (fun i => norm_nonneg _) (fun i => hf i w hw)
  have hmult : Multipliable (fun i => 1 + f i w) :=
    multipliable_one_add_of_summable hf_sum
  have htend : Tendsto (fun b : Finset ι => ∏ i ∈ b, (1 + f i w)) atTop
      (𝓝 (∏' i, (1 + f i w))) := hmult.hasProd
  have hdist_le : ∀ b : Finset ι, s ⊆ b →
      ‖(∏ i ∈ b, (1 + f i w)) - (∏ i ∈ s, (1 + f i w))‖ ≤ ε / 2 := by
    intro b hsb
    have hprod_split : ∏ i ∈ b, (1 + f i w) =
        (∏ i ∈ s, (1 + f i w)) * (∏ i ∈ b \ s, (1 + f i w)) := by
      rw [← Finset.prod_union Finset.sdiff_disjoint.symm, Finset.union_sdiff_of_subset hsb]
    rw [hprod_split, ← mul_sub_one, norm_mul]
    have h1 : ‖∏ i ∈ s, (1 + f i w)‖ ≤ M := by
      calc ‖∏ i ∈ s, (1 + f i w)‖
          = ∏ i ∈ s, ‖1 + f i w‖ := by rw [norm_prod]
        _ ≤ ∏ i ∈ s, Real.exp (u i) := by
            refine Finset.prod_le_prod₀ (fun i _ => norm_nonneg _) (fun i _ => ?_)
            calc ‖1 + f i w‖ ≤ ‖(1 : ℂ)‖ + ‖f i w‖ := norm_add_le _ _
              _ = 1 + ‖f i w‖ := by simp
              _ ≤ 1 + u i := by linarith [hf i w hw]
              _ ≤ Real.exp (u i) := by linarith [Real.add_one_le_exp (u i)]
        _ = Real.exp (∑ i ∈ s, u i) := by rw [Real.exp_sum]
        _ ≤ M := Real.exp_le_exp.mpr (hu.sum_le_tsum s (fun i _ => hu0 i))
    have h2 : ‖∏ i ∈ b \ s, (1 + f i w) - 1‖ ≤ ε / (2 * M) := by
      have hdisj : Disjoint (b \ s) s₀ :=
        Finset.disjoint_of_subset_right hs Finset.sdiff_disjoint
      calc ‖∏ i ∈ b \ s, (1 + f i w) - 1‖
          ≤ Real.exp (∑ i ∈ b \ s, ‖f i w‖) - 1 :=
            Finset.norm_prod_one_add_sub_one_le (b \ s) (fun i => f i w)
        _ ≤ Real.exp (∑ i ∈ b \ s, u i) - 1 := by
            gcongr with i _
            exact hf i w hw
        _ ≤ ε / (2 * M) := le_of_lt (hs₀ (b \ s) hdisj)
    calc ‖∏ i ∈ s, (1 + f i w)‖ * ‖∏ i ∈ b \ s, (1 + f i w) - 1‖
        ≤ M * (ε / (2 * M)) := mul_le_mul h1 h2 (norm_nonneg _) hM.le
      _ = ε / 2 := by field_simp [hM.ne']
  have hlim : dist (∏' i, (1 + f i w)) (∏ i ∈ s, (1 + f i w)) ≤ ε / 2 := by
    rw [dist_eq_norm]
    exact le_of_tendsto (htend.sub_const _).norm
      (Filter.eventually_atTop.mpr ⟨s, fun b hb => hdist_le b hb⟩)
  linarith

/-- Split a complex infinite product along a `Finset s` when the tail is multipliable. -/
lemma prod_mul_tprod_subtype_compl_complex {ι : Type*} (f : ι → ℂ) (s : Finset ι)
    (hsc : Multipliable (fun x : {x : ι // x ∉ s} => f x.val)) :
    (∏ x ∈ s, f x) * ∏' x : {x : ι // x ∉ s}, f x.val = ∏' x : ι, f x := by
  have hs : HasProd (fun x : (s : Set ι) => f x.val) (∏ x ∈ s, f x) := by
    have h1 := hasProd_fintype (fun x : (s : Set ι) => f x.val)
    have h2 : (∏ x : (s : Set ι), f x.val) = ∏ x ∈ s, f x := Finset.prod_coe_sort s f
    rwa [h2] at h1
  let e : {x : ι // x ∉ s} ≃ ((s : Set ι)ᶜ : Set ι) :=
    Equiv.subtypeEquivRight (fun x => by simp)
  have hsc' : HasProd (fun x : ((s : Set ι)ᶜ : Set ι) => f x.val)
      (∏' x : {x : ι // x ∉ s}, f x.val) :=
    (e.hasProd_iff (f := fun x : ((s : Set ι)ᶜ : Set ι) => f x.val)).mpr hsc.hasProd
  exact (hs.mul_compl hsc').tprod_eq.symm

/-- Split a complex infinite sum along a `Finset s` when the tail has a sum. -/
lemma hasSum_of_finset_add_compl {ι : Type*} (f : ι → ℂ) (s : Finset ι) {a : ℂ}
    (hsc : HasSum (fun x : {x : ι // x ∉ s} => f x.val) a) :
    HasSum f ((∑ x ∈ s, f x) + a) := by
  have hs : HasSum (fun x : (s : Set ι) => f x.val) (∑ x ∈ s, f x) := by
    have h1 := hasSum_fintype (fun x : (s : Set ι) => f x.val)
    have h2 : (∑ x : (s : Set ι), f x.val) = ∑ x ∈ s, f x := Finset.sum_coe_sort s f
    rwa [h2] at h1
  let e : {x : ι // x ∉ s} ≃ ((s : Set ι)ᶜ : Set ι) :=
    Equiv.subtypeEquivRight (fun x => by simp)
  have hsc' : HasSum (fun x : ((s : Set ι)ᶜ : Set ι) => f x.val) a :=
    (e.hasSum_iff (f := fun x : ((s : Set ι)ᶜ : Set ι) => f x.val)).mpr hsc
  exact hs.add_compl hsc'

/-- The finite set of nonzero lattice points of `L` with norm at most `R`. -/
def smallLatticeFinset (L : PeriodPair) (R : ℝ) : Finset {x : L.lattice // (x : ℂ) ≠ 0} :=
  ((isCompact_iff_finite.mp (isCompact_closedBall (0 : L.lattice) R)).preimage
    Subtype.val_injective.injOn).toFinset

lemma mem_smallLatticeFinset {L : PeriodPair} {R : ℝ} {ω : {x : L.lattice // (x : ℂ) ≠ 0}} :
    ω ∈ smallLatticeFinset L R ↔ ‖(ω.val : ℂ)‖ ≤ R := by
  simp [smallLatticeFinset, Metric.mem_closedBall, dist_zero_right]

lemma summable_weierstrassFactor_sub_one (L : PeriodPair) (z : ℂ) :
    Summable (fun ω : {x : L.lattice // (x : ℂ) ≠ 0} => ‖weierstrassFactor z ω.val - 1‖) := by
  have hbase := (summable_nonzeroLattice_norm_rpow_neg_three L).mul_left (4 * ‖z‖ ^ 3)
  refine Summable.of_norm_bounded_eventually (g := fun ω => 4 * ‖z‖ ^ 3 * ‖(ω.val : ℂ)‖ ^ (-3 : ℝ))
    hbase ?_
  rw [Filter.eventually_cofinite]
  refine (smallLatticeFinset L (2 * ‖z‖)).finite_toSet.subset ?_
  intro ω hω
  simp only [Set.mem_ofPred_eq, not_le] at hω
  rw [Finset.mem_coe, mem_smallLatticeFinset]
  by_contra hlt
  push Not at hlt
  have hle := weierstrassFactor_sub_one_norm_le_div ω.property hlt.le
  rw [Real.norm_of_nonneg (norm_nonneg _)] at hω
  linarith

lemma multipliable_weierstrassFactor (L : PeriodPair) (z : ℂ) :
    Multipliable (fun ω : {x : L.lattice // (x : ℂ) ≠ 0} => weierstrassFactor z ω.val) := by
  have hm := multipliable_one_add_of_summable (summable_weierstrassFactor_sub_one L z)
  simpa only [add_sub_cancel] using hm

lemma multipliable_weierstrassFactor_compl (L : PeriodPair) (z : ℂ)
    (S : Finset {x : L.lattice // (x : ℂ) ≠ 0}) :
    Multipliable (fun ω : {ω : {x : L.lattice // (x : ℂ) ≠ 0} // ω ∉ S} =>
      weierstrassFactor z ω.val.val) := by
  have hsum : Summable (fun ω : {ω : {x : L.lattice // (x : ℂ) ≠ 0} // ω ∉ S} =>
      ‖weierstrassFactor z ω.val.val - 1‖) :=
    (summable_weierstrassFactor_sub_one L z).subtype _
  have hm := multipliable_one_add_of_summable hsum
  simpa only [add_sub_cancel] using hm

/-! ### Section 3: Definition, Zeros, Oddness, Entirety, and Logarithmic Derivative of `sigma` -/

/-- The Weierstrass σ-function associated to a period lattice `L : PeriodPair`. -/
def sigma (L : PeriodPair) (z : ℂ) : ℂ :=
  z * ∏' ω : {x : L.lattice // (x : ℂ) ≠ 0}, weierstrassFactor z ω.val

@[simp]
lemma sigma_zero (L : PeriodPair) : sigma L 0 = 0 := by
  simp [sigma]

/-- Zero characterization of `sigma`: `sigma L z = 0 ↔ z ∈ L.lattice`. -/
theorem sigma_zero_iff (L : PeriodPair) (z : ℂ) : sigma L z = 0 ↔ z ∈ L.lattice := by
  unfold sigma
  rw [mul_eq_zero]
  by_cases hz0 : z = 0
  · subst hz0
    simp
  · simp only [hz0, false_or]
    constructor
    · intro hprod
      by_contra hzL
      have hne : ∀ ω : {x : L.lattice // (x : ℂ) ≠ 0},
          1 + (weierstrassFactor z ω.val - 1) ≠ 0 := by
        intro ω
        rw [add_sub_cancel, ne_eq, weierstrassFactor_eq_zero_iff ω.property]
        intro heq
        exact hzL (heq ▸ ω.val.property)
      have hnz := tprod_one_add_ne_zero_of_summable hne (summable_weierstrassFactor_sub_one L z)
      simp only [add_sub_cancel] at hnz
      exact hnz hprod
    · intro hzL
      let ω₀ : {x : L.lattice // (x : ℂ) ≠ 0} := ⟨⟨z, hzL⟩, hz0⟩
      have hsplit := prod_mul_tprod_subtype_compl_complex
        (fun ω : {x : L.lattice // (x : ℂ) ≠ 0} => weierstrassFactor z ω.val)
        ({ω₀} : Finset _) (multipliable_weierstrassFactor_compl L z {ω₀})
      rw [← hsplit]
      simp [ω₀, weierstrassFactor_eq_zero_iff hz0]

/-- `sigma L` is an odd function: `sigma L (-z) = -sigma L z`. -/
lemma sigma_neg (L : PeriodPair) (z : ℂ) : sigma L (-z) = -sigma L z := by
  unfold sigma
  let e : {x : L.lattice // (x : ℂ) ≠ 0} ≃ {x : L.lattice // (x : ℂ) ≠ 0} :=
    { toFun := fun ω => ⟨-ω.val, by simp [ω.property]⟩
      invFun := fun ω => ⟨-ω.val, by simp [ω.property]⟩
      left_inv := fun ω => by ext; simp
      right_inv := fun ω => by ext; simp }
  have hprod : (∏' ω : {x : L.lattice // (x : ℂ) ≠ 0}, weierstrassFactor (-z) ω.val) =
      ∏' ω : {x : L.lattice // (x : ℂ) ≠ 0}, weierstrassFactor z ω.val := by
    rw [← e.tprod_eq]
    congr 1
    ext ω
    simpa [e] using weierstrassFactor_neg_neg z ω.val
  rw [hprod]
  ring

/-- Helper: on any open ball `Metric.ball 0 R`, the tail infinite product of `weierstrassFactor`
outside any finite set `S` containing `smallLatticeFinset L (2 * R)` converges uniformly. -/
lemma tendstoUniformlyOn_tail_weierstrassFactor (L : PeriodPair) (R : ℝ)
    (S : Finset {x : L.lattice // (x : ℂ) ≠ 0})
    (hS : ∀ ω : {x : L.lattice // (x : ℂ) ≠ 0}, ‖(ω.val : ℂ)‖ ≤ 2 * R → ω ∈ S) :
    TendstoUniformlyOn
      (fun s : Finset {ω : {x : L.lattice // (x : ℂ) ≠ 0} // ω ∉ S} =>
        fun z => ∏ ω ∈ s, weierstrassFactor z ω.val.val)
      (fun z => ∏' ω : {ω : {x : L.lattice // (x : ℂ) ≠ 0} // ω ∉ S},
        weierstrassFactor z ω.val.val)
      atTop (Metric.ball 0 R) := by
  have hu : Summable (fun ω : {ω : {x : L.lattice // (x : ℂ) ≠ 0} // ω ∉ S} =>
      4 * R ^ 3 * ‖(ω.val.val : ℂ)‖ ^ (-3 : ℝ)) :=
    ((summable_nonzeroLattice_norm_rpow_neg_three L).subtype _).mul_left (4 * R ^ 3)
  have hbound : ∀ (ω : {ω : {x : L.lattice // (x : ℂ) ≠ 0} // ω ∉ S}) (z : ℂ),
      z ∈ Metric.ball 0 R →
      ‖weierstrassFactor z ω.val.val - 1‖ ≤ 4 * R ^ 3 * ‖(ω.val.val : ℂ)‖ ^ (-3 : ℝ) := by
    intro ω z hz
    rw [Metric.mem_ball, dist_zero_right] at hz
    have hgt : 2 * R < ‖(ω.val.val : ℂ)‖ := by
      by_contra hle
      push Not at hle
      exact ω.property (hS ω.val hle)
    have h1 := weierstrassFactor_sub_one_norm_le_div (z := z) ω.val.property (by linarith)
    calc ‖weierstrassFactor z ω.val.val - 1‖
        ≤ 4 * ‖z‖ ^ 3 * ‖(ω.val.val : ℂ)‖ ^ (-3 : ℝ) := h1
      _ ≤ 4 * R ^ 3 * ‖(ω.val.val : ℂ)‖ ^ (-3 : ℝ) := by gcongr
  simpa only [add_sub_cancel] using tendstoUniformlyOn_tprod_one_add hu hbound

/-- `sigma L` is an entire function (`Differentiable ℂ (sigma L)`). -/
theorem differentiable_sigma (L : PeriodPair) : Differentiable ℂ (sigma L) := by
  intro z₀
  let R : ℝ := ‖z₀‖ + 1
  have htend := (tendstoUniformlyOn_tail_weierstrassFactor L R (smallLatticeFinset L (2 * R))
    (fun _ h => mem_smallLatticeFinset.mpr h)).tendstoLocallyUniformlyOn
  have hdiff_tail : DifferentiableOn ℂ
      (fun z => ∏' ω : {ω : {x : L.lattice // (x : ℂ) ≠ 0} //
          ω ∉ smallLatticeFinset L (2 * R)},
        weierstrassFactor z ω.val.val) (Metric.ball 0 R) := by
    refine htend.differentiableOn (Eventually.of_forall fun s => ?_) Metric.isOpen_ball
    exact DifferentiableOn.fun_finsetProd fun ω _ =>
      (differentiable_weierstrassFactor _).differentiableOn
  have hdiff_ball : DifferentiableOn ℂ (sigma L) (Metric.ball 0 R) := by
    have heq : Set.EqOn (sigma L)
        (fun z => z * (∏ ω ∈ smallLatticeFinset L (2 * R), weierstrassFactor z ω.val) *
          (∏' ω : {ω : {x : L.lattice // (x : ℂ) ≠ 0} // ω ∉ smallLatticeFinset L (2 * R)},
            weierstrassFactor z ω.val.val)) (Metric.ball 0 R) := by
      intro z _
      unfold sigma
      have hsplit := prod_mul_tprod_subtype_compl_complex
        (fun ω : {x : L.lattice // (x : ℂ) ≠ 0} => weierstrassFactor z ω.val)
        (smallLatticeFinset L (2 * R))
        (multipliable_weierstrassFactor_compl L z (smallLatticeFinset L (2 * R)))
      rw [← hsplit]
      ring
    refine ((differentiableOn_id.mul (DifferentiableOn.fun_finsetProd fun ω _ =>
      (differentiable_weierstrassFactor _).differentiableOn)).mul hdiff_tail).congr heq
  exact hdiff_ball.differentiableAt (Metric.isOpen_ball.mem_nhds (by simp [R]))

lemma deriv_sigma_zero (L : PeriodPair) : deriv (sigma L) 0 = 1 := by
  let P : ℂ → ℂ := fun z => ∏' ω : {x : L.lattice // (x : ℂ) ≠ 0}, weierstrassFactor z ω.val
  have hP0 : P 0 = 1 := by simp [P]
  have hPdiff : DifferentiableAt ℂ P 0 := by
    have htend := (tendstoUniformlyOn_tail_weierstrassFactor L 1 (smallLatticeFinset L (2 * 1))
      (fun _ h => mem_smallLatticeFinset.mpr h)).tendstoLocallyUniformlyOn
    have hdiff_tail : DifferentiableOn ℂ
        (fun z => ∏' ω : {ω : {x : L.lattice // (x : ℂ) ≠ 0} //
            ω ∉ smallLatticeFinset L (2 * 1)},
          weierstrassFactor z ω.val.val) (Metric.ball 0 1) := by
      refine htend.differentiableOn (Eventually.of_forall fun s => ?_) Metric.isOpen_ball
      exact DifferentiableOn.fun_finsetProd fun ω _ =>
        (differentiable_weierstrassFactor _).differentiableOn
    have hdiff_ball : DifferentiableOn ℂ P (Metric.ball 0 1) := by
      have heq : Set.EqOn P
          (fun z => (∏ ω ∈ smallLatticeFinset L (2 * 1), weierstrassFactor z ω.val) *
            (∏' ω : {ω : {x : L.lattice // (x : ℂ) ≠ 0} // ω ∉ smallLatticeFinset L (2 * 1)},
              weierstrassFactor z ω.val.val)) (Metric.ball 0 1) := by
        intro z _
        exact (prod_mul_tprod_subtype_compl_complex
          (fun ω : {x : L.lattice // (x : ℂ) ≠ 0} => weierstrassFactor z ω.val)
          (smallLatticeFinset L (2 * 1))
          (multipliable_weierstrassFactor_compl L z (smallLatticeFinset L (2 * 1)))).symm
      refine ((DifferentiableOn.fun_finsetProd fun ω _ =>
        (differentiable_weierstrassFactor _).differentiableOn).mul hdiff_tail).congr heq
    exact hdiff_ball.differentiableAt (Metric.isOpen_ball.mem_nhds (by simp))
  have hderiv : HasDerivAt (fun w : ℂ => w * P w) (1 * P 0 + 0 * deriv P 0) 0 :=
    (hasDerivAt_id' (0 : ℂ)).fun_mul hPdiff.hasDerivAt
  have hsigma_eq : (fun w : ℂ => w * P w) = sigma L := rfl
  rw [hsigma_eq] at hderiv
  rw [hderiv.deriv, hP0]
  ring

/-- Helper: logarithmic derivative of the tail product outside an abstract finite set `S`. -/
lemma hasSum_logDeriv_tail (L : PeriodPair) (R : ℝ)
    (S : Finset {x : L.lattice // (x : ℂ) ≠ 0})
    (hS : ∀ ω : {x : L.lattice // (x : ℂ) ≠ 0}, ‖(ω.val : ℂ)‖ ≤ 2 * R → ω ∈ S)
    {z : ℂ} (hz : z ∉ L.lattice) (hz_ball : z ∈ Metric.ball (0 : ℂ) R) :
    HasSum
      (fun ω : {ω : {x : L.lattice // (x : ℂ) ≠ 0} // ω ∉ S} =>
        1 / (z - ω.val.val) + 1 / ω.val.val + z / (ω.val.val : ℂ) ^ 2)
      (logDeriv (fun w => ∏' ω : {ω : {x : L.lattice // (x : ℂ) ≠ 0} // ω ∉ S},
        weierstrassFactor w ω.val.val) z) := by
  have hwf_ne : ∀ ω : {x : L.lattice // (x : ℂ) ≠ 0}, weierstrassFactor z ω.val ≠ 0 := by
    intro ω h
    rw [weierstrassFactor_eq_zero_iff ω.property] at h
    exact hz (h ▸ ω.val.property)
  have hT_ne : (∏' ω : {ω : {x : L.lattice // (x : ℂ) ≠ 0} // ω ∉ S},
      weierstrassFactor z ω.val.val) ≠ 0 := by
    have hsum : Summable (fun ω : {ω : {x : L.lattice // (x : ℂ) ≠ 0} // ω ∉ S} =>
        ‖weierstrassFactor z ω.val.val - 1‖) :=
      (summable_weierstrassFactor_sub_one L z).subtype _
    have hne : ∀ ω : {ω : {x : L.lattice // (x : ℂ) ≠ 0} // ω ∉ S},
        1 + (weierstrassFactor z ω.val.val - 1) ≠ 0 := by
      intro ω
      rw [add_sub_cancel]
      exact hwf_ne ω.val
    simpa only [add_sub_cancel] using tprod_one_add_ne_zero_of_summable hne hsum
  have htend := (tendstoUniformlyOn_tail_weierstrassFactor L R S hS).tendstoLocallyUniformlyOn
  have hlt := Complex.logDeriv_tendsto Metric.isOpen_ball hz_ball htend
    (Eventually.of_forall fun s => DifferentiableOn.fun_finsetProd fun ω _ =>
      (differentiable_weierstrassFactor _).differentiableOn) hT_ne
  rw [HasSum]
  refine hlt.congr fun s => ?_
  have hlp := logDeriv_prod (s := s)
    (f := fun (ω : {ω : {x : L.lattice // (x : ℂ) ≠ 0} // ω ∉ S}) (w : ℂ) =>
      weierstrassFactor w ω.val.val) (x := z)
    (fun ω _ => hwf_ne ω.val)
    (fun ω _ => (differentiable_weierstrassFactor _).differentiableAt)
  have hfn : (∏ ω ∈ s, fun w => weierstrassFactor w ω.val.val) =
      (fun w => ∏ ω ∈ s, weierstrassFactor w ω.val.val) := by
    ext w; simp [Finset.prod_apply]
  rw [hfn] at hlp
  rw [hlp]
  refine Finset.sum_congr rfl fun ω _ => ?_
  have hzω : z ≠ ω.val.val := fun h => hz (h ▸ ω.val.val.property)
  exact logDeriv_weierstrassFactor ω.val.property hzω

/-- Logarithmic derivative of `sigma L` away from the lattice:
`logDeriv (sigma L) z - 1 / z = ∑' ω ≠ 0, (1 / (z - ω) + 1 / ω + z / ω²)`. -/
lemma hasSum_logDeriv_sigma (L : PeriodPair) {z : ℂ} (hz : z ∉ L.lattice) :
    HasSum (fun ω : {x : L.lattice // (x : ℂ) ≠ 0} =>
      1 / (z - ω.val) + 1 / ω.val + z / (ω.val : ℂ) ^ 2)
      (logDeriv (sigma L) z - 1 / z) := by
  let R : ℝ := ‖z‖ + 1
  generalize hS_eq : smallLatticeFinset L (2 * R) = S
  have hS : ∀ ω : {x : L.lattice // (x : ℂ) ≠ 0}, ‖(ω.val : ℂ)‖ ≤ 2 * R → ω ∈ S := by
    intro ω h
    rw [← hS_eq]
    exact mem_smallLatticeFinset.mpr h
  let T : ℂ → ℂ := fun w =>
    ∏' ω : {ω : {x : L.lattice // (x : ℂ) ≠ 0} // ω ∉ S}, weierstrassFactor w ω.val.val
  have hz_ball : z ∈ Metric.ball (0 : ℂ) R := by simp [R]
  have hz0 : z ≠ 0 := fun h => hz (h ▸ L.lattice.zero_mem)
  have hwf_ne : ∀ ω : {x : L.lattice // (x : ℂ) ≠ 0}, weierstrassFactor z ω.val ≠ 0 := by
    intro ω h
    rw [weierstrassFactor_eq_zero_iff ω.property] at h
    exact hz (h ▸ ω.val.property)
  have hT_ne : T z ≠ 0 := by
    have hsum : Summable (fun ω : {ω : {x : L.lattice // (x : ℂ) ≠ 0} // ω ∉ S} =>
        ‖weierstrassFactor z ω.val.val - 1‖) :=
      (summable_weierstrassFactor_sub_one L z).subtype _
    have hne : ∀ ω : {ω : {x : L.lattice // (x : ℂ) ≠ 0} // ω ∉ S},
        1 + (weierstrassFactor z ω.val.val - 1) ≠ 0 := by
      intro ω
      rw [add_sub_cancel]
      exact hwf_ne ω.val
    simpa only [T, add_sub_cancel] using tprod_one_add_ne_zero_of_summable hne hsum
  have htend := (tendstoUniformlyOn_tail_weierstrassFactor L R S hS).tendstoLocallyUniformlyOn
  have hT_diff : DifferentiableOn ℂ T (Metric.ball 0 R) := by
    refine htend.differentiableOn (Eventually.of_forall fun s => ?_) Metric.isOpen_ball
    exact DifferentiableOn.fun_finsetProd fun ω _ =>
      (differentiable_weierstrassFactor _).differentiableOn
  have hT_logDeriv : HasSum
      (fun ω : {ω : {x : L.lattice // (x : ℂ) ≠ 0} // ω ∉ S} =>
        1 / (z - ω.val.val) + 1 / ω.val.val + z / (ω.val.val : ℂ) ^ 2)
      (logDeriv T z) := hasSum_logDeriv_tail L R S hS hz hz_ball
  have hF_ne : (∏ ω ∈ S, weierstrassFactor z ω.val) ≠ 0 :=
    Finset.prod_ne_zero_iff.mpr fun ω _ => hwf_ne ω
  have hF_diff : DifferentiableAt ℂ (fun w => ∏ ω ∈ S, weierstrassFactor w ω.val) z :=
    DifferentiableAt.fun_finsetProd fun ω _ => (differentiable_weierstrassFactor _).differentiableAt
  have heq_nhds : sigma L =ᶠ[𝓝 z]
      (fun w => (w * ∏ ω ∈ S, weierstrassFactor w ω.val) * T w) := by
    filter_upwards [Metric.isOpen_ball.mem_nhds hz_ball] with w _
    unfold sigma
    have hsplit := prod_mul_tprod_subtype_compl_complex
      (fun ω : {x : L.lattice // (x : ℂ) ≠ 0} => weierstrassFactor w ω.val) S
      (multipliable_weierstrassFactor_compl L w S)
    rw [← hsplit]
    ring
  have hlog_eq : logDeriv (sigma L) z =
      1 / z + (∑ ω ∈ S, (1 / (z - ω.val) + 1 / ω.val + z / (ω.val : ℂ) ^ 2)) + logDeriv T z := by
    rw [(logDeriv_congr_nhds heq_nhds).eq_of_nhds]
    have hmul1 := logDeriv_mul
      (f := fun w => w * ∏ ω ∈ S, weierstrassFactor w ω.val) (g := T) z
      (mul_ne_zero hz0 hF_ne) hT_ne
      ((differentiableAt_fun_id).mul hF_diff)
      (hT_diff.differentiableAt (Metric.isOpen_ball.mem_nhds hz_ball))
    have hmul2 := logDeriv_mul
      (f := fun w : ℂ => w) (g := fun w => ∏ ω ∈ S, weierstrassFactor w ω.val) z
      hz0 hF_ne differentiableAt_fun_id hF_diff
    change logDeriv ((fun w => w * ∏ ω ∈ S, weierstrassFactor w ω.val) * T) z = _
    rw [hmul1]
    change logDeriv ((fun w : ℂ => w) * (fun w => ∏ ω ∈ S, weierstrassFactor w ω.val)) z + logDeriv T z = _
    rw [hmul2]
    have hlp := logDeriv_prod (s := S)
      (f := fun (ω : {x : L.lattice // (x : ℂ) ≠ 0}) (w : ℂ) => weierstrassFactor w ω.val) (x := z)
      (fun ω _ => hwf_ne ω)
      (fun ω _ => (differentiable_weierstrassFactor _).differentiableAt)
    have hfn : (∏ ω ∈ S, fun w => weierstrassFactor w ω.val) =
        (fun w => ∏ ω ∈ S, weierstrassFactor w ω.val) := by
      ext w; simp [Finset.prod_apply]
    rw [hfn] at hlp
    rw [logDeriv_id', hlp]
    congr 2
    refine Finset.sum_congr rfl fun ω _ => ?_
    have hzω : z ≠ ω.val := fun h => hz (h ▸ ω.val.property)
    exact logDeriv_weierstrassFactor ω.property hzω
  have hsum_all := hasSum_of_finset_add_compl
    (fun ω : {x : L.lattice // (x : ℂ) ≠ 0} => 1 / (z - ω.val) + 1 / ω.val + z / (ω.val : ℂ) ^ 2)
    S hT_logDeriv
  convert hsum_all using 1
  rw [hlog_eq]
  ring

/-- The derivative of the logarithmic derivative of `sigma L` is `-L.weierstrassP` away from `L.lattice`. -/
lemma deriv_logDeriv_sigma (L : PeriodPair) {z₀ : ℂ} (hz₀ : z₀ ∉ L.lattice) :
    deriv (logDeriv (sigma L)) z₀ = -L.weierstrassP z₀ := by
  have hopen : IsOpen (L.latticeᶜ : Set ℂ) := L.isClosed_lattice.isOpen_compl
  obtain ⟨r, hr, hball_sub⟩ := Metric.isOpen_iff.mp hopen z₀ hz₀
  let R : ℝ := ‖z₀‖ + r + 1
  generalize hS_eq : smallLatticeFinset L (2 * R) = S
  have hS : ∀ ω : {x : L.lattice // (x : ℂ) ≠ 0}, ‖(ω.val : ℂ)‖ ≤ 2 * R → ω ∈ S := by
    intro ω h
    rw [← hS_eq]
    exact mem_smallLatticeFinset.mpr h
  let g : {x : L.lattice // (x : ℂ) ≠ 0} → ℂ → ℂ :=
    fun ω z => 1 / (z - ω.val) + 1 / ω.val + z / (ω.val : ℂ) ^ 2
  have hg_eq : ∀ (ω : {x : L.lattice // (x : ℂ) ≠ 0}) (z : ℂ),
      z ≠ ω.val → g ω z = z ^ 2 / ((ω.val : ℂ) ^ 2 * (z - ω.val)) := by
    intro ω z hzω
    simp only [g]
    have hω := ω.property
    have hsub : z - ω.val ≠ 0 := sub_ne_zero.mpr hzω
    field_simp [hω, hsub]
    ring
  have hg_deriv : ∀ (ω : {x : L.lattice // (x : ℂ) ≠ 0}) (z : ℂ), z ≠ ω.val →
      HasDerivAt (g ω) (-(1 / (z - ω.val) ^ 2 - 1 / (ω.val : ℂ) ^ 2)) z := by
    intro ω z hzω
    have hsub : z - ω.val ≠ 0 := sub_ne_zero.mpr hzω
    have h1 : HasDerivAt (fun w : ℂ => 1 / (w - ω.val)) (-(1 / (z - ω.val) ^ 2)) z := by
      have hd : HasDerivAt (fun w : ℂ => (w - ω.val)⁻¹) (-1 / (z - ω.val) ^ 2) z :=
        ((hasDerivAt_id' z).sub_const (ω.val : ℂ)).inv hsub
      have hd' : HasDerivAt (fun w : ℂ => 1 / (w - ω.val)) (-1 / (z - ω.val) ^ 2) z := by
        simpa only [one_div] using hd
      refine hd'.congr_deriv ?_
      ring
    have h2 : HasDerivAt (fun w : ℂ => w / (ω.val : ℂ) ^ 2) (1 / (ω.val : ℂ) ^ 2) z :=
      (hasDerivAt_id' z).div_const _
    have h3 := (h1.add_const (1 / (ω.val : ℂ))).fun_add h2
    refine h3.congr_deriv ?_
    ring
  have htail_bound : ∀ (ω : {ω : {x : L.lattice // (x : ℂ) ≠ 0} // ω ∉ S}) (z : ℂ),
      z ∈ Metric.ball z₀ r →
      ‖g ω.val z‖ ≤ 2 * R ^ 2 * ‖(ω.val.val : ℂ)‖ ^ (-3 : ℝ) := by
    intro ω z hz
    have hzL : z ∉ L.lattice := hball_sub hz
    have hzω : z ≠ ω.val.val := fun h => hzL (h ▸ ω.val.val.property)
    rw [hg_eq ω.val z hzω, norm_div, norm_mul, norm_pow, norm_pow]
    have hz_lt : ‖z‖ < R := by
      have hd : dist z z₀ < r := Metric.mem_ball.mp hz
      rw [dist_eq_norm] at hd
      calc ‖z‖ = ‖(z - z₀) + z₀‖ := by ring_nf
        _ ≤ ‖z - z₀‖ + ‖z₀‖ := norm_add_le _ _
        _ < r + ‖z₀‖ := by linarith
        _ < R := by dsimp only [R]; linarith
    have hω_gt : 2 * R < ‖(ω.val.val : ℂ)‖ := by
      by_contra hle
      push Not at hle
      exact ω.property (hS ω.val hle)
    have hω_pos : 0 < ‖(ω.val.val : ℂ)‖ := norm_pos_iff.mpr ω.val.property
    have hsub_ge : ‖(ω.val.val : ℂ)‖ / 2 ≤ ‖z - ω.val.val‖ := by
      rw [norm_sub_rev]
      have := norm_sub_norm_le (ω.val.val : ℂ) z
      linarith
    calc ‖z‖ ^ 2 / (‖(ω.val.val : ℂ)‖ ^ 2 * ‖z - ω.val.val‖)
        ≤ R ^ 2 / (‖(ω.val.val : ℂ)‖ ^ 2 * (‖(ω.val.val : ℂ)‖ / 2)) := by
          gcongr
      _ = 2 * R ^ 2 / ‖(ω.val.val : ℂ)‖ ^ 3 := by field_simp
      _ = 2 * R ^ 2 * ‖(ω.val.val : ℂ)‖ ^ (-3 : ℝ) := by
          rw [Real.rpow_neg hω_pos.le, show (3 : ℝ) = ((3 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]
          ring
  have hu : Summable (fun ω : {ω : {x : L.lattice // (x : ℂ) ≠ 0} // ω ∉ S} =>
      2 * R ^ 2 * ‖(ω.val.val : ℂ)‖ ^ (-3 : ℝ)) :=
    ((summable_nonzeroLattice_norm_rpow_neg_three L).subtype _).mul_left (2 * R ^ 2)
  have htail_diff : ∀ ω : {ω : {x : L.lattice // (x : ℂ) ≠ 0} // ω ∉ S},
      DifferentiableOn ℂ (g ω.val) (Metric.ball z₀ r) := by
    intro ω z hz
    have hzL : z ∉ L.lattice := hball_sub hz
    exact (hg_deriv ω.val z (fun h => hzL (h ▸ ω.val.val.property))).differentiableAt.differentiableWithinAt
  have htail_hasSum_deriv := Complex.hasSum_deriv_of_summable_norm hu htail_diff Metric.isOpen_ball
    htail_bound (Metric.mem_ball_self hr)
  have htail_diff_at : DifferentiableAt ℂ
      (fun z => ∑' ω : {ω : {x : L.lattice // (x : ℂ) ≠ 0} // ω ∉ S}, g ω.val z) z₀ :=
    (Complex.differentiableOn_tsum_of_summable_norm hu htail_diff Metric.isOpen_ball
      htail_bound).differentiableAt (Metric.isOpen_ball.mem_nhds (Metric.mem_ball_self hr))
  have heq_ball : logDeriv (sigma L) =ᶠ[𝓝 z₀]
      (fun z => 1 / z + (∑ ω ∈ S, g ω z) +
        ∑' ω : {ω : {x : L.lattice // (x : ℂ) ≠ 0} // ω ∉ S}, g ω.val z) := by
    filter_upwards [Metric.isOpen_ball.mem_nhds (Metric.mem_ball_self hr)] with z hz
    have hsum_z := hasSum_logDeriv_sigma L (hball_sub hz)
    have hsum_tail : Summable (fun ω : {ω : {x : L.lattice // (x : ℂ) ≠ 0} // ω ∉ S} => g ω.val z) :=
      Summable.of_norm_bounded hu (fun ω => htail_bound ω z hz)
    have hsplit := (hasSum_of_finset_add_compl (fun ω => g ω z) S hsum_tail.hasSum).unique hsum_z
    linear_combination -hsplit
  have hz0_ne : z₀ ≠ 0 := fun h => hz₀ (h ▸ L.lattice.zero_mem)
  have h1_deriv : HasDerivAt (fun z : ℂ => 1 / z) (-(1 / z₀ ^ 2)) z₀ := by
    have hd : HasDerivAt (fun z : ℂ => z⁻¹) (-1 / z₀ ^ 2) z₀ := (hasDerivAt_id' z₀).inv hz0_ne
    have hd' : HasDerivAt (fun z : ℂ => 1 / z) (-1 / z₀ ^ 2) z₀ := by
      simpa only [one_div] using hd
    refine hd'.congr_deriv ?_
    ring
  have hS_deriv : HasDerivAt (fun z => ∑ ω ∈ S, g ω z)
      (∑ ω ∈ S, -(1 / (z₀ - ω.val) ^ 2 - 1 / (ω.val : ℂ) ^ 2)) z₀ :=
    HasDerivAt.fun_sum fun ω _ => hg_deriv ω z₀ (fun h => hz₀ (h ▸ ω.val.property))
  have htot_deriv : HasDerivAt
      (fun z => 1 / z + (∑ ω ∈ S, g ω z) +
        ∑' ω : {ω : {x : L.lattice // (x : ℂ) ≠ 0} // ω ∉ S}, g ω.val z)
      (-(1 / z₀ ^ 2) + (∑ ω ∈ S, -(1 / (z₀ - ω.val) ^ 2 - 1 / (ω.val : ℂ) ^ 2)) +
        deriv (fun z => ∑' ω : {ω : {x : L.lattice // (x : ℂ) ≠ 0} // ω ∉ S}, g ω.val z) z₀) z₀ :=
    (h1_deriv.fun_add hS_deriv).fun_add htail_diff_at.hasDerivAt
  rw [Filter.EventuallyEq.deriv_eq heq_ball, htot_deriv.deriv]
  have htail_hasSum_deriv' : HasSum
      (fun ω : {ω : {x : L.lattice // (x : ℂ) ≠ 0} // ω ∉ S} =>
        -(1 / (z₀ - ω.val.val) ^ 2 - 1 / (ω.val.val : ℂ) ^ 2))
      (deriv (fun z => ∑' ω : {ω : {x : L.lattice // (x : ℂ) ≠ 0} // ω ∉ S}, g ω.val z) z₀) := by
    refine htail_hasSum_deriv.congr_fun fun ω => ?_
    exact (hg_deriv ω.val z₀ (fun h => hz₀ (h ▸ ω.val.val.property))).deriv.symm
  have hsum_nz := hasSum_of_finset_add_compl
    (fun ω : {x : L.lattice // (x : ℂ) ≠ 0} => -(1 / (z₀ - ω.val) ^ 2 - 1 / (ω.val : ℂ) ^ 2))
    S htail_hasSum_deriv'
  have hsum_P := (L.hasSum_weierstrassP z₀).neg
  have hsum_P_split : HasSum (fun l : L.lattice => -(1 / (z₀ - l) ^ 2 - 1 / (l : ℂ) ^ 2))
      (-(1 / z₀ ^ 2) + ((∑ ω ∈ S, -(1 / (z₀ - ω.val) ^ 2 - 1 / (ω.val : ℂ) ^ 2)) +
        deriv (fun z => ∑' ω : {ω : {x : L.lattice // (x : ℂ) ≠ 0} // ω ∉ S}, g ω.val z) z₀)) := by
    let e0 : {x : L.lattice // x ∉ ({0} : Finset L.lattice)} ≃ {x : L.lattice // (x : ℂ) ≠ 0} :=
      Equiv.subtypeEquivRight (fun x => by simp)
    have hsc : HasSum (fun x : {x : L.lattice // x ∉ ({0} : Finset L.lattice)} =>
        -(1 / (z₀ - x.val) ^ 2 - 1 / (x.val : ℂ) ^ 2))
        ((∑ ω ∈ S, -(1 / (z₀ - ω.val) ^ 2 - 1 / (ω.val : ℂ) ^ 2)) +
          deriv (fun z => ∑' ω : {ω : {x : L.lattice // (x : ℂ) ≠ 0} // ω ∉ S}, g ω.val z) z₀) :=
      (e0.hasSum_iff (f := fun ω : {x : L.lattice // (x : ℂ) ≠ 0} =>
        -(1 / (z₀ - ω.val) ^ 2 - 1 / (ω.val : ℂ) ^ 2))).mpr hsum_nz
    have hfull := hasSum_of_finset_add_compl
      (fun l : L.lattice => -(1 / (z₀ - l) ^ 2 - 1 / (l : ℂ) ^ 2)) ({0} : Finset L.lattice) hsc
    simpa using hfull
  have heq := hsum_P_split.unique hsum_P
  linear_combination heq

/-! ### Section 4: Quasi-Periodicity & Order-2 Growth Bound of `sigma` -/

lemma isPreconnected_compl_lattice (L : PeriodPair) : IsPreconnected (L.latticeᶜ : Set ℂ) := by
  refine (Set.Countable.isConnected_compl_of_one_lt_rank (by simp) ?_).2
  exact countable_of_Lindelof_of_discrete (X := L.lattice)

lemma dense_compl_lattice (L : PeriodPair) : Dense (L.latticeᶜ : Set ℂ) := by
  rw [Metric.dense_iff]
  intro z r hr
  by_contra h
  have hsub : Metric.ball z r ⊆ (L.lattice : Set ℂ) := by
    intro w hw
    by_contra hwL
    exact h ⟨w, hw, hwL⟩
  have hfin_ball : (Metric.ball z r).Finite := by
    have hfin_cb : (Subtype.val '' Metric.closedBall (0 : L.lattice) (‖z‖ + r)).Finite :=
      (isCompact_iff_finite.mp (isCompact_closedBall (0 : L.lattice) (‖z‖ + r))).image _
    refine hfin_cb.subset fun w hw => ?_
    refine ⟨⟨w, hsub hw⟩, ?_, rfl⟩
    rw [Metric.mem_closedBall, dist_zero_right]
    have hd : ‖w - z‖ < r := by simpa [Metric.mem_ball, dist_eq_norm] using hw
    calc ‖w‖ = ‖(w - z) + z‖ := by ring_nf
      _ ≤ ‖w - z‖ + ‖z‖ := norm_add_le _ _
      _ ≤ ‖z‖ + r := by linarith
  have hinf : (Metric.ball z r).Infinite := by
    let φ : ℕ → ℂ := fun n => z + ((r / ((n : ℝ) + 2) : ℝ) : ℂ)
    have hinj : Function.Injective φ := by
      intro m n hmn
      have h1 : (r / ((m : ℝ) + 2) : ℝ) = r / ((n : ℝ) + 2) := by
        have := add_left_cancel hmn
        exact Complex.ofReal_injective this
      have hm : (m : ℝ) + 2 ≠ 0 := by positivity
      have hn : (n : ℝ) + 2 ≠ 0 := by positivity
      have h2 : (m : ℝ) + 2 = (n : ℝ) + 2 := by
        have := div_eq_div_iff hm hn |>.mp h1
        nlinarith
      exact Nat.cast_injective (add_right_cancel h2)
    have hrange : Set.range φ ⊆ Metric.ball z r := by
      rintro _ ⟨n, rfl⟩
      rw [Metric.mem_ball, dist_eq_norm]
      simp only [φ, add_sub_cancel_left, Complex.norm_real, Real.norm_eq_abs]
      have hn : (0 : ℝ) < (n : ℝ) + 2 := by positivity
      rw [abs_of_pos (div_pos hr hn), div_lt_iff₀ hn]
      nlinarith
    exact (Set.infinite_range_of_injective hinj).mono hrange
  exact hinf hfin_ball

/-- Single-period quasi-periodicity of `sigma L` for any `ω ∈ L.lattice` with `ω / 2 ∉ L.lattice`. -/
lemma sigma_quasi_period_of_half_notMem (L : PeriodPair) (ω : L.lattice)
    (hω2 : (ω : ℂ) / 2 ∉ L.lattice) :
    ∃ η : ℂ, ∀ z : ℂ, sigma L (z + ω) = -Complex.exp (η * (z + ω / 2)) * sigma L z := by
  have hopen : IsOpen (L.latticeᶜ : Set ℂ) := L.isClosed_lattice.isOpen_compl
  have hpre : IsPreconnected (L.latticeᶜ : Set ℂ) := isPreconnected_compl_lattice L
  have hdiff_logDeriv : DifferentiableOn ℂ (logDeriv (sigma L)) L.latticeᶜ := by
    intro z hz
    have hne : sigma L z ≠ 0 := by rwa [ne_eq, sigma_zero_iff]
    have hdiff_s := (differentiable_sigma L).differentiableAt (x := z)
    have hdiff_ds : DifferentiableAt ℂ (deriv (sigma L)) z :=
      ((differentiable_sigma L).analyticAt z).deriv.differentiableAt
    exact (hdiff_ds.div hdiff_s hne).differentiableWithinAt
  have hshift_maps : Set.MapsTo (· + (ω : ℂ)) L.latticeᶜ L.latticeᶜ := by
    intro z hz hmem
    exact hz (by simpa using sub_mem hmem ω.property)
  have hhalf_mem : -((ω : ℂ) / 2) ∈ (L.latticeᶜ : Set ℂ) := by
    intro hmem
    exact hω2 (by simpa using neg_mem hmem)
  let η : ℂ := logDeriv (sigma L) (-((ω : ℂ) / 2) + ω) - logDeriv (sigma L) (-((ω : ℂ) / 2))
  have hlog_eq : Set.EqOn (fun z => logDeriv (sigma L) (z + ω) - logDeriv (sigma L) z)
      (fun _ => η) L.latticeᶜ := by
    refine IsOpen.eqOn_of_deriv_eq (𝕜 := ℂ) hopen hpre
      ((hdiff_logDeriv.comp (differentiableOn_id.add_const _) hshift_maps).sub hdiff_logDeriv)
      (differentiableOn_const η) ?_ hhalf_mem rfl
    intro z hz
    have h1 : DifferentiableAt ℂ (fun w => logDeriv (sigma L) (w + ω)) z :=
      (hdiff_logDeriv.comp (differentiableOn_id.add_const _) hshift_maps).differentiableAt
        (hopen.mem_nhds hz)
    have h2 : DifferentiableAt ℂ (logDeriv (sigma L)) z :=
      hdiff_logDeriv.differentiableAt (hopen.mem_nhds hz)
    rw [deriv_fun_sub h1 h2, deriv_comp_add_const, deriv_const]
    rw [deriv_logDeriv_sigma L (hshift_maps hz), deriv_logDeriv_sigma L hz, L.weierstrassP_add_coe]
    ring
  refine ⟨η, ?_⟩
  let g : ℂ → ℂ := fun z =>
    sigma L (z + ω) * Complex.exp (-(η * (z + ω / 2))) / sigma L z
  have hg_eq : Set.EqOn g (fun _ => (-1 : ℂ)) L.latticeᶜ := by
    refine IsOpen.eqOn_of_deriv_eq (𝕜 := ℂ) hopen hpre ?_ (differentiableOn_const (-1 : ℂ)) ?_
      hhalf_mem ?_
    · intro z hz
      have hne : sigma L z ≠ 0 := by rwa [ne_eq, sigma_zero_iff]
      have h1 : DifferentiableAt ℂ (fun w => sigma L (w + ω)) z :=
        (differentiable_sigma L).differentiableAt.comp z (differentiableAt_id.add_const _)
      have h2 : DifferentiableAt ℂ (fun w => Complex.exp (-(η * (w + ω / 2)))) z := by
        fun_prop
      exact ((h1.mul h2).div (differentiable_sigma L).differentiableAt hne).differentiableWithinAt
    · intro z hz
      rw [deriv_const]
      have hz_ne : sigma L z ≠ 0 := by rwa [ne_eq, sigma_zero_iff]
      have hzω_ne : sigma L (z + ω) ≠ 0 := by
        rw [ne_eq, sigma_zero_iff]
        exact hshift_maps hz
      have h1 : HasDerivAt (fun w => sigma L (w + ω)) (deriv (sigma L) (z + ω)) z := by
        have hc := ((differentiable_sigma L).differentiableAt (x := z + ω)).hasDerivAt.comp z
          ((hasDerivAt_id' z).add_const (ω : ℂ))
        simpa [Function.comp_def] using hc
      have h2 : HasDerivAt (fun w => Complex.exp (-(η * (w + ω / 2))))
          (Complex.exp (-(η * (z + ω / 2))) * (-η)) z := by
        have hlin : HasDerivAt (fun w : ℂ => -(η * (w + ω / 2))) (-η) z := by
          have := (((hasDerivAt_id' z).add_const ((ω : ℂ) / 2)).const_mul η).fun_neg
          simpa using this
        exact hlin.cexp
      have h3 : HasDerivAt (sigma L) (deriv (sigma L) z) z :=
        (differentiable_sigma L).differentiableAt.hasDerivAt
      have hg_d := (h1.fun_mul h2).fun_div h3 hz_ne
      rw [hg_d.deriv]
      have hη := hlog_eq hz
      simp only [logDeriv_apply] at hη
      have hnum : (deriv (sigma L) (z + ω) * Complex.exp (-(η * (z + ω / 2))) +
          sigma L (z + ω) * (Complex.exp (-(η * (z + ω / 2))) * -η)) * sigma L z -
          sigma L (z + ω) * Complex.exp (-(η * (z + ω / 2))) * deriv (sigma L) z = 0 := by
        have hrel : deriv (sigma L) (z + ω) * sigma L z - sigma L (z + ω) * deriv (sigma L) z =
            η * sigma L (z + ω) * sigma L z := by
          field_simp [hz_ne, hzω_ne] at hη
          linear_combination hη
        linear_combination Complex.exp (-(η * (z + ω / 2))) * hrel
      rw [hnum, zero_div]
    · simp only [g]
      have hring1 : -((ω : ℂ) / 2) + ω = (ω : ℂ) / 2 := by ring
      have hring2 : -((ω : ℂ) / 2) + (ω : ℂ) / 2 = 0 := by ring
      rw [hring1, hring2, mul_zero, neg_zero, Complex.exp_zero, mul_one, sigma_neg]
      have hne : sigma L ((ω : ℂ) / 2) ≠ 0 := by rwa [ne_eq, sigma_zero_iff]
      field_simp [hne]
  have heq_compl : Set.EqOn (fun z => sigma L (z + ω))
      (fun z => -Complex.exp (η * (z + ω / 2)) * sigma L z) L.latticeᶜ := by
    intro z hz
    have hgz := hg_eq hz
    simp only [g] at hgz
    have hne : sigma L z ≠ 0 := by rwa [ne_eq, sigma_zero_iff]
    have hmul : sigma L (z + ω) * Complex.exp (-(η * (z + ω / 2))) = -sigma L z := by
      have := (div_eq_iff hne).mp hgz
      simpa using this
    calc sigma L (z + ω)
        = (sigma L (z + ω) * Complex.exp (-(η * (z + ω / 2)))) *
            Complex.exp (η * (z + ω / 2)) := by
          rw [mul_assoc, ← Complex.exp_add, neg_add_cancel, Complex.exp_zero, mul_one]
      _ = (-sigma L z) * Complex.exp (η * (z + ω / 2)) := by rw [hmul]
      _ = -Complex.exp (η * (z + ω / 2)) * sigma L z := by ring
  have hcont1 : Continuous (fun z => sigma L (z + ω)) :=
    (differentiable_sigma L).continuous.comp (continuous_id.add continuous_const)
  have hcont2 : Continuous (fun z => -Complex.exp (η * (z + ω / 2)) * sigma L z) :=
    (Complex.continuous_exp.comp (continuous_const.mul (continuous_id.add continuous_const))).neg.mul
      (differentiable_sigma L).continuous
  exact fun z => congr_fun (Continuous.ext_on (dense_compl_lattice L) hcont1 hcont2 heq_compl) z

/-- Full lattice quasi-periodicity of `sigma L`. -/
theorem sigma_quasi_periodic (L : PeriodPair) :
    ∃ η₁ η₂ : ℂ, ∀ (z : ℂ) (m n : ℤ),
      sigma L (z + (m : ℂ) * L.ω₁ + (n : ℂ) * L.ω₂) =
        ((-1 : ℂ) ^ (m + n)) *
        Complex.exp (((m : ℂ) * η₁ + (n : ℂ) * η₂) * z +
          (m : ℂ) ^ 2 / 2 * (η₁ * L.ω₁) +
          (m : ℂ) * (n : ℂ) * (η₂ * L.ω₁) +
          (n : ℂ) ^ 2 / 2 * (η₂ * L.ω₂)) * sigma L z := by
  obtain ⟨η₁, hη₁⟩ := sigma_quasi_period_of_half_notMem L ⟨L.ω₁, L.ω₁_mem_lattice⟩
    L.ω₁_div_two_notMem_lattice
  obtain ⟨η₂, hη₂⟩ := sigma_quasi_period_of_half_notMem L ⟨L.ω₂, L.ω₂_mem_lattice⟩
    L.ω₂_div_two_notMem_lattice
  have hstep : ∀ (ω η : ℂ), (∀ w : ℂ, sigma L (w + ω) = -Complex.exp (η * (w + ω / 2)) * sigma L w) →
      ∀ (w : ℂ) (k : ℤ),
        sigma L (w + (k : ℂ) * ω) =
          ((-1 : ℂ) ^ k) * Complex.exp ((k : ℂ) * η * w + (k : ℂ) ^ 2 / 2 * (η * ω)) * sigma L w := by
    intro ω η hω w k
    induction k using Int.induction_on with
    | zero => simp
    | succ k ih =>
      simp only [Int.cast_natCast] at ih
      have hcast : (((k : ℤ) + 1 : ℤ) : ℂ) = (k : ℂ) + 1 := by push_cast; ring
      rw [show w + (((k : ℤ) + 1 : ℤ) : ℂ) * ω = (w + (k : ℂ) * ω) + ω by rw [hcast]; ring]
      rw [hω, ih, zpow_add_one₀ (by norm_num : (-1 : ℂ) ≠ 0)]
      rw [show -Complex.exp (η * (w + (k : ℂ) * ω + ω / 2)) *
          (((-1 : ℂ) ^ (k : ℤ)) * Complex.exp ((k : ℂ) * η * w + (k : ℂ) ^ 2 / 2 * (η * ω)) * sigma L w) =
          ((-1 : ℂ) ^ (k : ℤ) * (-1 : ℂ)) *
          (Complex.exp (η * (w + (k : ℂ) * ω + ω / 2)) *
            Complex.exp ((k : ℂ) * η * w + (k : ℂ) ^ 2 / 2 * (η * ω))) * sigma L w by ring]
      rw [← Complex.exp_add]
      congr 2
      rw [hcast]
      ring_nf
    | pred k ih =>
      simp only [Int.cast_neg, Int.cast_natCast] at ih
      have hcast : (((-(k : ℤ) - 1 : ℤ) : ℂ)) = -(k : ℂ) - 1 := by push_cast; ring
      have hback := hω (w + ((-(k : ℤ) - 1 : ℤ) : ℂ) * ω)
      have hadd : w + ((-(k : ℤ) - 1 : ℤ) : ℂ) * ω + ω = w + (-(k : ℂ)) * ω := by
        rw [hcast]; ring
      rw [hadd, ih] at hback
      have hsolve : sigma L (w + ((-(k : ℤ) - 1 : ℤ) : ℂ) * ω) =
          -Complex.exp (-(η * (w + ((-(k : ℤ) - 1 : ℤ) : ℂ) * ω + ω / 2))) *
            (((-1 : ℂ) ^ (-(k : ℤ))) * Complex.exp (-(k : ℂ) * η * w +
              (-(k : ℂ)) ^ 2 / 2 * (η * ω)) * sigma L w) := by
        calc sigma L (w + ((-(k : ℤ) - 1 : ℤ) : ℂ) * ω)
            = (-Complex.exp (-(η * (w + ((-(k : ℤ) - 1 : ℤ) : ℂ) * ω + ω / 2)))) *
                (-Complex.exp (η * (w + ((-(k : ℤ) - 1 : ℤ) : ℂ) * ω + ω / 2)) *
                  sigma L (w + ((-(k : ℤ) - 1 : ℤ) : ℂ) * ω)) := by
              rw [show (-Complex.exp (-(η * (w + ((-(k : ℤ) - 1 : ℤ) : ℂ) * ω + ω / 2)))) *
                (-Complex.exp (η * (w + ((-(k : ℤ) - 1 : ℤ) : ℂ) * ω + ω / 2)) *
                  sigma L (w + ((-(k : ℤ) - 1 : ℤ) : ℂ) * ω)) =
                (Complex.exp (-(η * (w + ((-(k : ℤ) - 1 : ℤ) : ℂ) * ω + ω / 2))) *
                  Complex.exp (η * (w + ((-(k : ℤ) - 1 : ℤ) : ℂ) * ω + ω / 2))) *
                  sigma L (w + ((-(k : ℤ) - 1 : ℤ) : ℂ) * ω) by ring]
              rw [← Complex.exp_add, neg_add_cancel, Complex.exp_zero, one_mul]
          _ = _ := by rw [← hback]
      rw [hsolve, zpow_sub_one₀ (by norm_num : (-1 : ℂ) ≠ 0)]
      have hneg1 : ((-1 : ℂ)⁻¹) = -1 := by norm_num
      rw [hneg1]
      rw [show -Complex.exp (-(η * (w + ((-(k : ℤ) - 1 : ℤ) : ℂ) * ω + ω / 2))) *
          (((-1 : ℂ) ^ (-(k : ℤ))) * Complex.exp (-(k : ℂ) * η * w +
            (-(k : ℂ)) ^ 2 / 2 * (η * ω)) * sigma L w) =
          ((-1 : ℂ) ^ (-(k : ℤ)) * (-1 : ℂ)) *
          (Complex.exp (-(η * (w + ((-(k : ℤ) - 1 : ℤ) : ℂ) * ω + ω / 2))) *
            Complex.exp (-(k : ℂ) * η * w + (-(k : ℂ)) ^ 2 / 2 * (η * ω))) * sigma L w by ring]
      rw [← Complex.exp_add]
      congr 2
      rw [hcast]
      ring_nf
  refine ⟨η₁, η₂, fun z m n => ?_⟩
  rw [hstep L.ω₂ η₂ hη₂ (z + (m : ℂ) * L.ω₁) n]
  rw [hstep L.ω₁ η₁ hη₁ z m]
  rw [zpow_add₀ (by norm_num : (-1 : ℂ) ≠ 0)]
  rw [show ((-1 : ℂ) ^ n) * Complex.exp ((n : ℂ) * η₂ * (z + (m : ℂ) * L.ω₁) +
        (n : ℂ) ^ 2 / 2 * (η₂ * L.ω₂)) *
      (((-1 : ℂ) ^ m) * Complex.exp ((m : ℂ) * η₁ * z + (m : ℂ) ^ 2 / 2 * (η₁ * L.ω₁)) * sigma L z) =
      ((-1 : ℂ) ^ m * (-1 : ℂ) ^ n) *
      (Complex.exp ((n : ℂ) * η₂ * (z + (m : ℂ) * L.ω₁) + (n : ℂ) ^ 2 / 2 * (η₂ * L.ω₂)) *
        Complex.exp ((m : ℂ) * η₁ * z + (m : ℂ) ^ 2 / 2 * (η₁ * L.ω₁))) * sigma L z by ring]
  rw [← Complex.exp_add]
  congr 2
  ring_nf

/-- At every lattice point `ω ∈ L.lattice`, `deriv (sigma L) ω ≠ 0` (every zero is simple). -/
lemma deriv_sigma_ne_zero_of_mem_lattice (L : PeriodPair) {ω : ℂ} (hω : ω ∈ L.lattice) :
    deriv (sigma L) ω ≠ 0 := by
  obtain ⟨m, n, hmn⟩ := PeriodPair.mem_lattice.mp hω
  obtain ⟨η₁, η₂, hqp⟩ := sigma_quasi_periodic L
  let φ : ℂ → ℂ := fun z =>
    ((-1 : ℂ) ^ (m + n)) *
    Complex.exp (((m : ℂ) * η₁ + (n : ℂ) * η₂) * z +
      (m : ℂ) ^ 2 / 2 * (η₁ * L.ω₁) +
      (m : ℂ) * (n : ℂ) * (η₂ * L.ω₁) +
      (n : ℂ) ^ 2 / 2 * (η₂ * L.ω₂))
  have hφ_diff : DifferentiableAt ℂ φ 0 := by
    dsimp only [φ]
    fun_prop
  have heq : (fun z => sigma L (z + ω)) = (fun z => φ z * sigma L z) := by
    ext z
    rw [← hmn, ← add_assoc]
    exact hqp z m n
  have h1 : HasDerivAt (fun z => sigma L (z + ω)) (deriv (sigma L) ω) 0 := by
    have h0 : HasDerivAt (fun z : ℂ => z + ω) 1 0 := (hasDerivAt_id' (0 : ℂ)).add_const ω
    have hs : HasDerivAt (sigma L) (deriv (sigma L) (0 + ω)) (0 + ω) :=
      (differentiable_sigma L).differentiableAt.hasDerivAt
    simpa [Function.comp_def] using hs.comp 0 h0
  have h2 : HasDerivAt (fun z => φ z * sigma L z) (deriv φ 0 * sigma L 0 + φ 0 * deriv (sigma L) 0) 0 :=
    hφ_diff.hasDerivAt.fun_mul (differentiable_sigma L).differentiableAt.hasDerivAt
  rw [heq] at h1
  have hval := h1.unique h2
  rw [sigma_zero, deriv_sigma_zero, mul_zero, zero_add, mul_one] at hval
  rw [hval]
  exact mul_ne_zero (zpow_ne_zero _ (by norm_num)) (Complex.exp_ne_zero _)

/-- The compact fundamental parallelogram `{s • ω₁ + t • ω₂ | s, t ∈ [0, 1]}`. -/
def fundamentalParallelogram (L : PeriodPair) : Set ℂ :=
  (fun p : ℝ × ℝ => (p.1 : ℂ) * L.ω₁ + (p.2 : ℂ) * L.ω₂) '' (Set.Icc 0 1 ×ˢ Set.Icc 0 1)

lemma isCompact_fundamentalParallelogram (L : PeriodPair) :
    IsCompact (fundamentalParallelogram L) := by
  refine (isCompact_Icc.prod isCompact_Icc).image ?_
  fun_prop

lemma fundamentalParallelogram_nonempty (L : PeriodPair) :
    (fundamentalParallelogram L).Nonempty :=
  ⟨0, ⟨(0, 0), ⟨⟨le_rfl, zero_le_one⟩, ⟨le_rfl, zero_le_one⟩⟩, by simp⟩⟩

lemma norm_le_of_mem_fundamentalParallelogram {L : PeriodPair} {z₀ : ℂ}
    (hz₀ : z₀ ∈ fundamentalParallelogram L) : ‖z₀‖ ≤ ‖L.ω₁‖ + ‖L.ω₂‖ := by
  rcases hz₀ with ⟨⟨s, t⟩, ⟨hs, ht⟩, rfl⟩
  calc ‖(s : ℂ) * L.ω₁ + (t : ℂ) * L.ω₂‖
      ≤ ‖(s : ℂ) * L.ω₁‖ + ‖(t : ℂ) * L.ω₂‖ := norm_add_le _ _
    _ = |s| * ‖L.ω₁‖ + |t| * ‖L.ω₂‖ := by simp [Real.norm_eq_abs]
    _ ≤ 1 * ‖L.ω₁‖ + 1 * ‖L.ω₂‖ := by
        rw [abs_of_nonneg hs.1, abs_of_nonneg ht.1]
        gcongr
        · exact hs.2
        · exact ht.2
    _ = ‖L.ω₁‖ + ‖L.ω₂‖ := by ring

/-- Shared quadratic bound for the quasi-periodicity exponent. -/
lemma norm_quasi_exp_le (L : PeriodPair) (η₁ η₂ z₀ : ℂ) (m n : ℤ) (U : ℝ)
    (hU : 1 ≤ U) (hz₀ : ‖z₀‖ ≤ ‖L.ω₁‖ + ‖L.ω₂‖)
    (hm : |(m : ℝ)| ≤ U) (hn : |(n : ℝ)| ≤ U) :
    ‖((m : ℂ) * η₁ + (n : ℂ) * η₂) * z₀ +
      (m : ℂ) ^ 2 / 2 * (η₁ * L.ω₁) +
      (m : ℂ) * (n : ℂ) * (η₂ * L.ω₁) +
      (n : ℂ) ^ 2 / 2 * (η₂ * L.ω₂)‖ ≤
    ((‖η₁‖ + ‖η₂‖) * (‖L.ω₁‖ + ‖L.ω₂‖) + ‖η₁ * L.ω₁‖ / 2 + ‖η₂ * L.ω₁‖ + ‖η₂ * L.ω₂‖ / 2 + 1) *
      U ^ 2 := by
  have hU2 : U ≤ U ^ 2 := by nlinarith
  have h1 : ‖((m : ℂ) * η₁ + (n : ℂ) * η₂) * z₀‖ ≤
      (‖η₁‖ + ‖η₂‖) * (‖L.ω₁‖ + ‖L.ω₂‖) * U ^ 2 := by
    calc ‖((m : ℂ) * η₁ + (n : ℂ) * η₂) * z₀‖
        = ‖(m : ℂ) * η₁ + (n : ℂ) * η₂‖ * ‖z₀‖ := norm_mul _ _
      _ ≤ (‖(m : ℂ) * η₁‖ + ‖(n : ℂ) * η₂‖) * (‖L.ω₁‖ + ‖L.ω₂‖) := by
          gcongr; exact norm_add_le _ _
      _ = (|(m : ℝ)| * ‖η₁‖ + |(n : ℝ)| * ‖η₂‖) * (‖L.ω₁‖ + ‖L.ω₂‖) := by
          simp [Complex.norm_intCast]
      _ ≤ (U * ‖η₁‖ + U * ‖η₂‖) * (‖L.ω₁‖ + ‖L.ω₂‖) := by gcongr
      _ = (‖η₁‖ + ‖η₂‖) * (‖L.ω₁‖ + ‖L.ω₂‖) * U := by ring
      _ ≤ (‖η₁‖ + ‖η₂‖) * (‖L.ω₁‖ + ‖L.ω₂‖) * U ^ 2 := by gcongr
  have h2 : ‖(m : ℂ) ^ 2 / 2 * (η₁ * L.ω₁)‖ ≤ (‖η₁ * L.ω₁‖ / 2) * U ^ 2 := by
    rw [norm_mul, norm_div, norm_pow, Complex.norm_intCast, Complex.norm_ofNat]
    have hmsq : |(m : ℝ)| ^ 2 ≤ U ^ 2 := by nlinarith [abs_nonneg (m : ℝ)]
    calc |(m : ℝ)| ^ 2 / 2 * ‖η₁ * L.ω₁‖
        ≤ U ^ 2 / 2 * ‖η₁ * L.ω₁‖ := by gcongr
      _ = (‖η₁ * L.ω₁‖ / 2) * U ^ 2 := by ring
  have h3 : ‖(m : ℂ) * (n : ℂ) * (η₂ * L.ω₁)‖ ≤ ‖η₂ * L.ω₁‖ * U ^ 2 := by
    rw [norm_mul, norm_mul, Complex.norm_intCast, Complex.norm_intCast]
    have hmn : |(m : ℝ)| * |(n : ℝ)| ≤ U ^ 2 := by
      nlinarith [abs_nonneg (m : ℝ), abs_nonneg (n : ℝ)]
    calc |(m : ℝ)| * |(n : ℝ)| * ‖η₂ * L.ω₁‖
        ≤ U ^ 2 * ‖η₂ * L.ω₁‖ := by gcongr
      _ = ‖η₂ * L.ω₁‖ * U ^ 2 := by ring
  have h4 : ‖(n : ℂ) ^ 2 / 2 * (η₂ * L.ω₂)‖ ≤ (‖η₂ * L.ω₂‖ / 2) * U ^ 2 := by
    rw [norm_mul, norm_div, norm_pow, Complex.norm_intCast, Complex.norm_ofNat]
    have hnsq : |(n : ℝ)| ^ 2 ≤ U ^ 2 := by nlinarith [abs_nonneg (n : ℝ)]
    calc |(n : ℝ)| ^ 2 / 2 * ‖η₂ * L.ω₂‖
        ≤ U ^ 2 / 2 * ‖η₂ * L.ω₂‖ := by gcongr
      _ = (‖η₂ * L.ω₂‖ / 2) * U ^ 2 := by ring
  have htri : ‖((m : ℂ) * η₁ + (n : ℂ) * η₂) * z₀ +
      (m : ℂ) ^ 2 / 2 * (η₁ * L.ω₁) +
      (m : ℂ) * (n : ℂ) * (η₂ * L.ω₁) +
      (n : ℂ) ^ 2 / 2 * (η₂ * L.ω₂)‖ ≤
      ‖((m : ℂ) * η₁ + (n : ℂ) * η₂) * z₀‖ +
      ‖(m : ℂ) ^ 2 / 2 * (η₁ * L.ω₁)‖ +
      ‖(m : ℂ) * (n : ℂ) * (η₂ * L.ω₁)‖ +
      ‖(n : ℂ) ^ 2 / 2 * (η₂ * L.ω₂)‖ := by
    calc ‖_‖ ≤ ‖((m : ℂ) * η₁ + (n : ℂ) * η₂) * z₀ +
          (m : ℂ) ^ 2 / 2 * (η₁ * L.ω₁) +
          (m : ℂ) * (n : ℂ) * (η₂ * L.ω₁)‖ + ‖(n : ℂ) ^ 2 / 2 * (η₂ * L.ω₂)‖ := norm_add_le _ _
      _ ≤ (‖((m : ℂ) * η₁ + (n : ℂ) * η₂) * z₀ +
          (m : ℂ) ^ 2 / 2 * (η₁ * L.ω₁)‖ + ‖(m : ℂ) * (n : ℂ) * (η₂ * L.ω₁)‖) + _ := by
            gcongr; exact norm_add_le _ _
      _ ≤ _ := by gcongr; exact norm_add_le _ _
  have hU2_nn : 0 ≤ U ^ 2 := by positivity
  linarith

/-- Every `w : ℂ` decomposes as `w = z₀ + m * L.ω₁ + n * L.ω₂` with `z₀` in the compact
fundamental parallelogram and `|m|, |n| ≤ K_L * ‖w‖ + 1`. -/
lemma exists_fundamental_decomp (L : PeriodPair) :
    ∃ K_L : ℝ, 0 < K_L ∧ ∀ w : ℂ, ∃ (z₀ : ℂ) (m n : ℤ),
      z₀ ∈ fundamentalParallelogram L ∧
      w = z₀ + (m : ℂ) * L.ω₁ + (n : ℂ) * L.ω₂ ∧
      |(m : ℝ)| ≤ K_L * ‖w‖ + 1 ∧
      |(n : ℝ)| ≤ K_L * ‖w‖ + 1 := by
  let f : ℂ →L[ℝ] (Fin 2 → ℝ) :=
    (L.basis.equivFun.toLinearMap).toContinuousLinearMap
  obtain ⟨K₀, hK₀, hbound⟩ := f.bound
  refine ⟨K₀, hK₀, fun w => ?_⟩
  let x : ℝ := L.basis.equivFun w 0
  let y : ℝ := L.basis.equivFun w 1
  let m : ℤ := ⌊x⌋
  let n : ℤ := ⌊y⌋
  let s : ℝ := x - m
  let t : ℝ := y - n
  let z₀ : ℂ := (s : ℂ) * L.ω₁ + (t : ℂ) * L.ω₂
  have hs : s ∈ Set.Icc (0 : ℝ) 1 :=
    ⟨sub_nonneg.mpr (Int.floor_le x), le_of_lt (by linarith [Int.lt_floor_add_one x])⟩
  have ht : t ∈ Set.Icc (0 : ℝ) 1 :=
    ⟨sub_nonneg.mpr (Int.floor_le y), le_of_lt (by linarith [Int.lt_floor_add_one y])⟩
  have hz₀_mem : z₀ ∈ fundamentalParallelogram L :=
    ⟨(s, t), ⟨hs, ht⟩, rfl⟩
  have hw_eq : w = z₀ + (m : ℂ) * L.ω₁ + (n : ℂ) * L.ω₂ := by
    have hrepr := L.basis.sum_equivFun w
    rw [Fin.sum_univ_two, PeriodPair.basis_zero, PeriodPair.basis_one] at hrepr
    simp only [Complex.real_smul] at hrepr
    rw [← hrepr]
    dsimp only [z₀, s, t, x, y]
    push_cast
    ring
  have hfw : ‖f w‖ ≤ K₀ * ‖w‖ := hbound w
  have hx_le : |x| ≤ K₀ * ‖w‖ := by
    have h0 : ‖f w 0‖ ≤ ‖f w‖ := norm_le_pi_norm (f w) 0
    simpa [f, x, Real.norm_eq_abs] using h0.trans hfw
  have hy_le : |y| ≤ K₀ * ‖w‖ := by
    have h1 : ‖f w 1‖ ≤ ‖f w‖ := norm_le_pi_norm (f w) 1
    simpa [f, y, Real.norm_eq_abs] using h1.trans hfw
  have hm_le : |(m : ℝ)| ≤ K₀ * ‖w‖ + 1 := by
    rw [abs_le] at hx_le ⊢
    constructor <;> linarith [Int.floor_le x, Int.lt_floor_add_one x]
  have hn_le : |(n : ℝ)| ≤ K₀ * ‖w‖ + 1 := by
    rw [abs_le] at hy_le ⊢
    constructor <;> linarith [Int.floor_le y, Int.lt_floor_add_one y]
  exact ⟨z₀, m, n, hz₀_mem, hw_eq, hm_le, hn_le⟩

/-- Order-2 growth bound for the Weierstrass σ-function:
`∃ C ≥ 1, ∃ c > 0, ∀ w : ℂ, ‖sigma L w‖ ≤ C * Real.exp (c * ‖w‖ ^ 2)`. -/
theorem sigma_growth_bound (L : PeriodPair) :
    ∃ C : ℝ, 1 ≤ C ∧ ∃ c : ℝ, 0 < c ∧ ∀ w : ℂ, ‖sigma L w‖ ≤ C * Real.exp (c * ‖w‖ ^ 2) := by
  obtain ⟨η₁, η₂, hqp⟩ := sigma_quasi_periodic L
  obtain ⟨K_L, hKL, hdecomp⟩ := exists_fundamental_decomp L
  obtain ⟨z_max, _, hz_max⟩ := (isCompact_fundamentalParallelogram L).exists_isMaxOn
    (fundamentalParallelogram_nonempty L)
    (differentiable_sigma L).continuous.norm.continuousOn
  let M₀ : ℝ := max 1 ‖sigma L z_max‖
  let B : ℝ := (‖η₁‖ + ‖η₂‖) * (‖L.ω₁‖ + ‖L.ω₂‖) + ‖η₁ * L.ω₁‖ / 2 + ‖η₂ * L.ω₁‖ + ‖η₂ * L.ω₂‖ / 2 + 1
  have hB : 0 < B := by positivity
  let c : ℝ := 2 * B * K_L ^ 2 + 1
  have hc : 0 < c := by positivity
  let C : ℝ := M₀ * Real.exp (2 * B)
  have hC : 1 ≤ C := by
    have hM1 : 1 ≤ M₀ := le_max_left _ _
    have he1 : 1 ≤ Real.exp (2 * B) := Real.one_le_exp (by positivity)
    nlinarith
  refine ⟨C, hC, c, hc, fun w => ?_⟩
  obtain ⟨z₀, m, n, hz₀_mem, hw_eq, hm_le, hn_le⟩ := hdecomp w
  have hz₀_norm := norm_le_of_mem_fundamentalParallelogram hz₀_mem
  have hsig_z₀ : ‖sigma L z₀‖ ≤ M₀ := (hz_max hz₀_mem).trans (le_max_right _ _)
  let E : ℂ := ((m : ℂ) * η₁ + (n : ℂ) * η₂) * z₀ +
    (m : ℂ) ^ 2 / 2 * (η₁ * L.ω₁) +
    (m : ℂ) * (n : ℂ) * (η₂ * L.ω₁) +
    (n : ℂ) ^ 2 / 2 * (η₂ * L.ω₂)
  have hσ_norm : ‖sigma L w‖ = Real.exp E.re * ‖sigma L z₀‖ := by
    rw [hw_eq, hqp z₀ m n, norm_mul, norm_mul, norm_zpow, norm_neg, norm_one, one_zpow, one_mul,
      Complex.norm_exp]
  let U : ℝ := K_L * ‖w‖ + 1
  have hU_ge1 : 1 ≤ U := by linarith [mul_nonneg hKL.le (norm_nonneg w)]
  have hE_le : E.re ≤ B * U ^ 2 :=
    (Complex.re_le_norm E).trans (norm_quasi_exp_le L η₁ η₂ z₀ m n U hU_ge1 hz₀_norm hm_le hn_le)
  have hU2_le : U ^ 2 ≤ 2 * K_L ^ 2 * ‖w‖ ^ 2 + 2 := by
    have hsq : 0 ≤ (K_L * ‖w‖ - 1) ^ 2 := sq_nonneg _
    dsimp only [U]
    linarith
  have hE_final : E.re ≤ 2 * B + c * ‖w‖ ^ 2 := by
    have h1 : B * U ^ 2 ≤ B * (2 * K_L ^ 2 * ‖w‖ ^ 2 + 2) :=
      mul_le_mul_of_nonneg_left hU2_le hB.le
    have h2 : 0 ≤ ‖w‖ ^ 2 := sq_nonneg _
    dsimp only [c]
    linarith
  calc ‖sigma L w‖
      = Real.exp E.re * ‖sigma L z₀‖ := hσ_norm
    _ ≤ Real.exp (2 * B + c * ‖w‖ ^ 2) * M₀ := by gcongr
    _ = C * Real.exp (c * ‖w‖ ^ 2) := by
        rw [Real.exp_add]
        dsimp only [C]
        ring

/-! ### Section 5: Global Entire Functions `Theta0, Theta1, Theta2` & Growth Bound -/

/-- `Θ₂(w) = σ(w)³`. -/
def Theta2 (L : PeriodPair) (w : ℂ) : ℂ :=
  (sigma L w) ^ 3

/-- `Θ₀(w) = σ(w)³ ℘(w)` (which vanishes at every lattice point, matching its analytic extension). -/
def Theta0 (L : PeriodPair) (w : ℂ) : ℂ :=
  (sigma L w) ^ 3 * L.weierstrassP w

/-- `Θ₁(w) = (1/2) σ(w)³ ℘'(w)` away from `L.lattice`, extended analytically by `-σ'(w)³` on `L.lattice`. -/
def Theta1 (L : PeriodPair) (w : ℂ) : ℂ :=
  if w ∈ L.lattice then -(deriv (sigma L) w) ^ 3 else (1 / 2) * (sigma L w) ^ 3 * L.derivWeierstrassP w

lemma Theta0_eq_of_notMem (L : PeriodPair) {w : ℂ} (_hw : w ∉ L.lattice) :
    Theta0 L w = (sigma L w) ^ 3 * L.weierstrassP w := rfl

lemma Theta1_eq_of_notMem (L : PeriodPair) {w : ℂ} (hw : w ∉ L.lattice) :
    Theta1 L w = (1 / 2) * (sigma L w) ^ 3 * L.derivWeierstrassP w := by
  simp [Theta1, hw]

theorem differentiable_Theta2 (L : PeriodPair) : Differentiable ℂ (Theta2 L) :=
  (differentiable_sigma L).pow 3

theorem differentiable_Theta0 (L : PeriodPair) : Differentiable ℂ (Theta0 L) := by
  intro w₀
  by_cases hw₀ : w₀ ∈ L.lattice
  · have hnhds : ((L.lattice : Set ℂ) \ {w₀})ᶜ ∈ 𝓝 w₀ := L.compl_lattice_sdiff_singleton_mem_nhds w₀
    have hdiff_punct : DifferentiableOn ℂ (Theta0 L) (((L.lattice : Set ℂ) \ {w₀})ᶜ \ {w₀}) := by
      intro w hw
      have hwL : w ∉ L.lattice := fun hmem => hw.1 ⟨hmem, hw.2⟩
      have h1 : DifferentiableAt ℂ (fun z => (sigma L z) ^ 3) w :=
        ((differentiable_sigma L).pow 3).differentiableAt
      have h2 : DifferentiableAt ℂ L.weierstrassP w :=
        L.differentiableOn_weierstrassP.differentiableAt (L.isClosed_lattice.isOpen_compl.mem_nhds hwL)
      exact (h1.mul h2).differentiableWithinAt
    have hcont : ContinuousAt (Theta0 L) w₀ := by
      have hsig0 : sigma L w₀ = 0 := (sigma_zero_iff L w₀).mpr hw₀
      have hval0 : Theta0 L w₀ = 0 := by simp [Theta0, hsig0]
      rw [ContinuousAt, hval0]
      have hslope : Tendsto (fun w => (sigma L w - sigma L w₀) / (w - w₀)) (𝓝[≠] w₀)
          (𝓝 (deriv (sigma L) w₀)) :=
        (hasDerivAt_iff_tendsto_slope.mp (differentiable_sigma L).differentiableAt.hasDerivAt).congr
          (fun w => by simp [slope_def_field])
      have hP_cont : Tendsto (L.weierstrassPExcept w₀) (𝓝[≠] w₀) (𝓝 (L.weierstrassPExcept w₀ w₀)) :=
        (L.analyticAt_weierstrassPExcept w₀).continuousAt.tendsto.mono_left nhdsWithin_le_nhds
      have hsig_cont : Tendsto (sigma L) (𝓝[≠] w₀) (𝓝 0) := by
        have hc : ContinuousAt (sigma L) w₀ := (differentiable_sigma L).continuous.continuousAt
        rw [ContinuousAt, hsig0] at hc
        exact hc.mono_left nhdsWithin_le_nhds
      have htend_ne : Tendsto (Theta0 L) (𝓝[≠] w₀) (𝓝 0) := by
        have hcomb : Tendsto (fun w =>
            (sigma L w) ^ 3 * (L.weierstrassPExcept w₀ w - 1 / w₀ ^ 2) +
            ((sigma L w - sigma L w₀) / (w - w₀)) ^ 2 * sigma L w) (𝓝[≠] w₀)
            (𝓝 (0 ^ 3 * (L.weierstrassPExcept w₀ w₀ - 1 / w₀ ^ 2) +
              (deriv (sigma L) w₀) ^ 2 * 0)) :=
          ((hsig_cont.pow 3).mul (hP_cont.sub tendsto_const_nhds)).add
            ((hslope.pow 2).mul hsig_cont)
        simp only [zero_pow (by norm_num : 3 ≠ 0), zero_mul, mul_zero, add_zero] at hcomb
        refine hcomb.congr' ?_
        filter_upwards [self_mem_nhdsWithin] with w hw
        have hw_sub : w - w₀ ≠ 0 := sub_ne_zero.mpr hw
        simp only [Theta0, hsig0, sub_zero]
        rw [← L.weierstrassPExcept_add ⟨w₀, hw₀⟩ w]
        field_simp [hw_sub]
        ring
      rw [← nhdsNE_sup_pure, tendsto_sup]
      exact ⟨htend_ne, by simpa [hval0] using tendsto_pure_nhds (Theta0 L) w₀⟩
    exact ((Complex.differentiableOn_compl_singleton_and_continuousAt_iff hnhds).mp
      ⟨hdiff_punct, hcont⟩).differentiableAt hnhds
  · have h1 : DifferentiableAt ℂ (fun z => (sigma L z) ^ 3) w₀ :=
      ((differentiable_sigma L).pow 3).differentiableAt
    have h2 : DifferentiableAt ℂ L.weierstrassP w₀ :=
      L.differentiableOn_weierstrassP.differentiableAt (L.isClosed_lattice.isOpen_compl.mem_nhds hw₀)
    exact h1.mul h2

theorem differentiable_Theta1 (L : PeriodPair) : Differentiable ℂ (Theta1 L) := by
  intro w₀
  by_cases hw₀ : w₀ ∈ L.lattice
  · have hnhds : ((L.lattice : Set ℂ) \ {w₀})ᶜ ∈ 𝓝 w₀ := L.compl_lattice_sdiff_singleton_mem_nhds w₀
    have hdiff_punct : DifferentiableOn ℂ (Theta1 L) (((L.lattice : Set ℂ) \ {w₀})ᶜ \ {w₀}) := by
      intro w hw
      have hwL : w ∉ L.lattice := fun hmem => hw.1 ⟨hmem, hw.2⟩
      have h1 : DifferentiableAt ℂ (fun z => (1 / 2 : ℂ) * (sigma L z) ^ 3 * L.derivWeierstrassP z) w :=
        (((differentiable_sigma L).pow 3).differentiableAt.const_mul (1 / 2 : ℂ)).mul
          (L.differentiableOn_derivWeierstrassP.differentiableAt
            (L.isClosed_lattice.isOpen_compl.mem_nhds hwL))
      have heq : Theta1 L =ᶠ[𝓝 w] (fun z => (1 / 2 : ℂ) * (sigma L z) ^ 3 * L.derivWeierstrassP z) := by
        filter_upwards [L.isClosed_lattice.isOpen_compl.mem_nhds hwL] with z hz
        exact Theta1_eq_of_notMem L hz
      exact (h1.congr_of_eventuallyEq heq).differentiableWithinAt
    have hcont : ContinuousAt (Theta1 L) w₀ := by
      have hsig0 : sigma L w₀ = 0 := (sigma_zero_iff L w₀).mpr hw₀
      have hval0 : Theta1 L w₀ = -(deriv (sigma L) w₀) ^ 3 := by simp [Theta1, hw₀]
      rw [ContinuousAt, hval0]
      have hslope : Tendsto (fun w => (sigma L w - sigma L w₀) / (w - w₀)) (𝓝[≠] w₀)
          (𝓝 (deriv (sigma L) w₀)) :=
        (hasDerivAt_iff_tendsto_slope.mp (differentiable_sigma L).differentiableAt.hasDerivAt).congr
          (fun w => by simp [slope_def_field])
      have hP'_cont : Tendsto (L.derivWeierstrassPExcept w₀) (𝓝[≠] w₀)
          (𝓝 (L.derivWeierstrassPExcept w₀ w₀)) :=
        (L.analyticAt_derivWeierstrassPExcept w₀).continuousAt.tendsto.mono_left nhdsWithin_le_nhds
      have hsig_cont : Tendsto (sigma L) (𝓝[≠] w₀) (𝓝 0) := by
        have hc : ContinuousAt (sigma L) w₀ := (differentiable_sigma L).continuous.continuousAt
        rw [ContinuousAt, hsig0] at hc
        exact hc.mono_left nhdsWithin_le_nhds
      have htend_ne : Tendsto (Theta1 L) (𝓝[≠] w₀) (𝓝 (-(deriv (sigma L) w₀) ^ 3)) := by
        have hcomb : Tendsto (fun w =>
            (1 / 2 : ℂ) * (sigma L w) ^ 3 * L.derivWeierstrassPExcept w₀ w -
            ((sigma L w - sigma L w₀) / (w - w₀)) ^ 3) (𝓝[≠] w₀)
            (𝓝 ((1 / 2 : ℂ) * 0 ^ 3 * L.derivWeierstrassPExcept w₀ w₀ -
              (deriv (sigma L) w₀) ^ 3)) :=
          (((hsig_cont.pow 3).const_mul (1 / 2 : ℂ)).mul hP'_cont).sub (hslope.pow 3)
        simp only [zero_pow (by norm_num : 3 ≠ 0), mul_zero, zero_mul, zero_sub] at hcomb
        refine hcomb.congr' ?_
        have hmem_punct : ((L.lattice : Set ℂ) \ {w₀})ᶜ ∈ 𝓝[≠] w₀ := nhdsWithin_le_nhds hnhds
        filter_upwards [self_mem_nhdsWithin, hmem_punct] with w hw hwnot
        have hwL : w ∉ L.lattice := fun hmem => hwnot ⟨hmem, hw⟩
        have hw_sub : w - w₀ ≠ 0 := sub_ne_zero.mpr hw
        rw [Theta1_eq_of_notMem L hwL, hsig0, sub_zero, ← L.derivWeierstrassPExcept_sub ⟨w₀, hw₀⟩ w]
        field_simp [hw_sub]
      rw [← nhdsNE_sup_pure, tendsto_sup]
      exact ⟨htend_ne, by simpa [hval0] using tendsto_pure_nhds (Theta1 L) w₀⟩
    exact ((Complex.differentiableOn_compl_singleton_and_continuousAt_iff hnhds).mp
      ⟨hdiff_punct, hcont⟩).differentiableAt hnhds
  · have h1 : DifferentiableAt ℂ (fun z => (1 / 2 : ℂ) * (sigma L z) ^ 3 * L.derivWeierstrassP z) w₀ :=
      (((differentiable_sigma L).pow 3).differentiableAt.const_mul (1 / 2 : ℂ)).mul
        (L.differentiableOn_derivWeierstrassP.differentiableAt
          (L.isClosed_lattice.isOpen_compl.mem_nhds hw₀))
    have heq : Theta1 L =ᶠ[𝓝 w₀] (fun z => (1 / 2 : ℂ) * (sigma L z) ^ 3 * L.derivWeierstrassP z) := by
      filter_upwards [L.isClosed_lattice.isOpen_compl.mem_nhds hw₀] with z hz
      exact Theta1_eq_of_notMem L hz
    exact h1.congr_of_eventuallyEq heq

/-- Uniform order-2 growth bound for the global entire functions `Theta0, Theta1, Theta2`. -/
theorem theta_growth_bound (L : PeriodPair) :
    ∃ C_Θ : ℝ, 1 ≤ C_Θ ∧ ∃ c_Θ : ℝ, 0 < c_Θ ∧
      ∀ w : ℂ, max (‖Theta0 L w‖) (max (‖Theta1 L w‖) (‖Theta2 L w‖)) ≤
        C_Θ * Real.exp (c_Θ * ‖w‖ ^ 2) := by
  obtain ⟨η₁, η₂, hqp⟩ := sigma_quasi_periodic L
  obtain ⟨K_L, hKL, hdecomp⟩ := exists_fundamental_decomp L
  let mult : ℤ → ℤ → ℂ → ℂ := fun m n z =>
    (((-1 : ℂ) ^ (m + n)) *
      Complex.exp (((m : ℂ) * η₁ + (n : ℂ) * η₂) * z +
        (m : ℂ) ^ 2 / 2 * (η₁ * L.ω₁) +
        (m : ℂ) * (n : ℂ) * (η₂ * L.ω₁) +
        (n : ℂ) ^ 2 / 2 * (η₂ * L.ω₂))) ^ 3
  have hT2_qp : ∀ (z : ℂ) (m n : ℤ),
      Theta2 L (z + (m : ℂ) * L.ω₁ + (n : ℂ) * L.ω₂) = mult m n z * Theta2 L z := by
    intro z m n
    simp only [Theta2, mult, hqp z m n, mul_pow]
  have hT0_qp : ∀ (z : ℂ) (m n : ℤ),
      Theta0 L (z + (m : ℂ) * L.ω₁ + (n : ℂ) * L.ω₂) = mult m n z * Theta0 L z := by
    intro z m n
    have hlat : (m : ℂ) * L.ω₁ + (n : ℂ) * L.ω₂ ∈ L.lattice :=
      PeriodPair.mem_lattice.mpr ⟨m, n, rfl⟩
    have hP : L.weierstrassP (z + (m : ℂ) * L.ω₁ + (n : ℂ) * L.ω₂) = L.weierstrassP z := by
      rw [add_assoc]
      exact L.weierstrassP_add_coe z ⟨_, hlat⟩
    simp only [Theta0, mult, hqp z m n, hP, mul_pow]
    ring
  have hT1_qp : ∀ (z : ℂ) (m n : ℤ),
      Theta1 L (z + (m : ℂ) * L.ω₁ + (n : ℂ) * L.ω₂) = mult m n z * Theta1 L z := by
    intro z m n
    have hlat : (m : ℂ) * L.ω₁ + (n : ℂ) * L.ω₂ ∈ L.lattice :=
      PeriodPair.mem_lattice.mpr ⟨m, n, rfl⟩
    have heq_compl : Set.EqOn (fun w => Theta1 L (w + (m : ℂ) * L.ω₁ + (n : ℂ) * L.ω₂))
        (fun w => mult m n w * Theta1 L w) L.latticeᶜ := by
      intro w hw
      have hw_shift : w + (m : ℂ) * L.ω₁ + (n : ℂ) * L.ω₂ ∉ L.lattice := by
        intro hmem
        rw [add_assoc] at hmem
        exact hw (by simpa using sub_mem hmem hlat)
      have hP' : L.derivWeierstrassP (w + (m : ℂ) * L.ω₁ + (n : ℂ) * L.ω₂) =
          L.derivWeierstrassP w := by
        rw [add_assoc]
        exact L.derivWeierstrassP_add_coe w ⟨_, hlat⟩
      dsimp only
      rw [Theta1_eq_of_notMem L hw_shift, Theta1_eq_of_notMem L hw, hqp w m n, hP']
      dsimp only [mult]
      ring
    have hc1 : Continuous (fun w => Theta1 L (w + (m : ℂ) * L.ω₁ + (n : ℂ) * L.ω₂)) :=
      (differentiable_Theta1 L).continuous.comp
        ((continuous_id.add continuous_const).add continuous_const)
    have hc2 : Continuous (fun w => mult m n w * Theta1 L w) := by
      dsimp only [mult]
      refine ((continuous_const.mul (Complex.continuous_exp.comp ?_)).pow 3).mul
        (differentiable_Theta1 L).continuous
      fun_prop
    exact congr_fun (Continuous.ext_on (dense_compl_lattice L) hc1 hc2 heq_compl) z
  let Mfun : ℂ → ℝ := fun w => max (‖Theta0 L w‖) (max (‖Theta1 L w‖) (‖Theta2 L w‖))
  have hMfun_cont : Continuous Mfun :=
    (differentiable_Theta0 L).continuous.norm.max
      ((differentiable_Theta1 L).continuous.norm.max (differentiable_Theta2 L).continuous.norm)
  obtain ⟨z_max, _, hz_max⟩ := (isCompact_fundamentalParallelogram L).exists_isMaxOn
    (fundamentalParallelogram_nonempty L) hMfun_cont.continuousOn
  let M₀ : ℝ := max 1 (Mfun z_max)
  let B₀ : ℝ := (‖η₁‖ + ‖η₂‖) * (‖L.ω₁‖ + ‖L.ω₂‖) + ‖η₁ * L.ω₁‖ / 2 + ‖η₂ * L.ω₁‖ + ‖η₂ * L.ω₂‖ / 2 + 1
  let B : ℝ := 3 * B₀
  have hB : 0 < B := by positivity
  let c_Θ : ℝ := 2 * B * K_L ^ 2 + 1
  have hc_Θ : 0 < c_Θ := by positivity
  let C_Θ : ℝ := M₀ * Real.exp (2 * B)
  have hC_Θ : 1 ≤ C_Θ := by
    have hM1 : 1 ≤ M₀ := le_max_left _ _
    have he1 : 1 ≤ Real.exp (2 * B) := Real.one_le_exp (by positivity)
    nlinarith
  refine ⟨C_Θ, hC_Θ, c_Θ, hc_Θ, fun w => ?_⟩
  obtain ⟨z₀, m, n, hz₀_mem, hw_eq, hm_le, hn_le⟩ := hdecomp w
  have hz₀_norm := norm_le_of_mem_fundamentalParallelogram hz₀_mem
  let E : ℂ := ((m : ℂ) * η₁ + (n : ℂ) * η₂) * z₀ +
    (m : ℂ) ^ 2 / 2 * (η₁ * L.ω₁) +
    (m : ℂ) * (n : ℂ) * (η₂ * L.ω₁) +
    (n : ℂ) ^ 2 / 2 * (η₂ * L.ω₂)
  have hmult_norm : ‖mult m n z₀‖ = Real.exp (3 * E.re) := by
    dsimp only [mult, E]
    rw [norm_pow, norm_mul, norm_zpow, norm_neg, norm_one, one_zpow, one_mul, Complex.norm_exp,
      ← Real.exp_nat_mul]
    norm_num
  let U : ℝ := K_L * ‖w‖ + 1
  have hU_ge1 : 1 ≤ U := by linarith [mul_nonneg hKL.le (norm_nonneg w)]
  have hE_le : E.re ≤ B₀ * U ^ 2 :=
    (Complex.re_le_norm E).trans (norm_quasi_exp_le L η₁ η₂ z₀ m n U hU_ge1 hz₀_norm hm_le hn_le)
  have h3E_le : 3 * E.re ≤ B * U ^ 2 := by dsimp only [B]; linarith
  have hU2_le : U ^ 2 ≤ 2 * K_L ^ 2 * ‖w‖ ^ 2 + 2 := by
    have hsq : 0 ≤ (K_L * ‖w‖ - 1) ^ 2 := sq_nonneg _
    dsimp only [U]
    linarith
  have h3E_final : 3 * E.re ≤ 2 * B + c_Θ * ‖w‖ ^ 2 := by
    have h1 : B * U ^ 2 ≤ B * (2 * K_L ^ 2 * ‖w‖ ^ 2 + 2) :=
      mul_le_mul_of_nonneg_left hU2_le hB.le
    have h2 : 0 ≤ ‖w‖ ^ 2 := sq_nonneg _
    dsimp only [c_Θ]
    linarith
  have hMfun_z₀ : Mfun z₀ ≤ M₀ := (hz_max hz₀_mem).trans (le_max_right _ _)
  have hMfun_w : Mfun w = Real.exp (3 * E.re) * Mfun z₀ := by
    dsimp only [Mfun]
    rw [hw_eq, hT0_qp, hT1_qp, hT2_qp, norm_mul, norm_mul, norm_mul, hmult_norm]
    rw [mul_max_of_nonneg _ _ (Real.exp_nonneg _), mul_max_of_nonneg _ _ (Real.exp_nonneg _)]
  calc Mfun w
      = Real.exp (3 * E.re) * Mfun z₀ := hMfun_w
    _ ≤ Real.exp (2 * B + c_Θ * ‖w‖ ^ 2) * M₀ := by gcongr
    _ = C_Θ * Real.exp (c_Θ * ‖w‖ ^ 2) := by
        rw [Real.exp_add]
        dsimp only [C_Θ]
        ring

/-! ### Section 6: Lower Bound on `‖sigma L z‖` (Lemma 3.1(c)) -/

/-- The continuous extension of `σ(w)² ℘(w)` to all of `ℂ`, taking value `σ'(w)² ≠ 0` on `L.lattice`. -/
def sigmaSqP (L : PeriodPair) (w : ℂ) : ℂ :=
  if w ∈ L.lattice then (deriv (sigma L) w) ^ 2 else (sigma L w) ^ 2 * L.weierstrassP w

lemma sigmaSqP_eq_of_notMem (L : PeriodPair) {w : ℂ} (hw : w ∉ L.lattice) :
    sigmaSqP L w = (sigma L w) ^ 2 * L.weierstrassP w := by
  simp [sigmaSqP, hw]

lemma continuous_sigmaSqP (L : PeriodPair) : Continuous (sigmaSqP L) := by
  rw [continuous_iff_continuousAt]
  intro w₀
  by_cases hw₀ : w₀ ∈ L.lattice
  · have hsig0 : sigma L w₀ = 0 := (sigma_zero_iff L w₀).mpr hw₀
    have hval0 : sigmaSqP L w₀ = (deriv (sigma L) w₀) ^ 2 := by simp [sigmaSqP, hw₀]
    rw [ContinuousAt, hval0]
    have hslope : Tendsto (fun w => (sigma L w - sigma L w₀) / (w - w₀)) (𝓝[≠] w₀)
        (𝓝 (deriv (sigma L) w₀)) :=
      (hasDerivAt_iff_tendsto_slope.mp (differentiable_sigma L).differentiableAt.hasDerivAt).congr
        (fun w => by simp [slope_def_field])
    have hP_cont : Tendsto (L.weierstrassPExcept w₀) (𝓝[≠] w₀) (𝓝 (L.weierstrassPExcept w₀ w₀)) :=
      (L.analyticAt_weierstrassPExcept w₀).continuousAt.tendsto.mono_left nhdsWithin_le_nhds
    have hsig_cont : Tendsto (sigma L) (𝓝[≠] w₀) (𝓝 0) := by
      have hc : ContinuousAt (sigma L) w₀ := (differentiable_sigma L).continuous.continuousAt
      rw [ContinuousAt, hsig0] at hc
      exact hc.mono_left nhdsWithin_le_nhds
    have htend_ne : Tendsto (sigmaSqP L) (𝓝[≠] w₀) (𝓝 ((deriv (sigma L) w₀) ^ 2)) := by
      have hcomb : Tendsto (fun w =>
          (sigma L w) ^ 2 * (L.weierstrassPExcept w₀ w - 1 / w₀ ^ 2) +
          ((sigma L w - sigma L w₀) / (w - w₀)) ^ 2) (𝓝[≠] w₀)
          (𝓝 (0 ^ 2 * (L.weierstrassPExcept w₀ w₀ - 1 / w₀ ^ 2) + (deriv (sigma L) w₀) ^ 2)) :=
        ((hsig_cont.pow 2).mul (hP_cont.sub tendsto_const_nhds)).add (hslope.pow 2)
      simp only [zero_pow (by norm_num : 2 ≠ 0), zero_mul, zero_add] at hcomb
      refine hcomb.congr' ?_
      have hmem_punct : ((L.lattice : Set ℂ) \ {w₀})ᶜ ∈ 𝓝[≠] w₀ :=
        nhdsWithin_le_nhds (L.compl_lattice_sdiff_singleton_mem_nhds w₀)
      filter_upwards [self_mem_nhdsWithin, hmem_punct] with w hw hwnot
      have hwL : w ∉ L.lattice := fun hmem => hwnot ⟨hmem, hw⟩
      have hw_sub : w - w₀ ≠ 0 := sub_ne_zero.mpr hw
      rw [sigmaSqP_eq_of_notMem L hwL, hsig0, sub_zero, ← L.weierstrassPExcept_add ⟨w₀, hw₀⟩ w]
      field_simp [hw_sub]
      ring
    rw [← nhdsNE_sup_pure, tendsto_sup]
    exact ⟨htend_ne, by simpa [hval0] using tendsto_pure_nhds (sigmaSqP L) w₀⟩
  · have hcont : ContinuousAt (fun z => (sigma L z) ^ 2 * L.weierstrassP z) w₀ :=
      (((differentiable_sigma L).pow 2).continuous.continuousAt).mul
        (L.differentiableOn_weierstrassP.differentiableAt
          (L.isClosed_lattice.isOpen_compl.mem_nhds hw₀)).continuousAt
    have heq : sigmaSqP L =ᶠ[𝓝 w₀] (fun z => (sigma L z) ^ 2 * L.weierstrassP z) := by
      filter_upwards [L.isClosed_lattice.isOpen_compl.mem_nhds hw₀] with z hz
      exact sigmaSqP_eq_of_notMem L hz
    exact hcont.congr heq.symm

/-- Lemma 3.1(c) (real exponent version): if `‖L.weierstrassP z‖ ≤ C₁ * exp (C₂ * K ^ e)` and
`‖z‖ ≤ C₀ * K ^ (e / 2)` with `z ∉ L.lattice`, `K ≥ 1`, `e ≥ 0`, then
`c₃ * exp (-(C₄ * K ^ e)) ≤ ‖sigma L z‖` with `c₃ > 0, C₄ > 0` depending only on `L, C₀, C₁, C₂`. -/
theorem sigma_lower_bound_rpow (L : PeriodPair) (C₀ C₁ C₂ : ℝ) :
    ∃ c₃ : ℝ, 0 < c₃ ∧ ∃ C₄ : ℝ, 0 < C₄ ∧
      ∀ (z : ℂ) (K e : ℝ), 1 ≤ K → 0 ≤ e → z ∉ L.lattice →
        ‖L.weierstrassP z‖ ≤ C₁ * Real.exp (C₂ * K ^ e) →
        ‖z‖ ≤ C₀ * K ^ (e / 2) →
        c₃ * Real.exp (-(C₄ * K ^ e)) ≤ ‖sigma L z‖ := by
  obtain ⟨η₁, η₂, hqp⟩ := sigma_quasi_periodic L
  obtain ⟨K_L, hKL, hdecomp⟩ := exists_fundamental_decomp L
  let mfun : ℂ → ℝ := fun w => max (‖sigma L w‖ ^ 2) ‖sigmaSqP L w‖
  have hmfun_cont : Continuous mfun :=
    ((differentiable_sigma L).continuous.norm.pow 2).max (continuous_sigmaSqP L).norm
  obtain ⟨z_min, _, hz_min⟩ := (isCompact_fundamentalParallelogram L).exists_isMinOn
    (fundamentalParallelogram_nonempty L) hmfun_cont.continuousOn
  let μ : ℝ := mfun z_min
  have hμ_pos : 0 < μ := by
    dsimp only [μ, mfun]
    by_cases hzL : z_min ∈ L.lattice
    · refine lt_of_lt_of_le ?_ (le_max_right _ _)
      have hval : sigmaSqP L z_min = (deriv (sigma L) z_min) ^ 2 := by simp [sigmaSqP, hzL]
      rw [hval, norm_pow]
      exact pow_pos (norm_pos_iff.mpr (deriv_sigma_ne_zero_of_mem_lattice L hzL)) 2
    · refine lt_of_lt_of_le ?_ (le_max_left _ _)
      exact pow_pos (norm_pos_iff.mpr (by rwa [ne_eq, sigma_zero_iff])) 2
  let B : ℝ := (‖η₁‖ + ‖η₂‖) * (‖L.ω₁‖ + ‖L.ω₂‖) + ‖η₁ * L.ω₁‖ / 2 + ‖η₂ * L.ω₁‖ + ‖η₂ * L.ω₂‖ / 2 + 1
  have hB : 0 < B := by positivity
  let M₁ : ℝ := max 1 C₁
  have hM₁_pos : 0 < M₁ := by positivity
  let D₂ : ℝ := max 0 C₂
  have hD₂_nn : 0 ≤ D₂ := le_max_left _ _
  let c₃ : ℝ := Real.sqrt (μ / M₁) * Real.exp (-(2 * B))
  have hc₃ : 0 < c₃ := mul_pos (Real.sqrt_pos.mpr (div_pos hμ_pos hM₁_pos)) (Real.exp_pos _)
  let C₄ : ℝ := 2 * B * K_L ^ 2 * (max 0 C₀) ^ 2 + D₂ / 2 + 1
  have hC₄ : 0 < C₄ := by positivity
  refine ⟨c₃, hc₃, C₄, hC₄, fun z K e hK _he hzL hPz hz_le => ?_⟩
  obtain ⟨z₀, m, n, hz₀_mem, hz_eq, hm_le, hn_le⟩ := hdecomp z
  have hlat : (m : ℂ) * L.ω₁ + (n : ℂ) * L.ω₂ ∈ L.lattice :=
    PeriodPair.mem_lattice.mpr ⟨m, n, rfl⟩
  have hz₀L : z₀ ∉ L.lattice := by
    intro hmem
    rw [hz_eq, add_assoc] at hzL
    exact hzL (add_mem hmem hlat)
  have hPz₀ : L.weierstrassP z₀ = L.weierstrassP z := by
    rw [hz_eq, add_assoc, L.weierstrassP_add_coe z₀ ⟨_, hlat⟩]
  have hμ_le : μ ≤ ‖sigma L z₀‖ ^ 2 * max 1 ‖L.weierstrassP z‖ := by
    have hmin : μ ≤ mfun z₀ := hz_min hz₀_mem
    dsimp only [mfun] at hmin
    rw [sigmaSqP_eq_of_notMem L hz₀L, norm_mul, norm_pow, hPz₀] at hmin
    have hfact : max (‖sigma L z₀‖ ^ 2) (‖sigma L z₀‖ ^ 2 * ‖L.weierstrassP z‖) =
        ‖sigma L z₀‖ ^ 2 * max 1 ‖L.weierstrassP z‖ := by
      rw [mul_max_of_nonneg _ _ (sq_nonneg _), mul_one]
    exact hmin.trans_eq hfact
  have hKe_nn : 0 ≤ K ^ e := Real.rpow_nonneg (by linarith) e
  have hmaxP_le : max 1 ‖L.weierstrassP z‖ ≤ M₁ * Real.exp (D₂ * K ^ e) := by
    refine max_le ?_ ?_
    · have h1 : 1 ≤ M₁ := le_max_left _ _
      have h2 : 1 ≤ Real.exp (D₂ * K ^ e) := Real.one_le_exp (mul_nonneg hD₂_nn hKe_nn)
      nlinarith
    · calc ‖L.weierstrassP z‖
          ≤ C₁ * Real.exp (C₂ * K ^ e) := hPz
        _ ≤ M₁ * Real.exp (D₂ * K ^ e) := by
            have hC1 : C₁ ≤ M₁ := le_max_right _ _
            have hC2 : C₂ * K ^ e ≤ D₂ * K ^ e :=
              mul_le_mul_of_nonneg_right (le_max_right _ _) hKe_nn
            have hexp : Real.exp (C₂ * K ^ e) ≤ Real.exp (D₂ * K ^ e) := Real.exp_le_exp.mpr hC2
            calc C₁ * Real.exp (C₂ * K ^ e)
                ≤ M₁ * Real.exp (C₂ * K ^ e) :=
                  mul_le_mul_of_nonneg_right hC1 (Real.exp_nonneg _)
              _ ≤ M₁ * Real.exp (D₂ * K ^ e) :=
                  mul_le_mul_of_nonneg_left hexp hM₁_pos.le
  have hsig_z₀_sq : μ / (M₁ * Real.exp (D₂ * K ^ e)) ≤ ‖sigma L z₀‖ ^ 2 := by
    have hpos : 0 < max 1 ‖L.weierstrassP z‖ := lt_of_lt_of_le zero_lt_one (le_max_left _ _)
    calc μ / (M₁ * Real.exp (D₂ * K ^ e))
        ≤ μ / max 1 ‖L.weierstrassP z‖ := div_le_div_of_nonneg_left hμ_pos.le hpos hmaxP_le
      _ ≤ ‖sigma L z₀‖ ^ 2 := (div_le_iff₀ hpos).mpr hμ_le
  have hsig_z₀_ge : Real.sqrt (μ / M₁) * Real.exp (-(D₂ / 2 * K ^ e)) ≤ ‖sigma L z₀‖ := by
    have h1 := Real.sqrt_le_sqrt hsig_z₀_sq
    rw [Real.sqrt_sq (norm_nonneg _)] at h1
    have hsqrt_eq : Real.sqrt (μ / (M₁ * Real.exp (D₂ * K ^ e))) =
        Real.sqrt (μ / M₁) * Real.exp (-(D₂ / 2 * K ^ e)) := by
      rw [← div_div, div_eq_mul_inv, ← Real.exp_neg, Real.sqrt_mul (div_nonneg hμ_pos.le hM₁_pos.le)]
      congr 1
      rw [← Real.exp_half]
      congr 1
      ring
    rwa [hsqrt_eq] at h1
  have hz₀_norm := norm_le_of_mem_fundamentalParallelogram hz₀_mem
  let E : ℂ := ((m : ℂ) * η₁ + (n : ℂ) * η₂) * z₀ +
    (m : ℂ) ^ 2 / 2 * (η₁ * L.ω₁) +
    (m : ℂ) * (n : ℂ) * (η₂ * L.ω₁) +
    (n : ℂ) ^ 2 / 2 * (η₂ * L.ω₂)
  have hσ_norm : ‖sigma L z‖ = Real.exp E.re * ‖sigma L z₀‖ := by
    rw [hz_eq, hqp z₀ m n, norm_mul, norm_mul, norm_zpow, norm_neg, norm_one, one_zpow, one_mul,
      Complex.norm_exp]
  let U : ℝ := K_L * ‖z‖ + 1
  have hU_ge1 : 1 ≤ U := by linarith [mul_nonneg hKL.le (norm_nonneg z)]
  have hnormE : ‖E‖ ≤ B * U ^ 2 :=
    norm_quasi_exp_le L η₁ η₂ z₀ m n U hU_ge1 hz₀_norm hm_le hn_le
  have hz_sq_le : ‖z‖ ^ 2 ≤ (max 0 C₀) ^ 2 * K ^ e := by
    have h0 : 0 ≤ K ^ (e / 2) := Real.rpow_nonneg (by linarith) (e / 2)
    have h1 : ‖z‖ ≤ max 0 C₀ * K ^ (e / 2) :=
      hz_le.trans (mul_le_mul_of_nonneg_right (le_max_right _ _) h0)
    have h2 : ‖z‖ ^ 2 ≤ (max 0 C₀ * K ^ (e / 2)) ^ 2 :=
      pow_le_pow_left₀ (norm_nonneg z) h1 2
    rw [mul_pow, ← Real.rpow_natCast (K ^ (e / 2)) 2, ← Real.rpow_mul (by linarith)] at h2
    simpa [div_mul_cancel₀ _ (by norm_num : (2 : ℝ) ≠ 0)] using h2
  have hU2_le : U ^ 2 ≤ 2 * K_L ^ 2 * (max 0 C₀) ^ 2 * K ^ e + 2 := by
    have hsq : 0 ≤ (K_L * ‖z‖ - 1) ^ 2 := sq_nonneg _
    have h1 : U ^ 2 ≤ 2 * K_L ^ 2 * ‖z‖ ^ 2 + 2 := by
      dsimp only [U]
      linarith
    have h2 : 2 * K_L ^ 2 * ‖z‖ ^ 2 ≤ 2 * K_L ^ 2 * ((max 0 C₀) ^ 2 * K ^ e) :=
      mul_le_mul_of_nonneg_left hz_sq_le (by positivity)
    linarith
  have hE_ge : -(2 * B + 2 * B * K_L ^ 2 * (max 0 C₀) ^ 2 * K ^ e) ≤ E.re := by
    have hneg : -‖E‖ ≤ E.re := neg_le.mp ((neg_re E) ▸ (Complex.re_le_norm (-E)).trans (by simp))
    have hBU : B * U ^ 2 ≤ 2 * B + 2 * B * K_L ^ 2 * (max 0 C₀) ^ 2 * K ^ e := by
      have h := mul_le_mul_of_nonneg_left hU2_le hB.le
      linarith
    linarith
  have hcomb : -(2 * B) - C₄ * K ^ e ≤ E.re - D₂ / 2 * K ^ e := by
    dsimp only [C₄]
    linarith
  calc c₃ * Real.exp (-(C₄ * K ^ e))
      = Real.sqrt (μ / M₁) * Real.exp (-(2 * B) - C₄ * K ^ e) := by
          dsimp only [c₃]
          rw [mul_assoc, ← Real.exp_add]
          congr 2
    _ ≤ Real.sqrt (μ / M₁) * Real.exp (E.re - D₂ / 2 * K ^ e) := by gcongr
    _ = Real.exp E.re * (Real.sqrt (μ / M₁) * Real.exp (-(D₂ / 2 * K ^ e))) := by
          rw [sub_eq_add_neg, Real.exp_add]
          ring
    _ ≤ Real.exp E.re * ‖sigma L z₀‖ := by gcongr
    _ = ‖sigma L z‖ := hσ_norm.symm

/-- Lemma 3.1(c) (natural-number exponent version): if `‖L.weierstrassP z‖ ≤ C₁ * exp (C₂ * K ^ e)`
and `‖z‖ ≤ C₀ * K ^ ((e : ℝ) / 2)` with `z ∉ L.lattice` and `K ≥ 1`, then
`c₃ * exp (-(C₄ * K ^ e)) ≤ ‖sigma L z‖`. -/
theorem sigma_lower_bound (L : PeriodPair) (C₀ C₁ C₂ : ℝ) :
    ∃ c₃ : ℝ, 0 < c₃ ∧ ∃ C₄ : ℝ, 0 < C₄ ∧
      ∀ (z : ℂ) (K : ℝ) (e : ℕ), 1 ≤ K → z ∉ L.lattice →
        ‖L.weierstrassP z‖ ≤ C₁ * Real.exp (C₂ * K ^ e) →
        ‖z‖ ≤ C₀ * K ^ ((e : ℝ) / 2) →
        c₃ * Real.exp (-(C₄ * K ^ e)) ≤ ‖sigma L z‖ := by
  obtain ⟨c₃, hc₃, C₄, hC₄, h⟩ := sigma_lower_bound_rpow L C₀ C₁ C₂
  refine ⟨c₃, hc₃, C₄, hC₄, fun z K e hK hzL hPz hz_le => ?_⟩
  have hpow : K ^ (e : ℝ) = K ^ e := Real.rpow_natCast K e
  rw [← hpow] at hPz ⊢
  exact h z K (e : ℝ) hK (Nat.cast_nonneg e) hzL hPz hz_le

end

end EllipticLog.WeierstrassSigma
