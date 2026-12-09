import EllipticLog.SimplexAsymptotics
import EllipticLog.SimplexMomentAsymptotics
import Mathlib.Topology.Algebra.Order.LiminfLimsup
import Mathlib.Topology.Instances.Real.Lemmas
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Tactic

/-!
# Weighted Simplex Linear Moment & Lemma 5.2 Asymptotics

Proves the remaining asymptotics of Lemma 5.2 strictly on top of Mathlib,
`EllipticLog.SimplexAsymptotics`, and `EllipticLog.SimplexMomentAsymptotics`:

1. `weightedSimplex_moment_bounds`: two-sided `O((H + 1)^m)` error bound for the
   weighted linear moment `∑ a ∈ Δ_m(H), ∑ i, w_i a_i` around
   `(m / (m + 1)) * H^(m + 1) / (m! * ∏ w_i)`.
2. `weightedSimplex_moment_asymp`:
   `(∑ a ∈ Δ_m(H), ∑ i, w_i a_i) / (|Δ_m(H)| * H) → m / (m + 1)` as `H → ∞`.
3. `WH_tendsto` (Lemma 5.2, eq. (5.5)):
   for `I_V(H) = weightedSimplex (Fin.cons v₀ (fun i => w i / θ)) _ H`,
   `W_H = (∑ p ∈ I_V(H), ∑ i, w_i * p(i.succ)) / (|I_V(H)| * H) → (m / (m + 2)) * θ`.
4. `MH_div_BA_tendsto` (Lemma 5.2 ratio):
   `(K * |I_V(H)|) / (|B_A(H)| * H) → (K / ((m + 1) * v₀)) * (θ / A)^m`.
-/

namespace EllipticLog.MomentAsymptotic

open EllipticLog.SimplexAsymptotics EllipticLog.SimplexMomentAsymptotics Finset Filter Topology

/-- Auxiliary limit: `(H + 1)^d / H^(d + 1) → 0` as `H → ∞`. -/
lemma tendsto_add_one_pow_div_pow_succ (d : ℕ) :
    Tendsto (fun H : ℝ => (H + 1) ^ d / H ^ (d + 1)) atTop (nhds 0) := by
  have h1 : Tendsto (fun H : ℝ => (1 + H⁻¹) ^ d * H⁻¹) atTop (nhds ((1 + 0) ^ d * 0)) := by
    have hinv : Tendsto (fun H : ℝ => H⁻¹) atTop (nhds 0) := tendsto_inv_atTop_zero
    exact ((tendsto_const_nhds.add hinv).pow d).mul hinv
  rw [add_zero, one_pow, mul_zero] at h1
  refine h1.congr' ?_
  filter_upwards [eventually_gt_atTop (0 : ℝ)] with H hH
  have hHne : H ≠ 0 := hH.ne'
  have hpow : H ^ d ≠ 0 := pow_ne_zero d hHne
  calc (1 + H⁻¹) ^ d * H⁻¹
      = ((H + 1) / H) ^ d * H⁻¹ := by
          congr 2
          field_simp [hHne]
    _ = (H + 1) ^ d / H ^ d * H⁻¹ := by rw [div_pow]
    _ = (H + 1) ^ d / H ^ (d + 1) := by
          rw [pow_succ]
          field_simp [hHne, hpow]

/-- Exact cardinality asymptotic: `|weightedSimplex w hw H| / H^m → 1 / (m! * ∏ w_i)` as `H → ∞`. -/
theorem weightedSimplex_card_div_pow_tendsto (m : ℕ) (w : Fin m → ℝ) (hw : ∀ i, 0 < w i) :
    Tendsto (fun H : ℝ => ((weightedSimplex w hw H).card : ℝ) / H ^ m)
      atTop (nhds (1 / (((Nat.factorial m : ℕ) : ℝ) * ∏ i : Fin m, w i))) := by
  set D : ℝ := ((Nat.factorial m : ℕ) : ℝ) * ∏ i : Fin m, w i
  have hD : 0 < D := by
    apply mul_pos
    · exact_mod_cast Nat.factorial_pos m
    · exact Finset.prod_pos (fun i _ => hw i)
  obtain ⟨C, hC_nn, hC⟩ := weightedSimplex_card_le_add m w hw
  have hupper : Tendsto
      (fun H : ℝ => 1 / D + (if m = 0 then 0 else C * ((H + 1) ^ (m - 1) / H ^ m)))
      atTop (nhds (1 / D)) := by
    cases m with
    | zero =>
      simp only [↓reduceIte, add_zero]
      exact tendsto_const_nhds
    | succ k =>
      simp only [Nat.succ_ne_zero, ↓reduceIte, Nat.add_sub_cancel]
      have h0 : Tendsto (fun H : ℝ => C * ((H + 1) ^ k / H ^ (k + 1))) atTop (nhds (C * 0)) :=
        tendsto_const_nhds.mul (tendsto_add_one_pow_div_pow_succ k)
      rw [mul_zero] at h0
      simpa [add_zero] using tendsto_const_nhds.add h0
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hupper ?_ ?_
  · filter_upwards [eventually_gt_atTop (0 : ℝ)] with H hH
    have hHm : 0 < H ^ m := pow_pos hH m
    have hge := weightedSimplex_card_ge m w hw hH.le
    have hdiv := div_le_div_of_nonneg_right hge hHm.le
    have hsimp : H ^ m / D / H ^ m = 1 / D := by
      field_simp [hD.ne', hHm.ne']
    rwa [hsimp] at hdiv
  · filter_upwards [eventually_gt_atTop (0 : ℝ)] with H hH
    have hHm : 0 < H ^ m := pow_pos hH m
    have hle := hC H hH.le
    have hdiv := div_le_div_of_nonneg_right hle hHm.le
    rw [add_div] at hdiv
    have hsimp : H ^ m / D / H ^ m = 1 / D := by
      field_simp [hD.ne', hHm.ne']
    rw [hsimp] at hdiv
    have hite : (if m = 0 then (0 : ℝ) else C * (H + 1) ^ (m - 1)) / H ^ m =
        (if m = 0 then 0 else C * ((H + 1) ^ (m - 1) / H ^ m)) := by
      split_ifs
      · simp
      · ring
    rwa [hite] at hdiv

/-- Partition sum identity for `weightedSimplex` by its last coordinate `a (Fin.last m)`. -/
lemma weightedSimplex_sum_succ {m : ℕ} (w : Fin (m + 1) → ℝ) (hw : ∀ i, 0 < w i)
    {H : ℝ} (hH : 0 ≤ H) (f : (Fin (m + 1) → ℕ) → ℝ) :
    let w' : Fin m → ℝ := fun i => w i.castSucc
    let hw' : ∀ i, 0 < w' i := fun i => hw i.castSucc
    let wm := w (Fin.last m)
    let N := Nat.floor (H / wm)
    ∑ a ∈ weightedSimplex w hw H, f a =
      ∑ k ∈ Finset.range (N + 1),
        ∑ a' ∈ weightedSimplex w' hw' (H - wm * (k : ℝ)), f (Fin.snoc a' k) := by
  intro w' hw' wm N
  have hwm : 0 < wm := hw (Fin.last m)
  have hsig :
      ∑ k ∈ Finset.range (N + 1),
        ∑ a' ∈ weightedSimplex w' hw' (H - wm * (k : ℝ)), f (Fin.snoc a' k) =
      ∑ p ∈ (Finset.range (N + 1)).sigma (fun k => weightedSimplex w' hw' (H - wm * (k : ℝ))),
        f (Fin.snoc p.2 p.1) :=
    (Finset.sum_sigma (Finset.range (N + 1)) (fun k => weightedSimplex w' hw' (H - wm * (k : ℝ))) (fun (p : Σ _ : ℕ, Fin m → ℕ) => f (Fin.snoc p.2 p.1))).symm
  rw [hsig]
  symm
  refine Finset.sum_bij (fun p _ => Fin.snoc p.2 p.1) ?_ ?_ ?_ ?_
  · intro ⟨k, a'⟩ hp
    rw [Finset.mem_sigma] at hp
    have hk : k ≤ N := Nat.lt_succ_iff.mp (Finset.mem_range.mp hp.1)
    have hrem : 0 ≤ H - wm * (k : ℝ) := by
      have hNw : wm * (N : ℝ) ≤ H := by
        have := Nat.floor_le (div_nonneg hH hwm.le)
        rwa [le_div_iff₀ hwm, mul_comm] at this
      have hk' : (k : ℝ) ≤ (N : ℝ) := by exact_mod_cast hk
      nlinarith
    have ha' := (mem_weightedSimplex hrem a').mp hp.2
    rw [mem_weightedSimplex hH, Fin.sum_univ_castSucc]
    simp only [Fin.snoc_castSucc, Fin.snoc_last]
    change (∑ i : Fin m, w' i * (a' i : ℝ)) + wm * (k : ℝ) ≤ H
    linarith
  · intro ⟨k₁, a₁⟩ _ ⟨k₂, a₂⟩ _ heq
    have hk : k₁ = k₂ := by
      have := congrFun heq (Fin.last m)
      simpa using this
    subst hk
    have ha : a₁ = a₂ := by
      ext i
      have := congrFun heq i.castSucc
      simpa using this
    subst ha
    rfl
  · intro a ha
    have hsum := (mem_weightedSimplex hH a).mp ha
    rw [Fin.sum_univ_castSucc] at hsum
    let k := a (Fin.last m)
    let a' : Fin m → ℕ := fun i => a i.castSucc
    have hwm_k : wm * (k : ℝ) ≤ H := by
      have hnn : 0 ≤ ∑ i : Fin m, w i.castSucc * (a i.castSucc : ℝ) :=
        Finset.sum_nonneg (fun i _ => mul_nonneg (hw i.castSucc).le (Nat.cast_nonneg _))
      linarith
    have hk_range : k ∈ Finset.range (N + 1) := by
      rw [Finset.mem_range]
      have hfl : k ≤ N := Nat.le_floor ((le_div_iff₀ hwm).mpr (by linarith))
      omega
    have hrem : 0 ≤ H - wm * (k : ℝ) := sub_nonneg.mpr hwm_k
    have ha' : a' ∈ weightedSimplex w' hw' (H - wm * (k : ℝ)) := by
      rw [mem_weightedSimplex hrem]
      change ∑ i : Fin m, w i.castSucc * (a i.castSucc : ℝ) ≤ H - wm * (k : ℝ)
      linarith
    refine ⟨⟨k, a'⟩, Finset.mem_sigma.mpr ⟨hk_range, ha'⟩, ?_⟩
    ext i
    refine Fin.lastCases ?_ ?_ i
    · simp [k]
    · intro j; simp [a']
  · intro ⟨k, a'⟩ _
    rfl

/-- Partition sum identity for `weightedSimplex` by its first coordinate `p 0`. -/
lemma weightedSimplex_sum_cons {m : ℕ} (v : Fin (m + 1) → ℝ) (hv : ∀ i, 0 < v i)
    {H : ℝ} (hH : 0 ≤ H) (f : (Fin (m + 1) → ℕ) → ℝ) :
    let v' : Fin m → ℝ := fun i => v i.succ
    let hv' : ∀ i, 0 < v' i := fun i => hv i.succ
    let v₀ := v 0
    let N := Nat.floor (H / v₀)
    ∑ p ∈ weightedSimplex v hv H, f p =
      ∑ k ∈ Finset.range (N + 1),
        ∑ a' ∈ weightedSimplex v' hv' (H - v₀ * (k : ℝ)), f (Fin.cons k a') := by
  intro v' hv' v₀ N
  have hv₀ : 0 < v₀ := hv 0
  have hsig :
      ∑ k ∈ Finset.range (N + 1),
        ∑ a' ∈ weightedSimplex v' hv' (H - v₀ * (k : ℝ)), f (Fin.cons k a') =
      ∑ p ∈ (Finset.range (N + 1)).sigma (fun k => weightedSimplex v' hv' (H - v₀ * (k : ℝ))),
        f (Fin.cons p.1 p.2) :=
    (Finset.sum_sigma (Finset.range (N + 1)) (fun k => weightedSimplex v' hv' (H - v₀ * (k : ℝ))) (fun (p : Σ _ : ℕ, Fin m → ℕ) => f (Fin.cons p.1 p.2))).symm
  rw [hsig]
  symm
  refine Finset.sum_bij (fun p _ => Fin.cons p.1 p.2) ?_ ?_ ?_ ?_
  · intro ⟨k, a'⟩ hp
    rw [Finset.mem_sigma] at hp
    have hk : k ≤ N := Nat.lt_succ_iff.mp (Finset.mem_range.mp hp.1)
    have hrem : 0 ≤ H - v₀ * (k : ℝ) := by
      have hNw : v₀ * (N : ℝ) ≤ H := by
        have := Nat.floor_le (div_nonneg hH hv₀.le)
        rwa [le_div_iff₀ hv₀, mul_comm] at this
      have hk' : (k : ℝ) ≤ (N : ℝ) := by exact_mod_cast hk
      nlinarith
    have ha' := (mem_weightedSimplex hrem a').mp hp.2
    rw [mem_weightedSimplex hH, Fin.sum_univ_succ]
    simp only [Fin.cons_zero, Fin.cons_succ]
    change v₀ * (k : ℝ) + (∑ i : Fin m, v' i * (a' i : ℝ)) ≤ H
    linarith
  · intro ⟨k₁, a₁⟩ _ ⟨k₂, a₂⟩ _ heq
    have hk : k₁ = k₂ := by
      have := congrFun heq 0
      simpa using this
    subst hk
    have ha : a₁ = a₂ := by
      ext i
      have := congrFun heq i.succ
      simpa using this
    subst ha
    rfl
  · intro p hp
    have hsum := (mem_weightedSimplex hH p).mp hp
    rw [Fin.sum_univ_succ] at hsum
    let k := p 0
    let a' : Fin m → ℕ := fun i => p i.succ
    have hv₀_k : v₀ * (k : ℝ) ≤ H := by
      have hnn : 0 ≤ ∑ i : Fin m, v i.succ * (p i.succ : ℝ) :=
        Finset.sum_nonneg (fun i _ => mul_nonneg (hv i.succ).le (Nat.cast_nonneg _))
      linarith
    have hk_range : k ∈ Finset.range (N + 1) := by
      rw [Finset.mem_range]
      have hfl : k ≤ N := Nat.le_floor ((le_div_iff₀ hv₀).mpr (by linarith))
      omega
    have hrem : 0 ≤ H - v₀ * (k : ℝ) := sub_nonneg.mpr hv₀_k
    have ha' : a' ∈ weightedSimplex v' hv' (H - v₀ * (k : ℝ)) := by
      rw [mem_weightedSimplex hrem]
      change ∑ i : Fin m, v i.succ * (p i.succ : ℝ) ≤ H - v₀ * (k : ℝ)
      linarith
    refine ⟨⟨k, a'⟩, Finset.mem_sigma.mpr ⟨hk_range, ha'⟩, ?_⟩
    ext i
    refine Fin.cases ?_ ?_ i
    · simp [k]
    · intro j; simp [a']
  · intro ⟨k, a'⟩ _
    rfl

/-- Helper bound for the number of slices: `(⌊H / w⌋ + 1 : ℝ) ≤ (1 / w + 1) * (H + 1)`. -/
private lemma floor_add_one_le_mul {w H : ℝ} (hw : 0 < w) (hH : 0 ≤ H) :
    ((Nat.floor (H / w) + 1 : ℕ) : ℝ) ≤ (1 / w + 1) * (H + 1) := by
  have hNle : (Nat.floor (H / w) : ℝ) ≤ H / w := Nat.floor_le (div_nonneg hH hw.le)
  push_cast
  have hdiff : (1 / w + 1) * (H + 1) - (H / w + 1) = 1 / w + H := by ring
  have hpos : 0 ≤ 1 / w + H := by positivity
  linarith

/-- Two-sided `O((H + 1)^m)` error bound for the weighted linear moment on `weightedSimplex w hw H`:
    `∑ a ∈ Δ_m(H), ∑ i, w_i a_i = (m / (m + 1)) * H^(m + 1) / (m! * ∏ w_i) ± C * (H + 1)^m`. -/
theorem weightedSimplex_moment_bounds (m : ℕ) (w : Fin m → ℝ) (hw : ∀ i, 0 < w i) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ H : ℝ, 0 ≤ H →
      let L := ((m : ℝ) / ((m + 1 : ℕ) : ℝ)) * H ^ (m + 1) /
        (((Nat.factorial m : ℕ) : ℝ) * ∏ i : Fin m, w i)
      L - C * (H + 1) ^ m ≤ (∑ a ∈ weightedSimplex w hw H, ∑ i : Fin m, w i * (a i : ℝ)) ∧
      (∑ a ∈ weightedSimplex w hw H, ∑ i : Fin m, w i * (a i : ℝ)) ≤ L + C * (H + 1) ^ m := by
  induction m with
  | zero =>
    refine ⟨0, le_rfl, fun H _ => ?_⟩
    simp
  | succ m ih =>
    let w' : Fin m → ℝ := fun i => w i.castSucc
    have hw' : ∀ i : Fin m, 0 < w' i := fun i => hw i.castSucc
    let wm : ℝ := w (Fin.last m)
    have hwm : 0 < wm := hw (Fin.last m)
    obtain ⟨C', hC'_nn, hC'⟩ := ih w' hw'
    obtain ⟨Ccard, hCcard_nn, hCcard⟩ := weightedSimplex_card_le_add m w' hw'
    let D' : ℝ := ((Nat.factorial m : ℕ) : ℝ) * ∏ i : Fin m, w' i
    have hD'_pos : 0 < D' := by
      apply mul_pos
      · exact_mod_cast Nat.factorial_pos m
      · exact Finset.prod_pos (fun i _ => hw' i)
    let D : ℝ := ((Nat.factorial (m + 1) : ℕ) : ℝ) * ∏ i : Fin (m + 1), w i
    have hD_eq : D = ((m + 1 : ℕ) : ℝ) * D' * wm := by
      dsimp [D, D']
      rw [Nat.factorial_succ, Fin.prod_univ_castSucc]
      push_cast
      ring
    have hD_pos : 0 < D := by
      rw [hD_eq]
      positivity
    let C : ℝ := 2 / D' + (C' + Ccard) * (1 / wm + 1)
    have hC_nn : 0 ≤ C := by positivity
    refine ⟨C, hC_nn, fun H hH => ?_⟩
    dsimp only
    let N := Nat.floor (H / wm)
    have hNw : wm * (N : ℝ) ≤ H := by
      have := Nat.floor_le (div_nonneg hH hwm.le)
      rwa [le_div_iff₀ hwm, mul_comm] at this
    -- Decompose the moment sum by the last coordinate `k = a (Fin.last m)`.
    have hdecomp :
        (∑ a ∈ weightedSimplex w hw H, ∑ i : Fin (m + 1), w i * (a i : ℝ)) =
          (∑ k ∈ Finset.range (N + 1),
            ∑ a' ∈ weightedSimplex w' hw' (H - wm * (k : ℝ)), ∑ i : Fin m, w' i * (a' i : ℝ)) +
          (∑ k ∈ Finset.range (N + 1),
            wm * (k : ℝ) * ((weightedSimplex w' hw' (H - wm * (k : ℝ))).card : ℝ)) := by
      rw [weightedSimplex_sum_succ w hw hH]
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun k _ => ?_
      have hinner :
          ∑ a' ∈ weightedSimplex w' hw' (H - wm * (k : ℝ)),
            ∑ i : Fin (m + 1), w i * ((Fin.snoc (α := fun _ => ℕ) a' k i : ℕ) : ℝ) =
          ∑ a' ∈ weightedSimplex w' hw' (H - wm * (k : ℝ)),
            ((∑ i : Fin m, w' i * (a' i : ℝ)) + wm * (k : ℝ)) := by
        refine Finset.sum_congr rfl fun a' _ => ?_
        rw [Fin.sum_univ_castSucc]
        simp only [Fin.snoc_castSucc, Fin.snoc_last]
        rfl
      rw [hinner, Finset.sum_add_distrib, Finset.sum_const, nsmul_eq_mul]
      ring
    rw [hdecomp]
    -- Helper: for every `k ∈ range (N + 1)`, `0 ≤ H - wm * k ≤ H`.
    have hrem_of : ∀ k ∈ Finset.range (N + 1), 0 ≤ H - wm * (k : ℝ) := by
      intro k hk
      have hkN : k ≤ N := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
      have hk' : (k : ℝ) ≤ (N : ℝ) := by exact_mod_cast hkN
      nlinarith
    have hN1 : ((N + 1 : ℕ) : ℝ) ≤ (1 / wm + 1) * (H + 1) := floor_add_one_le_mul hwm hH
    have hH_le_H1 : H ^ (m + 1) ≤ (H + 1) ^ (m + 1) := pow_le_pow_left₀ hH (by linarith) (m + 1)
    -- Riemann-sum bounds for `∑ (H - wm * k)^m` and `∑ (H - wm * k)^(m + 1)`.
    have hriem_m := sum_sub_mul_pow_bounds m hwm hH
    have hriem_m1 := sum_sub_mul_pow_bounds (m + 1) hwm hH
    -- Part A: bounds on the first sum `∑_k M(m, w', H - wm * k)`.
    let S1 := ∑ k ∈ Finset.range (N + 1),
      ∑ a' ∈ weightedSimplex w' hw' (H - wm * (k : ℝ)), ∑ i : Fin m, w' i * (a' i : ℝ)
    have hS1_low :
        (m : ℝ) / ((m + 2 : ℕ) : ℝ) * H ^ (m + 2) / D -
          C' * (1 / wm + 1) * (H + 1) ^ (m + 1) ≤ S1 := by
      have h1 : ∑ k ∈ Finset.range (N + 1),
          (((m : ℝ) / ((m + 1 : ℕ) : ℝ)) * (H - wm * (k : ℝ)) ^ (m + 1) / D' -
            C' * (H + 1) ^ m) ≤ S1 := by
        refine Finset.sum_le_sum fun k hk => ?_
        have hrem := hrem_of k hk
        have hih := (hC' (H - wm * (k : ℝ)) hrem).1
        have hpow : (H - wm * (k : ℝ) + 1) ^ m ≤ (H + 1) ^ m := by
          apply pow_le_pow_left₀ (by linarith)
          have hnn : 0 ≤ wm * (k : ℝ) := mul_nonneg hwm.le (Nat.cast_nonneg k)
          linarith
        have hmul : C' * (H - wm * (k : ℝ) + 1) ^ m ≤ C' * (H + 1) ^ m :=
          mul_le_mul_of_nonneg_left hpow hC'_nn
        change ((m : ℝ) / ((m + 1 : ℕ) : ℝ)) * (H - wm * (k : ℝ)) ^ (m + 1) / D' -
            C' * (H - wm * (k : ℝ) + 1) ^ m ≤ _ at hih
        linarith
      rw [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_range, nsmul_eq_mul] at h1
      have hfac : ∑ k ∈ Finset.range (N + 1),
          ((m : ℝ) / ((m + 1 : ℕ) : ℝ)) * (H - wm * (k : ℝ)) ^ (m + 1) / D' =
          (((m : ℝ) / ((m + 1 : ℕ) : ℝ)) / D') *
            ∑ k ∈ Finset.range (N + 1), (H - wm * (k : ℝ)) ^ (m + 1) := by
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun k _ => by ring
      have hcoeff_nn : 0 ≤ ((m : ℝ) / ((m + 1 : ℕ) : ℝ)) / D' := by positivity
      have hlead : (m : ℝ) / ((m + 2 : ℕ) : ℝ) * H ^ (m + 2) / D ≤
          (((m : ℝ) / ((m + 1 : ℕ) : ℝ)) / D') *
            ∑ k ∈ Finset.range (N + 1), (H - wm * (k : ℝ)) ^ (m + 1) := by
        have hmul := mul_le_mul_of_nonneg_left hriem_m1.1 hcoeff_nn
        have heq : (((m : ℝ) / ((m + 1 : ℕ) : ℝ)) / D') *
            (H ^ (m + 2) / (((m + 2 : ℕ) : ℝ) * wm)) =
            (m : ℝ) / ((m + 2 : ℕ) : ℝ) * H ^ (m + 2) / D := by
          rw [hD_eq]
          have hm1 : ((m + 1 : ℕ) : ℝ) ≠ 0 := by positivity
          have hm2 : ((m + 2 : ℕ) : ℝ) ≠ 0 := by positivity
          field_simp [hm1, hm2, hD'_pos.ne', hwm.ne']
        linarith
      have herr : ((N + 1 : ℕ) : ℝ) * (C' * (H + 1) ^ m) ≤
          C' * (1 / wm + 1) * (H + 1) ^ (m + 1) := by
        calc ((N + 1 : ℕ) : ℝ) * (C' * (H + 1) ^ m)
            ≤ ((1 / wm + 1) * (H + 1)) * (C' * (H + 1) ^ m) :=
              mul_le_mul_of_nonneg_right hN1 (by positivity)
          _ = C' * (1 / wm + 1) * ((H + 1) ^ m * (H + 1)) := by ring
          _ = C' * (1 / wm + 1) * (H + 1) ^ (m + 1) := by rw [← pow_succ]
      rw [hfac] at h1
      linarith
    have hS1_high :
        S1 ≤ (m : ℝ) / ((m + 2 : ℕ) : ℝ) * H ^ (m + 2) / D +
          (1 / D') * (H + 1) ^ (m + 1) + C' * (1 / wm + 1) * (H + 1) ^ (m + 1) := by
      have h1 : S1 ≤ ∑ k ∈ Finset.range (N + 1),
          (((m : ℝ) / ((m + 1 : ℕ) : ℝ)) * (H - wm * (k : ℝ)) ^ (m + 1) / D' +
            C' * (H + 1) ^ m) := by
        refine Finset.sum_le_sum fun k hk => ?_
        have hrem := hrem_of k hk
        have hih := (hC' (H - wm * (k : ℝ)) hrem).2
        have hpow : (H - wm * (k : ℝ) + 1) ^ m ≤ (H + 1) ^ m := by
          apply pow_le_pow_left₀ (by linarith)
          have hnn : 0 ≤ wm * (k : ℝ) := mul_nonneg hwm.le (Nat.cast_nonneg k)
          linarith
        have hmul : C' * (H - wm * (k : ℝ) + 1) ^ m ≤ C' * (H + 1) ^ m :=
          mul_le_mul_of_nonneg_left hpow hC'_nn
        change _ ≤ ((m : ℝ) / ((m + 1 : ℕ) : ℝ)) * (H - wm * (k : ℝ)) ^ (m + 1) / D' +
            C' * (H - wm * (k : ℝ) + 1) ^ m at hih
        linarith
      rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_range, nsmul_eq_mul] at h1
      have hfac : ∑ k ∈ Finset.range (N + 1),
          ((m : ℝ) / ((m + 1 : ℕ) : ℝ)) * (H - wm * (k : ℝ)) ^ (m + 1) / D' =
          (((m : ℝ) / ((m + 1 : ℕ) : ℝ)) / D') *
            ∑ k ∈ Finset.range (N + 1), (H - wm * (k : ℝ)) ^ (m + 1) := by
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun k _ => by ring
      have hcoeff_nn : 0 ≤ ((m : ℝ) / ((m + 1 : ℕ) : ℝ)) / D' := by positivity
      have hcoeff_le : ((m : ℝ) / ((m + 1 : ℕ) : ℝ)) / D' ≤ 1 / D' := by
        apply div_le_div_of_nonneg_right _ hD'_pos.le
        rw [div_le_one (by positivity)]
        push_cast
        linarith
      have hlead : (((m : ℝ) / ((m + 1 : ℕ) : ℝ)) / D') *
            ∑ k ∈ Finset.range (N + 1), (H - wm * (k : ℝ)) ^ (m + 1) ≤
          (m : ℝ) / ((m + 2 : ℕ) : ℝ) * H ^ (m + 2) / D + (1 / D') * (H + 1) ^ (m + 1) := by
        have hmul := mul_le_mul_of_nonneg_left hriem_m1.2 hcoeff_nn
        rw [mul_add] at hmul
        have heq : (((m : ℝ) / ((m + 1 : ℕ) : ℝ)) / D') *
            (H ^ (m + 2) / (((m + 2 : ℕ) : ℝ) * wm)) =
            (m : ℝ) / ((m + 2 : ℕ) : ℝ) * H ^ (m + 2) / D := by
          rw [hD_eq]
          have hm1 : ((m + 1 : ℕ) : ℝ) ≠ 0 := by positivity
          have hm2 : ((m + 2 : ℕ) : ℝ) ≠ 0 := by positivity
          field_simp [hm1, hm2, hD'_pos.ne', hwm.ne']
        have herr_m : (((m : ℝ) / ((m + 1 : ℕ) : ℝ)) / D') * H ^ (m + 1) ≤
            (1 / D') * (H + 1) ^ (m + 1) := by
          calc (((m : ℝ) / ((m + 1 : ℕ) : ℝ)) / D') * H ^ (m + 1)
              ≤ (1 / D') * H ^ (m + 1) :=
                mul_le_mul_of_nonneg_right hcoeff_le (pow_nonneg hH _)
            _ ≤ (1 / D') * (H + 1) ^ (m + 1) :=
                mul_le_mul_of_nonneg_left hH_le_H1 (by positivity)
        linarith
      have herr : ((N + 1 : ℕ) : ℝ) * (C' * (H + 1) ^ m) ≤
          C' * (1 / wm + 1) * (H + 1) ^ (m + 1) := by
        calc ((N + 1 : ℕ) : ℝ) * (C' * (H + 1) ^ m)
            ≤ ((1 / wm + 1) * (H + 1)) * (C' * (H + 1) ^ m) :=
              mul_le_mul_of_nonneg_right hN1 (by positivity)
          _ = C' * (1 / wm + 1) * ((H + 1) ^ m * (H + 1)) := by ring
          _ = C' * (1 / wm + 1) * (H + 1) ^ (m + 1) := by rw [← pow_succ]
      rw [hfac] at h1
      linarith
    -- Part B: bounds on the second sum `∑_k wm * k * |Δ_m(H - wm * k)|`.
    let S2 := ∑ k ∈ Finset.range (N + 1),
      wm * (k : ℝ) * ((weightedSimplex w' hw' (H - wm * (k : ℝ))).card : ℝ)
    -- Key algebraic identity: `wm * k * (H - wm * k)^m = H * (H - wm * k)^m - (H - wm * k)^(m + 1)`.
    have hkey_sum :
        ∑ k ∈ Finset.range (N + 1), wm * (k : ℝ) * (H - wm * (k : ℝ)) ^ m =
          H * (∑ k ∈ Finset.range (N + 1), (H - wm * (k : ℝ)) ^ m) -
          ∑ k ∈ Finset.range (N + 1), (H - wm * (k : ℝ)) ^ (m + 1) := by
      rw [Finset.mul_sum, ← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun k _ => ?_
      rw [pow_succ]
      ring
    have hmain_id :
        (H * (H ^ (m + 1) / (((m + 1 : ℕ) : ℝ) * wm)) -
          H ^ (m + 2) / (((m + 2 : ℕ) : ℝ) * wm)) / D' =
          1 / ((m + 2 : ℕ) : ℝ) * H ^ (m + 2) / D := by
      rw [hD_eq]
      have hm1 : ((m + 1 : ℕ) : ℝ) ≠ 0 := by positivity
      have hm2 : ((m + 2 : ℕ) : ℝ) ≠ 0 := by positivity
      have hHpow : H * H ^ (m + 1) = H ^ (m + 2) := by rw [← pow_succ']
      field_simp [hm1, hm2, hD'_pos.ne', hwm.ne']
      push_cast
      rw [← hHpow]
      ring
    have hS2_low :
        1 / ((m + 2 : ℕ) : ℝ) * H ^ (m + 2) / D - (1 / D') * (H + 1) ^ (m + 1) ≤ S2 := by
      have h1 : (∑ k ∈ Finset.range (N + 1), wm * (k : ℝ) * (H - wm * (k : ℝ)) ^ m) / D' ≤ S2 := by
        rw [Finset.sum_div]
        refine Finset.sum_le_sum fun k hk => ?_
        have hrem := hrem_of k hk
        have hge := weightedSimplex_card_ge m w' hw' hrem
        have hmul := mul_le_mul_of_nonneg_left hge (mul_nonneg hwm.le (Nat.cast_nonneg k))
        have heq : wm * (k : ℝ) * (H - wm * (k : ℝ)) ^ m / D' =
            wm * (k : ℝ) * ((H - wm * (k : ℝ)) ^ m / D') := by ring
        rw [heq]
        exact hmul
      rw [hkey_sum] at h1
      have hH_mul : H * (H ^ (m + 1) / (((m + 1 : ℕ) : ℝ) * wm)) ≤
          H * ∑ k ∈ Finset.range (N + 1), (H - wm * (k : ℝ)) ^ m :=
        mul_le_mul_of_nonneg_left hriem_m.1 hH
      have hnum : H * (H ^ (m + 1) / (((m + 1 : ℕ) : ℝ) * wm)) -
          H ^ (m + 2) / (((m + 2 : ℕ) : ℝ) * wm) - H ^ (m + 1) ≤
          H * (∑ k ∈ Finset.range (N + 1), (H - wm * (k : ℝ)) ^ m) -
          ∑ k ∈ Finset.range (N + 1), (H - wm * (k : ℝ)) ^ (m + 1) := by
        linarith [hriem_m1.2]
      have hdiv := div_le_div_of_nonneg_right hnum hD'_pos.le
      rw [sub_div, hmain_id] at hdiv
      have herr : H ^ (m + 1) / D' ≤ (1 / D') * (H + 1) ^ (m + 1) := by
        rw [one_div_mul_eq_div]
        exact div_le_div_of_nonneg_right hH_le_H1 hD'_pos.le
      linarith
    have hS2_high :
        S2 ≤ 1 / ((m + 2 : ℕ) : ℝ) * H ^ (m + 2) / D +
          (1 / D') * (H + 1) ^ (m + 1) + Ccard * (1 / wm + 1) * (H + 1) ^ (m + 1) := by
      have h1 : S2 ≤
          (∑ k ∈ Finset.range (N + 1), wm * (k : ℝ) * (H - wm * (k : ℝ)) ^ m) / D' +
          ∑ _k ∈ Finset.range (N + 1), (Ccard * (H + 1) ^ m) := by
        rw [Finset.sum_div, ← Finset.sum_add_distrib]
        refine Finset.sum_le_sum fun k hk => ?_
        have hrem := hrem_of k hk
        have hle := hCcard (H - wm * (k : ℝ)) hrem
        have hwk_nn : 0 ≤ wm * (k : ℝ) := mul_nonneg hwm.le (Nat.cast_nonneg k)
        have hwk_le : wm * (k : ℝ) ≤ H + 1 := by linarith
        have hmul := mul_le_mul_of_nonneg_left hle hwk_nn
        rw [mul_add] at hmul
        have herr_k : wm * (k : ℝ) * (if m = 0 then (0 : ℝ) else Ccard * (H - wm * (k : ℝ) + 1) ^ (m - 1)) ≤
            Ccard * (H + 1) ^ m := by
          split_ifs with hm0
          · rw [mul_zero]; positivity
          · have hpow1 : (H - wm * (k : ℝ) + 1) ^ (m - 1) ≤ (H + 1) ^ (m - 1) := by
              apply pow_le_pow_left₀ (by linarith)
              linarith
            have hpow2 : (H + 1) * (H + 1) ^ (m - 1) = (H + 1) ^ m := by
              rw [← pow_succ', Nat.sub_add_cancel (Nat.pos_of_ne_zero hm0)]
            calc wm * (k : ℝ) * (Ccard * (H - wm * (k : ℝ) + 1) ^ (m - 1))
                ≤ (H + 1) * (Ccard * (H + 1) ^ (m - 1)) := by
                  apply mul_le_mul hwk_le (mul_le_mul_of_nonneg_left hpow1 hCcard_nn)
                    (by positivity) (by linarith)
              _ = Ccard * ((H + 1) * (H + 1) ^ (m - 1)) := by ring
              _ = Ccard * (H + 1) ^ m := by rw [hpow2]
        have heq : wm * (k : ℝ) * (H - wm * (k : ℝ)) ^ m / D' =
            wm * (k : ℝ) * ((H - wm * (k : ℝ)) ^ m / D') := by ring
        rw [heq]
        change wm * (k : ℝ) * ((weightedSimplex w' hw' (H - wm * (k : ℝ))).card : ℝ) ≤
          wm * (k : ℝ) * ((H - wm * (k : ℝ)) ^ m / D') +
          wm * (k : ℝ) * (if m = 0 then (0 : ℝ) else Ccard * (H - wm * (k : ℝ) + 1) ^ (m - 1)) at hmul
        linarith
      rw [hkey_sum, Finset.sum_const, Finset.card_range, nsmul_eq_mul] at h1
      have hH_mul : H * ∑ k ∈ Finset.range (N + 1), (H - wm * (k : ℝ)) ^ m ≤
          H * (H ^ (m + 1) / (((m + 1 : ℕ) : ℝ) * wm) + H ^ m) :=
        mul_le_mul_of_nonneg_left hriem_m.2 hH
      have hHpow : H * H ^ m = H ^ (m + 1) := by rw [← pow_succ']
      have hnum : H * (∑ k ∈ Finset.range (N + 1), (H - wm * (k : ℝ)) ^ m) -
          ∑ k ∈ Finset.range (N + 1), (H - wm * (k : ℝ)) ^ (m + 1) ≤
          H * (H ^ (m + 1) / (((m + 1 : ℕ) : ℝ) * wm)) -
          H ^ (m + 2) / (((m + 2 : ℕ) : ℝ) * wm) + H ^ (m + 1) := by
        rw [mul_add, hHpow] at hH_mul
        linarith [hriem_m1.1]
      have hdiv := div_le_div_of_nonneg_right hnum hD'_pos.le
      rw [add_div, hmain_id] at hdiv
      have herr1 : H ^ (m + 1) / D' ≤ (1 / D') * (H + 1) ^ (m + 1) := by
        rw [one_div_mul_eq_div]
        exact div_le_div_of_nonneg_right hH_le_H1 hD'_pos.le
      have herr2 : ((N + 1 : ℕ) : ℝ) * (Ccard * (H + 1) ^ m) ≤
          Ccard * (1 / wm + 1) * (H + 1) ^ (m + 1) := by
        calc ((N + 1 : ℕ) : ℝ) * (Ccard * (H + 1) ^ m)
            ≤ ((1 / wm + 1) * (H + 1)) * (Ccard * (H + 1) ^ m) :=
              mul_le_mul_of_nonneg_right hN1 (by positivity)
          _ = Ccard * (1 / wm + 1) * ((H + 1) ^ m * (H + 1)) := by ring
          _ = Ccard * (1 / wm + 1) * (H + 1) ^ (m + 1) := by rw [← pow_succ]
      linarith
    -- Combine Parts A and B!
    have hL_split :
        ((m + 1 : ℕ) : ℝ) / ((m + 1 + 1 : ℕ) : ℝ) * H ^ (m + 1 + 1) / D =
          (m : ℝ) / ((m + 2 : ℕ) : ℝ) * H ^ (m + 2) / D +
          1 / ((m + 2 : ℕ) : ℝ) * H ^ (m + 2) / D := by
      push_cast
      ring
    have hC_split : C * (H + 1) ^ (m + 1) =
        (1 / D') * (H + 1) ^ (m + 1) + (1 / D') * (H + 1) ^ (m + 1) +
        C' * (1 / wm + 1) * (H + 1) ^ (m + 1) + Ccard * (1 / wm + 1) * (H + 1) ^ (m + 1) := by
      dsimp [C]; ring
    have hnn1 : 0 ≤ (1 / D') * (H + 1) ^ (m + 1) := by positivity
    have hnn2 : 0 ≤ Ccard * (1 / wm + 1) * (H + 1) ^ (m + 1) := by positivity
    change ((m + 1 : ℕ) : ℝ) / ((m + 1 + 1 : ℕ) : ℝ) * H ^ (m + 1 + 1) / D -
        C * (H + 1) ^ (m + 1) ≤ S1 + S2 ∧
      S1 + S2 ≤ ((m + 1 : ℕ) : ℝ) / ((m + 1 + 1 : ℕ) : ℝ) * H ^ (m + 1 + 1) / D +
        C * (H + 1) ^ (m + 1)
    constructor <;> linarith

/-- Normalized linear moment asymptotic:
    `(∑ a ∈ Δ_m(H), ∑ i, w_i a_i) / H^(m + 1) → (m / (m + 1)) / (m! * ∏ w_i)`. -/
theorem weightedSimplex_moment_div_pow_tendsto (m : ℕ) (w : Fin m → ℝ) (hw : ∀ i, 0 < w i) :
    Tendsto
      (fun H : ℝ =>
        (∑ a ∈ weightedSimplex w hw H, ∑ i : Fin m, w i * (a i : ℝ)) / H ^ (m + 1))
      atTop
      (nhds (((m : ℝ) / ((m + 1 : ℕ) : ℝ)) / (((Nat.factorial m : ℕ) : ℝ) * ∏ i : Fin m, w i))) := by
  set D : ℝ := ((Nat.factorial m : ℕ) : ℝ) * ∏ i : Fin m, w i
  set c : ℝ := ((m : ℝ) / ((m + 1 : ℕ) : ℝ)) / D
  have hD : 0 < D := by
    apply mul_pos
    · exact_mod_cast Nat.factorial_pos m
    · exact Finset.prod_pos (fun i _ => hw i)
  obtain ⟨C, _, hC⟩ := weightedSimplex_moment_bounds m w hw
  have hlow : Tendsto (fun H : ℝ => c - C * ((H + 1) ^ m / H ^ (m + 1))) atTop (nhds c) := by
    have h0 : Tendsto (fun H : ℝ => C * ((H + 1) ^ m / H ^ (m + 1))) atTop (nhds (C * 0)) :=
      tendsto_const_nhds.mul (tendsto_add_one_pow_div_pow_succ m)
    rw [mul_zero] at h0
    simpa [sub_zero] using tendsto_const_nhds.sub h0
  have hhigh : Tendsto (fun H : ℝ => c + C * ((H + 1) ^ m / H ^ (m + 1))) atTop (nhds c) := by
    have h0 : Tendsto (fun H : ℝ => C * ((H + 1) ^ m / H ^ (m + 1))) atTop (nhds (C * 0)) :=
      tendsto_const_nhds.mul (tendsto_add_one_pow_div_pow_succ m)
    rw [mul_zero] at h0
    simpa [add_zero] using tendsto_const_nhds.add h0
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' hlow hhigh ?_ ?_
  · filter_upwards [eventually_gt_atTop (0 : ℝ)] with H hH
    have hHm1 : 0 < H ^ (m + 1) := pow_pos hH (m + 1)
    have hbd := (hC H hH.le).1
    have hdiv := div_le_div_of_nonneg_right hbd hHm1.le
    rw [sub_div] at hdiv
    have hsimp : ((m : ℝ) / ((m + 1 : ℕ) : ℝ)) * H ^ (m + 1) / D / H ^ (m + 1) = c := by
      dsimp [c]
      field_simp [hD.ne', hHm1.ne']
    have herr : C * (H + 1) ^ m / H ^ (m + 1) = C * ((H + 1) ^ m / H ^ (m + 1)) := by ring
    rw [hsimp, herr] at hdiv
    exact hdiv
  · filter_upwards [eventually_gt_atTop (0 : ℝ)] with H hH
    have hHm1 : 0 < H ^ (m + 1) := pow_pos hH (m + 1)
    have hbd := (hC H hH.le).2
    have hdiv := div_le_div_of_nonneg_right hbd hHm1.le
    rw [add_div] at hdiv
    have hsimp : ((m : ℝ) / ((m + 1 : ℕ) : ℝ)) * H ^ (m + 1) / D / H ^ (m + 1) = c := by
      dsimp [c]
      field_simp [hD.ne', hHm1.ne']
    have herr : C * (H + 1) ^ m / H ^ (m + 1) = C * ((H + 1) ^ m / H ^ (m + 1)) := by ring
    rw [hsimp, herr] at hdiv
    exact hdiv

/-- **Theorem 1: Weighted simplex linear-moment asymptotic.**
    As `H → ∞`, the average weighted degree `(∑ a ∈ S(H), ∑ i, w_i a_i) / (|S(H)| * H)`
    tends to `m / (m + 1)`. -/
theorem weightedSimplex_moment_asymp (m : ℕ) (_hm : 1 ≤ m) (w : Fin m → ℝ) (hw : ∀ i, 0 < w i) :
    Tendsto
      (fun H : ℝ =>
        (∑ a ∈ weightedSimplex w hw H, ∑ i : Fin m, w i * (a i : ℝ)) /
          (((weightedSimplex w hw H).card : ℝ) * H))
      atTop (nhds ((m : ℝ) / ((m + 1 : ℕ) : ℝ))) := by
  set D : ℝ := ((Nat.factorial m : ℕ) : ℝ) * ∏ i : Fin m, w i
  have hD : 0 < D := by
    apply mul_pos
    · exact_mod_cast Nat.factorial_pos m
    · exact Finset.prod_pos (fun i _ => hw i)
  have hnum := weightedSimplex_moment_div_pow_tendsto m w hw
  have hden := weightedSimplex_card_div_pow_tendsto m w hw
  have hdiv : Tendsto
      (fun H : ℝ =>
        ((∑ a ∈ weightedSimplex w hw H, ∑ i : Fin m, w i * (a i : ℝ)) / H ^ (m + 1)) /
          (((weightedSimplex w hw H).card : ℝ) / H ^ m))
      atTop (nhds ((((m : ℝ) / ((m + 1 : ℕ) : ℝ)) / D) / (1 / D))) :=
    hnum.div hden (by positivity)
  have hlim : (((m : ℝ) / ((m + 1 : ℕ) : ℝ)) / D) / (1 / D) = (m : ℝ) / ((m + 1 : ℕ) : ℝ) := by
    field_simp [hD.ne']
  rw [hlim] at hdiv
  refine hdiv.congr' ?_
  filter_upwards [eventually_gt_atTop (0 : ℝ)] with H hH
  have hHne : H ≠ 0 := hH.ne'
  have hHm : H ^ m ≠ 0 := pow_ne_zero m hHne
  rw [pow_succ]
  field_simp [hHne, hHm]

/-- **Theorem 2: Lemma 5.2 eq. (5.5) (`WH_tendsto`).**
    For `I_V(H) = weightedSimplex (Fin.cons v₀ (fun i => w i / θ)) _ H`,
    `W_H = (∑ p ∈ I_V(H), ∑ i : Fin m, w i * (p i.succ : ℝ)) / (|I_V(H)| * H)`
    tends to `(m / (m + 2)) * θ` as `H → ∞`. -/
theorem WH_tendsto (m : ℕ) (w : Fin m → ℝ) (hw : ∀ i, 0 < w i)
    {v₀ θ : ℝ} (hv₀ : 0 < v₀) (hθ : 0 < θ) :
    let v : Fin (m + 1) → ℝ := Fin.cons v₀ (fun i => w i / θ)
    let hv : ∀ j, 0 < v j := Fin.cases hv₀ (fun i => div_pos (hw i) hθ)
    Tendsto
      (fun H : ℝ =>
        (∑ p ∈ weightedSimplex v hv H, ∑ i : Fin m, w i * (p i.succ : ℝ)) /
          (((weightedSimplex v hv H).card : ℝ) * H))
      atTop (nhds (((m : ℝ) / ((m + 2 : ℕ) : ℝ)) * θ)) := by
  intro v hv
  let wθ : Fin m → ℝ := fun i => w i / θ
  have hwθ : ∀ i : Fin m, 0 < wθ i := fun i => div_pos (hw i) hθ
  set Dθ : ℝ := ((Nat.factorial m : ℕ) : ℝ) * ∏ i : Fin m, wθ i
  have hDθ : 0 < Dθ := by
    apply mul_pos
    · exact_mod_cast Nat.factorial_pos m
    · exact Finset.prod_pos (fun i _ => hwθ i)
  set Dv : ℝ := ((Nat.factorial (m + 1) : ℕ) : ℝ) * ∏ j : Fin (m + 1), v j
  have hDv_eq : Dv = ((m + 1 : ℕ) : ℝ) * Dθ * v₀ := by
    dsimp [Dv, Dθ, v, wθ]
    rw [Nat.factorial_succ, Fin.prod_univ_succ]
    simp only [Fin.cons_zero, Fin.cons_succ]
    push_cast
    ring
  have hDv : 0 < Dv := by
    rw [hDv_eq]
    positivity
  -- First establish the limit of `(∑ p ∈ I_V(H), ∑ i, wθ i * p(i.succ)) / H^(m + 2)`.
  obtain ⟨C', hC'_nn, hC'⟩ := weightedSimplex_moment_bounds m wθ hwθ
  let C : ℝ := 1 / Dθ + C' * (1 / v₀ + 1)
  have hC_nn : 0 ≤ C := by positivity
  have hsub_bounds : ∀ H : ℝ, 0 ≤ H →
      let L := ((m : ℝ) / ((m + 2 : ℕ) : ℝ)) * H ^ (m + 2) / Dv
      L - C * (H + 1) ^ (m + 1) ≤
        (∑ p ∈ weightedSimplex v hv H, ∑ i : Fin m, wθ i * (p i.succ : ℝ)) ∧
      (∑ p ∈ weightedSimplex v hv H, ∑ i : Fin m, wθ i * (p i.succ : ℝ)) ≤
        L + C * (H + 1) ^ (m + 1) := by
    intro H hH
    dsimp only
    let N := Nat.floor (H / v₀)
    have hNw : v₀ * (N : ℝ) ≤ H := by
      have := Nat.floor_le (div_nonneg hH hv₀.le)
      rwa [le_div_iff₀ hv₀, mul_comm] at this
    have hdecomp :
        (∑ p ∈ weightedSimplex v hv H, ∑ i : Fin m, wθ i * (p i.succ : ℝ)) =
          ∑ k ∈ Finset.range (N + 1),
            ∑ a' ∈ weightedSimplex wθ hwθ (H - v₀ * (k : ℝ)), ∑ i : Fin m, wθ i * (a' i : ℝ) := by
      rw [weightedSimplex_sum_cons v hv hH]
      refine Finset.sum_congr rfl fun k _ => ?_
      refine Finset.sum_congr rfl fun a' _ => ?_
      refine Finset.sum_congr rfl fun i _ => ?_
      simp only [Fin.cons_succ]
    rw [hdecomp]
    have hrem_of : ∀ k ∈ Finset.range (N + 1), 0 ≤ H - v₀ * (k : ℝ) := by
      intro k hk
      have hkN : k ≤ N := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
      have hk' : (k : ℝ) ≤ (N : ℝ) := by exact_mod_cast hkN
      nlinarith
    have hN1 : ((N + 1 : ℕ) : ℝ) ≤ (1 / v₀ + 1) * (H + 1) := floor_add_one_le_mul hv₀ hH
    have hriem := sum_sub_mul_pow_bounds (m + 1) hv₀ hH
    have hH_le_H1 : H ^ (m + 1) ≤ (H + 1) ^ (m + 1) := pow_le_pow_left₀ hH (by linarith) (m + 1)
    have hcoeff_nn : 0 ≤ ((m : ℝ) / ((m + 1 : ℕ) : ℝ)) / Dθ := by positivity
    have hcoeff_le : ((m : ℝ) / ((m + 1 : ℕ) : ℝ)) / Dθ ≤ 1 / Dθ := by
      apply div_le_div_of_nonneg_right _ hDθ.le
      rw [div_le_one (by positivity)]
      push_cast
      linarith
    have heq_main : (((m : ℝ) / ((m + 1 : ℕ) : ℝ)) / Dθ) *
        (H ^ (m + 2) / (((m + 2 : ℕ) : ℝ) * v₀)) =
        ((m : ℝ) / ((m + 2 : ℕ) : ℝ)) * H ^ (m + 2) / Dv := by
      rw [hDv_eq]
      have hm1 : ((m + 1 : ℕ) : ℝ) ≠ 0 := by positivity
      have hm2 : ((m + 2 : ℕ) : ℝ) ≠ 0 := by positivity
      field_simp [hm1, hm2, hDθ.ne', hv₀.ne']
    have herr_N : ((N + 1 : ℕ) : ℝ) * (C' * (H + 1) ^ m) ≤
        C' * (1 / v₀ + 1) * (H + 1) ^ (m + 1) := by
      calc ((N + 1 : ℕ) : ℝ) * (C' * (H + 1) ^ m)
          ≤ ((1 / v₀ + 1) * (H + 1)) * (C' * (H + 1) ^ m) :=
            mul_le_mul_of_nonneg_right hN1 (by positivity)
        _ = C' * (1 / v₀ + 1) * ((H + 1) ^ m * (H + 1)) := by ring
        _ = C' * (1 / v₀ + 1) * (H + 1) ^ (m + 1) := by rw [← pow_succ]
    have hC_split : C * (H + 1) ^ (m + 1) =
        (1 / Dθ) * (H + 1) ^ (m + 1) + C' * (1 / v₀ + 1) * (H + 1) ^ (m + 1) := by
      dsimp [C]; ring
    have hfac : ∑ k ∈ Finset.range (N + 1),
        ((m : ℝ) / ((m + 1 : ℕ) : ℝ)) * (H - v₀ * (k : ℝ)) ^ (m + 1) / Dθ =
        (((m : ℝ) / ((m + 1 : ℕ) : ℝ)) / Dθ) *
          ∑ k ∈ Finset.range (N + 1), (H - v₀ * (k : ℝ)) ^ (m + 1) := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun k _ => by ring
    constructor
    · have h1 : ∑ k ∈ Finset.range (N + 1),
          (((m : ℝ) / ((m + 1 : ℕ) : ℝ)) * (H - v₀ * (k : ℝ)) ^ (m + 1) / Dθ -
            C' * (H + 1) ^ m) ≤
          ∑ k ∈ Finset.range (N + 1),
            ∑ a' ∈ weightedSimplex wθ hwθ (H - v₀ * (k : ℝ)), ∑ i : Fin m, wθ i * (a' i : ℝ) := by
        refine Finset.sum_le_sum fun k hk => ?_
        have hrem := hrem_of k hk
        have hih := (hC' (H - v₀ * (k : ℝ)) hrem).1
        have hpow : (H - v₀ * (k : ℝ) + 1) ^ m ≤ (H + 1) ^ m := by
          apply pow_le_pow_left₀ (by linarith)
          have hnn : 0 ≤ v₀ * (k : ℝ) := mul_nonneg hv₀.le (Nat.cast_nonneg k)
          linarith
        have hmul := mul_le_mul_of_nonneg_left hpow hC'_nn
        change ((m : ℝ) / ((m + 1 : ℕ) : ℝ)) * (H - v₀ * (k : ℝ)) ^ (m + 1) / Dθ -
            C' * (H - v₀ * (k : ℝ) + 1) ^ m ≤ _ at hih
        linarith
      rw [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_range, nsmul_eq_mul, hfac] at h1
      have hmul := mul_le_mul_of_nonneg_left hriem.1 hcoeff_nn
      have hnn : 0 ≤ (1 / Dθ) * (H + 1) ^ (m + 1) := by positivity
      linarith
    · have h1 : ∑ k ∈ Finset.range (N + 1),
            ∑ a' ∈ weightedSimplex wθ hwθ (H - v₀ * (k : ℝ)), ∑ i : Fin m, wθ i * (a' i : ℝ) ≤
          ∑ k ∈ Finset.range (N + 1),
            (((m : ℝ) / ((m + 1 : ℕ) : ℝ)) * (H - v₀ * (k : ℝ)) ^ (m + 1) / Dθ +
              C' * (H + 1) ^ m) := by
        refine Finset.sum_le_sum fun k hk => ?_
        have hrem := hrem_of k hk
        have hih := (hC' (H - v₀ * (k : ℝ)) hrem).2
        have hpow : (H - v₀ * (k : ℝ) + 1) ^ m ≤ (H + 1) ^ m := by
          apply pow_le_pow_left₀ (by linarith)
          have hnn : 0 ≤ v₀ * (k : ℝ) := mul_nonneg hv₀.le (Nat.cast_nonneg k)
          linarith
        have hmul := mul_le_mul_of_nonneg_left hpow hC'_nn
        change _ ≤ ((m : ℝ) / ((m + 1 : ℕ) : ℝ)) * (H - v₀ * (k : ℝ)) ^ (m + 1) / Dθ +
            C' * (H - v₀ * (k : ℝ) + 1) ^ m at hih
        linarith
      rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_range, nsmul_eq_mul, hfac] at h1
      have hmul := mul_le_mul_of_nonneg_left hriem.2 hcoeff_nn
      rw [mul_add] at hmul
      have herr_m : (((m : ℝ) / ((m + 1 : ℕ) : ℝ)) / Dθ) * H ^ (m + 1) ≤
          (1 / Dθ) * (H + 1) ^ (m + 1) := by
        calc (((m : ℝ) / ((m + 1 : ℕ) : ℝ)) / Dθ) * H ^ (m + 1)
            ≤ (1 / Dθ) * H ^ (m + 1) :=
              mul_le_mul_of_nonneg_right hcoeff_le (pow_nonneg hH _)
          _ ≤ (1 / Dθ) * (H + 1) ^ (m + 1) :=
              mul_le_mul_of_nonneg_left hH_le_H1 (by positivity)
      linarith
  -- Convert the two-sided bound into a `Tendsto` limit for the normalized moment.
  set c : ℝ := ((m : ℝ) / ((m + 2 : ℕ) : ℝ)) / Dv
  have hsub_tendsto : Tendsto
      (fun H : ℝ => (∑ p ∈ weightedSimplex v hv H, ∑ i : Fin m, wθ i * (p i.succ : ℝ)) / H ^ (m + 2))
      atTop (nhds c) := by
    have hlow : Tendsto (fun H : ℝ => c - C * ((H + 1) ^ (m + 1) / H ^ (m + 2))) atTop (nhds c) := by
      have h0 : Tendsto (fun H : ℝ => C * ((H + 1) ^ (m + 1) / H ^ (m + 2))) atTop (nhds (C * 0)) :=
        tendsto_const_nhds.mul (tendsto_add_one_pow_div_pow_succ (m + 1))
      rw [mul_zero] at h0
      simpa [sub_zero] using tendsto_const_nhds.sub h0
    have hhigh : Tendsto (fun H : ℝ => c + C * ((H + 1) ^ (m + 1) / H ^ (m + 2))) atTop (nhds c) := by
      have h0 : Tendsto (fun H : ℝ => C * ((H + 1) ^ (m + 1) / H ^ (m + 2))) atTop (nhds (C * 0)) :=
        tendsto_const_nhds.mul (tendsto_add_one_pow_div_pow_succ (m + 1))
      rw [mul_zero] at h0
      simpa [add_zero] using tendsto_const_nhds.add h0
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' hlow hhigh ?_ ?_
    · filter_upwards [eventually_gt_atTop (0 : ℝ)] with H hH
      have hHm2 : 0 < H ^ (m + 2) := pow_pos hH (m + 2)
      have hdiv := div_le_div_of_nonneg_right (hsub_bounds H hH.le).1 hHm2.le
      rw [sub_div] at hdiv
      have hsimp : ((m : ℝ) / ((m + 2 : ℕ) : ℝ)) * H ^ (m + 2) / Dv / H ^ (m + 2) = c := by
        dsimp [c]; field_simp [hDv.ne', hHm2.ne']
      have herr : C * (H + 1) ^ (m + 1) / H ^ (m + 2) = C * ((H + 1) ^ (m + 1) / H ^ (m + 2)) := by ring
      rw [hsimp, herr] at hdiv
      exact hdiv
    · filter_upwards [eventually_gt_atTop (0 : ℝ)] with H hH
      have hHm2 : 0 < H ^ (m + 2) := pow_pos hH (m + 2)
      have hdiv := div_le_div_of_nonneg_right (hsub_bounds H hH.le).2 hHm2.le
      rw [add_div] at hdiv
      have hsimp : ((m : ℝ) / ((m + 2 : ℕ) : ℝ)) * H ^ (m + 2) / Dv / H ^ (m + 2) = c := by
        dsimp [c]; field_simp [hDv.ne', hHm2.ne']
      have herr : C * (H + 1) ^ (m + 1) / H ^ (m + 2) = C * ((H + 1) ^ (m + 1) / H ^ (m + 2)) := by ring
      rw [hsimp, herr] at hdiv
      exact hdiv
  -- Multiply by `θ` and divide by `|I_V(H)| / H^(m + 1)`.
  have hnum : Tendsto
      (fun H : ℝ => (∑ p ∈ weightedSimplex v hv H, ∑ i : Fin m, w i * (p i.succ : ℝ)) / H ^ (m + 2))
      atTop (nhds (θ * c)) := by
    have hmul := tendsto_const_nhds (x := θ) |>.mul hsub_tendsto
    refine hmul.congr fun H => ?_
    have hscale : ∑ p ∈ weightedSimplex v hv H, ∑ i : Fin m, w i * (p i.succ : ℝ) =
        θ * ∑ p ∈ weightedSimplex v hv H, ∑ i : Fin m, wθ i * (p i.succ : ℝ) := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun p _ => ?_
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun i _ => ?_
      dsimp [wθ]
      field_simp [hθ.ne']
    rw [hscale, mul_div_assoc]
  have hden := weightedSimplex_card_div_pow_tendsto (m + 1) v hv
  have hquot : Tendsto
      (fun H : ℝ =>
        ((∑ p ∈ weightedSimplex v hv H, ∑ i : Fin m, w i * (p i.succ : ℝ)) / H ^ (m + 2)) /
          (((weightedSimplex v hv H).card : ℝ) / H ^ (m + 1)))
      atTop (nhds ((θ * c) / (1 / Dv))) :=
    hnum.div hden (by positivity)
  have hlim : (θ * c) / (1 / Dv) = ((m : ℝ) / ((m + 2 : ℕ) : ℝ)) * θ := by
    dsimp [c]
    field_simp [hDv.ne']
  rw [hlim] at hquot
  refine hquot.congr' ?_
  filter_upwards [eventually_gt_atTop (0 : ℝ)] with H hH
  have hHne : H ≠ 0 := hH.ne'
  have hHm1 : H ^ (m + 1) ≠ 0 := pow_ne_zero (m + 1) hHne
  rw [pow_succ]
  field_simp [hHne, hHm1]

/-- **Theorem 3: Lemma 5.2 ratio (`MH_div_BA_tendsto`).**
    For `K ≥ 1`, `A > 0`, `θ > 0`, `v₀ > 0`, with `I_V(H)` of weights `v = (v₀, w₁/θ, …, w_m/θ)`
    and `B_A(H)` of weights `wA = (w₁/A, …, w_m/A)`,
    `(K * |I_V(H)|) / (|B_A(H)| * H) → (K / ((m + 1) * v₀)) * (θ / A)^m` as `H → ∞`. -/
theorem MH_div_BA_tendsto (m : ℕ) (w : Fin m → ℝ) (hw : ∀ i, 0 < w i)
    {K : ℕ} (_hK : 1 ≤ K) {A θ v₀ : ℝ} (hA : 0 < A) (hθ : 0 < θ) (hv₀ : 0 < v₀) :
    let v : Fin (m + 1) → ℝ := Fin.cons v₀ (fun i => w i / θ)
    let hv : ∀ j, 0 < v j := Fin.cases hv₀ (fun i => div_pos (hw i) hθ)
    let wA : Fin m → ℝ := fun i => w i / A
    let hwA : ∀ i, 0 < wA i := fun i => div_pos (hw i) hA
    Tendsto
      (fun H : ℝ =>
        ((K : ℝ) * ((weightedSimplex v hv H).card : ℝ)) /
          (((weightedSimplex wA hwA H).card : ℝ) * H))
      atTop (nhds (((K : ℝ) / (((m + 1 : ℕ) : ℝ) * v₀)) * (θ / A) ^ m)) := by
  intro v hv wA hwA
  set Dv : ℝ := ((Nat.factorial (m + 1) : ℕ) : ℝ) * ∏ j : Fin (m + 1), v j
  set DA : ℝ := ((Nat.factorial m : ℕ) : ℝ) * ∏ i : Fin m, wA i
  have hDv : 0 < Dv := by
    apply mul_pos
    · exact_mod_cast Nat.factorial_pos (m + 1)
    · exact Finset.prod_pos (fun j _ => hv j)
  have hDA : 0 < DA := by
    apply mul_pos
    · exact_mod_cast Nat.factorial_pos m
    · exact Finset.prod_pos (fun i _ => hwA i)
  have hnum : Tendsto
      (fun H : ℝ => (K : ℝ) * (((weightedSimplex v hv H).card : ℝ) / H ^ (m + 1)))
      atTop (nhds ((K : ℝ) * (1 / Dv))) :=
    tendsto_const_nhds.mul (weightedSimplex_card_div_pow_tendsto (m + 1) v hv)
  have hden := weightedSimplex_card_div_pow_tendsto m wA hwA
  have hquot : Tendsto
      (fun H : ℝ =>
        ((K : ℝ) * (((weightedSimplex v hv H).card : ℝ) / H ^ (m + 1))) /
          (((weightedSimplex wA hwA H).card : ℝ) / H ^ m))
      atTop (nhds (((K : ℝ) * (1 / Dv)) / (1 / DA))) :=
    hnum.div hden (by positivity)
  have hlim : ((K : ℝ) * (1 / Dv)) / (1 / DA) =
      ((K : ℝ) / (((m + 1 : ℕ) : ℝ) * v₀)) * (θ / A) ^ m := by
    have hprod_v : ∏ j : Fin (m + 1), v j = v₀ * ((∏ i : Fin m, w i) / θ ^ m) := by
      dsimp [v]
      rw [Fin.prod_univ_succ]
      simp only [Fin.cons_zero, Fin.cons_succ]
      rw [Finset.prod_div_distrib, Finset.prod_const, Finset.card_univ, Fintype.card_fin]
    have hprod_A : ∏ i : Fin m, wA i = (∏ i : Fin m, w i) / A ^ m := by
      dsimp [wA]
      rw [Finset.prod_div_distrib, Finset.prod_const, Finset.card_univ, Fintype.card_fin]
    have hprod_w : (∏ i : Fin m, w i) ≠ 0 := (Finset.prod_pos (fun i _ => hw i)).ne'
    have hfact : ((Nat.factorial (m + 1) : ℕ) : ℝ) =
        ((m + 1 : ℕ) : ℝ) * ((Nat.factorial m : ℕ) : ℝ) := by
      rw [Nat.factorial_succ]; push_cast; ring
    have hfact_m : ((Nat.factorial m : ℕ) : ℝ) ≠ 0 := by exact_mod_cast (Nat.factorial_pos m).ne'
    have hm1 : ((m + 1 : ℕ) : ℝ) ≠ 0 := by positivity
    have hθm : θ ^ m ≠ 0 := pow_ne_zero m hθ.ne'
    have hAm : A ^ m ≠ 0 := pow_ne_zero m hA.ne'
    dsimp [Dv, DA]
    rw [hprod_v, hprod_A, hfact, div_pow]
    field_simp [hprod_w, hfact_m, hm1, hv₀.ne', hθm, hAm]
  rw [hlim] at hquot
  refine hquot.congr' ?_
  filter_upwards [eventually_gt_atTop (0 : ℝ)] with H hH
  have hHne : H ≠ 0 := hH.ne'
  have hHm : H ^ m ≠ 0 := pow_ne_zero m hHne
  rw [pow_succ]
  field_simp [hHne, hHm]

/-- Equivalence between `weightedSimplex (fun i => w i / A) _ H` and `weightedSimplex w _ (A * H)`
    for `A > 0` and `H ≥ 0`. -/
lemma weightedSimplex_div_eq_mul {m : ℕ} (w : Fin m → ℝ) (hw : ∀ i, 0 < w i)
    {A H : ℝ} (hA : 0 < A) (hH : 0 ≤ H) :
    weightedSimplex (fun i => w i / A) (fun i => div_pos (hw i) hA) H =
      weightedSimplex w hw (A * H) := by
  ext a
  rw [mem_weightedSimplex hH, mem_weightedSimplex (mul_nonneg hA.le hH)]
  have hsum : ∑ i : Fin m, w i / A * (a i : ℝ) = (∑ i : Fin m, w i * (a i : ℝ)) / A := by
    rw [Finset.sum_div]
    refine Finset.sum_congr rfl fun i _ => by ring
  rw [hsum, div_le_iff₀ hA, mul_comm]

end EllipticLog.MomentAsymptotic
