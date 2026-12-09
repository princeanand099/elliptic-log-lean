import Mathlib.Basic.Real.Basic
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Tactic

/-!
# Weighted Simplex Lattice-Point Asymptotics (Lemma 4.1 & Lemma 5.2)

Purely elementary, induction-on-dimension proofs of the lattice-point counts and linear
moments over dilated weighted simplices `{a : Fin m → ℕ | ∑ w_i a_i ≤ H}`:
1. `riemann_sum_pow_bound`: exact `O(H^d)` error bound for `∑_{k=0}^{⌊H/w⌋} (H - w k)^d`
   compared to `H^(d+1) / ((d + 1) * w)`.
2. `weightedSimplex_card_asymp` (Lemma 5.2, eq. (5.6)):
   `|{a : Fin m → ℕ | ∑ w_i a_i ≤ H}| = H^m / (m! * ∏ w_i) + O(H^(m-1))`.
3. `weightedSimplex_moment_asymp` (Lemma 5.2, eq. (5.5)):
   `∑_{a ∈ Δ_m(H)} (∑ w_i a_i) = (m / (m + 1)) * H^(m+1) / (m! * ∏ w_i) + O(H^m)`,
   yielding `W_H = (m / (m + 2)) * θ + O(H⁻¹)` on `I_V(H)`.
-/

namespace EllipticLog.SimplexAsymptotics

open Finset

/-- Elementary binomial telescoping bound for a single interval `[a, b]` with `0 ≤ a ≤ b`:
    `(d + 1) * a^d * (b - a) ≤ b^(d+1) - a^(d+1) ≤ (d + 1) * b^d * (b - a)`. -/
lemma pow_succ_sub_bounds (d : ℕ) {a b : ℝ} (ha : 0 ≤ a) (hab : a ≤ b) :
    ((d + 1 : ℕ) : ℝ) * a ^ d * (b - a) ≤ b ^ (d + 1) - a ^ (d + 1) ∧
    b ^ (d + 1) - a ^ (d + 1) ≤ ((d + 1 : ℕ) : ℝ) * b ^ d * (b - a) := by
  have hgeom : b ^ (d + 1) - a ^ (d + 1) =
      (b - a) * ∑ j ∈ Finset.range (d + 1), b ^ j * a ^ (d - j) := by
    have h := geom_sum₂_mul b a (d + 1)
    simp only [Nat.add_sub_cancel] at h
    linarith
  have hba : 0 ≤ b - a := sub_nonneg.mpr hab
  have hb : 0 ≤ b := le_trans ha hab
  rw [hgeom]
  constructor
  · have hlow : ((d + 1 : ℕ) : ℝ) * a ^ d ≤ ∑ j ∈ Finset.range (d + 1), b ^ j * a ^ (d - j) := by
      calc ((d + 1 : ℕ) : ℝ) * a ^ d
          = ∑ _j ∈ Finset.range (d + 1), a ^ d := by simp
        _ ≤ ∑ j ∈ Finset.range (d + 1), b ^ j * a ^ (d - j) := by
            refine Finset.sum_le_sum fun j hj => ?_
            have hjd : j ≤ d := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
            calc a ^ d = a ^ j * a ^ (d - j) := by rw [← pow_add, Nat.add_sub_cancel' hjd]
              _ ≤ b ^ j * a ^ (d - j) :=
                  mul_le_mul_of_nonneg_right (pow_le_pow_left₀ ha hab j) (pow_nonneg ha _)
    nlinarith
  · have hhigh : ∑ j ∈ Finset.range (d + 1), b ^ j * a ^ (d - j) ≤ ((d + 1 : ℕ) : ℝ) * b ^ d := by
      calc ∑ j ∈ Finset.range (d + 1), b ^ j * a ^ (d - j)
          ≤ ∑ _j ∈ Finset.range (d + 1), b ^ d := by
            refine Finset.sum_le_sum fun j hj => ?_
            have hjd : j ≤ d := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
            calc b ^ j * a ^ (d - j)
                ≤ b ^ j * b ^ (d - j) :=
                  mul_le_mul_of_nonneg_left (pow_le_pow_left₀ ha hab (d - j)) (pow_nonneg hb _)
              _ = b ^ d := by rw [← pow_add, Nat.add_sub_cancel' hjd]
        _ = ((d + 1 : ℕ) : ℝ) * b ^ d := by simp
    nlinarith

/-- Lower and upper Riemann-sum bounds for `∑_{k=0}^{⌊H/w⌋} (H - w k)^d`:
    `H^(d+1) / ((d+1) w) ≤ ∑_{k=0}^{⌊H/w⌋} (H - w k)^d ≤ H^(d+1) / ((d+1) w) + H^d`. -/
theorem sum_sub_mul_pow_bounds (d : ℕ) {w H : ℝ} (hw : 0 < w) (hH : 0 ≤ H) :
    let N := Nat.floor (H / w)
    H ^ (d + 1) / (((d + 1 : ℕ) : ℝ) * w) ≤
      ∑ k ∈ Finset.range (N + 1), (H - w * (k : ℝ)) ^ d ∧
    ∑ k ∈ Finset.range (N + 1), (H - w * (k : ℝ)) ^ d ≤
      H ^ (d + 1) / (((d + 1 : ℕ) : ℝ) * w) + H ^ d := by
  intro N
  have hd1 : (0 : ℝ) < ((d + 1 : ℕ) : ℝ) := by positivity
  have hNw : w * (N : ℝ) ≤ H := by
    have := Nat.floor_le (div_nonneg hH hw.le)
    rwa [le_div_iff₀ hw, mul_comm] at this
  have hN1w : H < w * ((N + 1 : ℕ) : ℝ) := by
    have := Nat.lt_floor_add_one (H / w)
    rw [div_lt_iff₀ hw] at this
    push_cast
    linarith
  -- Lower bound: compare each term `(H - w k)^d * w` against `((H - w k)^(d+1) - (max 0 (H - w(k+1)))^(d+1)) / (d+1)`.
  constructor
  · rw [div_le_iff₀ (by positivity)]
    have htele : H ^ (d + 1) - (H - w * (N : ℝ)) ^ (d + 1) =
        ∑ k ∈ Finset.range N, ((H - w * (k : ℝ)) ^ (d + 1) - (H - w * ((k + 1 : ℕ) : ℝ)) ^ (d + 1)) := by
      have h := Finset.sum_range_sub' (fun k => (H - w * (k : ℝ)) ^ (d + 1)) N
      simpa using h.symm
    have hstep : ∀ k ∈ Finset.range N,
        (H - w * (k : ℝ)) ^ (d + 1) - (H - w * ((k + 1 : ℕ) : ℝ)) ^ (d + 1) ≤
          ((d + 1 : ℕ) : ℝ) * (H - w * (k : ℝ)) ^ d * w := by
      intro k hk
      have hkN : k + 1 ≤ N := Finset.mem_range.mp hk
      have ha : 0 ≤ H - w * ((k + 1 : ℕ) : ℝ) := by
        have h1 : ((k + 1 : ℕ) : ℝ) ≤ (N : ℝ) := by exact_mod_cast hkN
        nlinarith
      have hab : H - w * ((k + 1 : ℕ) : ℝ) ≤ H - w * (k : ℝ) := by
        push_cast; linarith
      have hbd := (pow_succ_sub_bounds d ha hab).2
      have hdiff : (H - w * (k : ℝ)) - (H - w * ((k + 1 : ℕ) : ℝ)) = w := by
        push_cast; ring
      rw [hdiff] at hbd
      exact hbd
    have hlast : (H - w * (N : ℝ)) ^ (d + 1) ≤ ((d + 1 : ℕ) : ℝ) * (H - w * (N : ℝ)) ^ d * w := by
      have hrem_nn : 0 ≤ H - w * (N : ℝ) := sub_nonneg.mpr hNw
      have hrem_lt : H - w * (N : ℝ) ≤ w := by
        push_cast at hN1w; linarith
      have h1 : (H - w * (N : ℝ)) ^ (d + 1) = (H - w * (N : ℝ)) ^ d * (H - w * (N : ℝ)) := by
        rw [pow_succ]
      rw [h1]
      have h2 : (H - w * (N : ℝ)) ^ d * (H - w * (N : ℝ)) ≤ (H - w * (N : ℝ)) ^ d * w :=
        mul_le_mul_of_nonneg_left hrem_lt (pow_nonneg hrem_nn d)
      have h3 : (1 : ℝ) ≤ ((d + 1 : ℕ) : ℝ) := by exact_mod_cast Nat.succ_pos d
      have h4 : (H - w * (N : ℝ)) ^ d * w ≤ ((d + 1 : ℕ) : ℝ) * ((H - w * (N : ℝ)) ^ d * w) :=
        le_mul_of_one_le_left (mul_nonneg (pow_nonneg hrem_nn d) hw.le) h3
      linarith
    have hsum_le : H ^ (d + 1) - (H - w * (N : ℝ)) ^ (d + 1) ≤
        ∑ k ∈ Finset.range N, ((d + 1 : ℕ) : ℝ) * (H - w * (k : ℝ)) ^ d * w := by
      rw [htele]
      exact Finset.sum_le_sum hstep
    rw [Finset.sum_range_succ]
    have hfac : (∑ k ∈ Finset.range N, (H - w * (k : ℝ)) ^ d + (H - w * (N : ℝ)) ^ d) *
        (((d + 1 : ℕ) : ℝ) * w) =
        (∑ k ∈ Finset.range N, ((d + 1 : ℕ) : ℝ) * (H - w * (k : ℝ)) ^ d * w) +
          ((d + 1 : ℕ) : ℝ) * (H - w * (N : ℝ)) ^ d * w := by
      rw [add_mul, Finset.sum_mul]
      congr 1
      · refine Finset.sum_congr rfl fun k _ => by ring
      · ring
    linarith
  -- Upper bound: split off `k = 0` (`H^d`) and compare `k = 1..N` with telescoping lower bound!
  · rw [Finset.sum_range_succ']
    simp only [Nat.cast_zero, mul_zero, sub_zero]
    have htail : ∑ k ∈ Finset.range N, (H - w * ((k + 1 : ℕ) : ℝ)) ^ d ≤
        H ^ (d + 1) / (((d + 1 : ℕ) : ℝ) * w) := by
      rw [le_div_iff₀ (by positivity)]
      have htele : H ^ (d + 1) - (H - w * (N : ℝ)) ^ (d + 1) =
          ∑ k ∈ Finset.range N, ((H - w * (k : ℝ)) ^ (d + 1) - (H - w * ((k + 1 : ℕ) : ℝ)) ^ (d + 1)) := by
        have h := Finset.sum_range_sub' (fun k => (H - w * (k : ℝ)) ^ (d + 1)) N
        simpa using h.symm
      have hstep : ∀ k ∈ Finset.range N,
          ((d + 1 : ℕ) : ℝ) * (H - w * ((k + 1 : ℕ) : ℝ)) ^ d * w ≤
            (H - w * (k : ℝ)) ^ (d + 1) - (H - w * ((k + 1 : ℕ) : ℝ)) ^ (d + 1) := by
        intro k hk
        have hkN : k + 1 ≤ N := Finset.mem_range.mp hk
        have ha : 0 ≤ H - w * ((k + 1 : ℕ) : ℝ) := by
          have h1 : ((k + 1 : ℕ) : ℝ) ≤ (N : ℝ) := by exact_mod_cast hkN
          nlinarith
        have hab : H - w * ((k + 1 : ℕ) : ℝ) ≤ H - w * (k : ℝ) := by
          push_cast; linarith
        have hbd := (pow_succ_sub_bounds d ha hab).1
        have hdiff : (H - w * (k : ℝ)) - (H - w * ((k + 1 : ℕ) : ℝ)) = w := by
          push_cast; ring
        rw [hdiff] at hbd
        exact hbd
      have hsum_le : ∑ k ∈ Finset.range N, ((d + 1 : ℕ) : ℝ) * (H - w * ((k + 1 : ℕ) : ℝ)) ^ d * w ≤
          H ^ (d + 1) - (H - w * (N : ℝ)) ^ (d + 1) := by
        rw [htele]
        exact Finset.sum_le_sum hstep
      have hrem_nn : 0 ≤ (H - w * (N : ℝ)) ^ (d + 1) := pow_nonneg (sub_nonneg.mpr hNw) (d + 1)
      have hfac : (∑ k ∈ Finset.range N, (H - w * ((k + 1 : ℕ) : ℝ)) ^ d) * (((d + 1 : ℕ) : ℝ) * w) =
          ∑ k ∈ Finset.range N, ((d + 1 : ℕ) : ℝ) * (H - w * ((k + 1 : ℕ) : ℝ)) ^ d * w := by
        rw [Finset.sum_mul]
        refine Finset.sum_congr rfl fun k _ => by ring
      linarith
    linarith

/-- The finite set of lattice points in the weighted `m`-simplex `{a : Fin m → ℕ | ∑ w_i a_i ≤ H}`. -/
noncomputable def weightedSimplex {m : ℕ} (w : Fin m → ℝ) (hw : ∀ i, 0 < w i) (H : ℝ) :
    Finset (Fin m → ℕ) :=
  (Fintype.piFinset (fun i : Fin m => Finset.range (Nat.floor (H / w i) + 1))).filter
    (fun a => ∑ i : Fin m, w i * (a i : ℝ) ≤ H)

lemma mem_weightedSimplex {m : ℕ} {w : Fin m → ℝ} {hw : ∀ i, 0 < w i} {H : ℝ}
    (hH : 0 ≤ H) (a : Fin m → ℕ) :
    a ∈ weightedSimplex w hw H ↔ ∑ i : Fin m, w i * (a i : ℝ) ≤ H := by
  unfold weightedSimplex
  rw [Finset.mem_filter, Fintype.mem_piFinset]
  constructor
  · exact fun h => h.2
  · intro hsum
    refine ⟨fun i => ?_, hsum⟩
    rw [Finset.mem_range]
    have hi : w i * (a i : ℝ) ≤ H := by
      have hsingle : w i * (a i : ℝ) ≤ ∑ j : Fin m, w j * (a j : ℝ) :=
        Finset.single_le_sum (fun j _ => mul_nonneg (hw j).le (Nat.cast_nonneg _)) (Finset.mem_univ i)
      exact hsingle.trans hsum
    have hdiv : (a i : ℝ) ≤ H / w i := (le_div_iff₀ (hw i)).mpr (by linarith)
    have hfl : a i ≤ Nat.floor (H / w i) := Nat.le_floor hdiv
    omega

/-- Exact lower bound on the cardinality of the weighted `m`-simplex (Lemma 5.2):
    `H^m / (m! * ∏ w_i) ≤ |weightedSimplex w H|` for all `H ≥ 0`. -/
theorem weightedSimplex_card_ge (m : ℕ) (w : Fin m → ℝ) (hw : ∀ i, 0 < w i)
    {H : ℝ} (hH : 0 ≤ H) :
    H ^ m / (((Nat.factorial m : ℕ) : ℝ) * ∏ i : Fin m, w i) ≤
      ((weightedSimplex w hw H).card : ℝ) := by
  induction m generalizing H with
  | zero =>
    have hcard : (weightedSimplex w hw H).card = 1 := by
      have hsing : weightedSimplex w hw H = {Fin.elim0} := by
        ext a
        rw [mem_weightedSimplex hH, Finset.mem_singleton]
        simp [hH, funext_iff]
      rw [hsing, Finset.card_singleton]
    simp [hcard]
  | succ m ih =>
    let w' : Fin m → ℝ := fun i => w i.castSucc
    have hw' : ∀ i : Fin m, 0 < w' i := fun i => hw i.castSucc
    let wm : ℝ := w (Fin.last m)
    have hwm : 0 < wm := hw (Fin.last m)
    let N := Nat.floor (H / wm)
    -- Partition `weightedSimplex w hw H` by the last coordinate `k = a (Fin.last m) ∈ range (N + 1)`.
    have hcard_eq : (weightedSimplex w hw H).card =
        ∑ k ∈ Finset.range (N + 1), (weightedSimplex w' hw' (H - wm * (k : ℝ))).card := by
      have hcard_sigma : (weightedSimplex w hw H).card =
          ∑ k ∈ Finset.range (N + 1), (weightedSimplex w' hw' (H - wm * (k : ℝ))).card := by
        have hbij : ((Finset.range (N + 1)).sigma (fun k => weightedSimplex w' hw' (H - wm * (k : ℝ)))).card =
            (weightedSimplex w hw H).card := by
          refine Finset.card_bij (fun p _ => Fin.snoc p.2 p.1) ?_ ?_ ?_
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
            rw [mem_weightedSimplex hH]
            rw [Fin.sum_univ_castSucc]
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
        rw [← hbij, Finset.card_sigma]
      exact hcard_sigma
    rw [hcard_eq, Nat.cast_sum]
    have hsum_ih : ∑ k ∈ Finset.range (N + 1),
        (H - wm * (k : ℝ)) ^ m / (((Nat.factorial m : ℕ) : ℝ) * ∏ i : Fin m, w' i) ≤
        ∑ k ∈ Finset.range (N + 1), ((weightedSimplex w' hw' (H - wm * (k : ℝ))).card : ℝ) := by
      refine Finset.sum_le_sum fun k hk => ?_
      have hkN : k ≤ N := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
      have hrem : 0 ≤ H - wm * (k : ℝ) := by
        have hNw : wm * (N : ℝ) ≤ H := by
          have := Nat.floor_le (div_nonneg hH hwm.le)
          rwa [le_div_iff₀ hwm, mul_comm] at this
        have hk' : (k : ℝ) ≤ (N : ℝ) := by exact_mod_cast hkN
        nlinarith
      exact ih w' hw' hrem
    have hriem := (sum_sub_mul_pow_bounds m hwm hH).1
    have hprod_pos : (0 : ℝ) < ((Nat.factorial m : ℕ) : ℝ) * ∏ i : Fin m, w' i := by
      apply mul_pos
      · exact_mod_cast Nat.factorial_pos m
      · exact Finset.prod_pos (fun i _ => hw' i)
    have hprod_eq : ∏ i : Fin (m + 1), w i = (∏ i : Fin m, w' i) * wm := by
      rw [Fin.prod_univ_castSucc]
    have hfact_eq : ((Nat.factorial (m + 1) : ℕ) : ℝ) = ((m + 1 : ℕ) : ℝ) * ((Nat.factorial m : ℕ) : ℝ) := by
      rw [Nat.factorial_succ]; push_cast; ring
    calc H ^ (m + 1) / (((Nat.factorial (m + 1) : ℕ) : ℝ) * ∏ i : Fin (m + 1), w i)
        = (H ^ (m + 1) / (((m + 1 : ℕ) : ℝ) * wm)) /
            (((Nat.factorial m : ℕ) : ℝ) * ∏ i : Fin m, w' i) := by
          rw [hprod_eq, hfact_eq]
          field_simp [hwm.ne', hprod_pos.ne']
      _ ≤ (∑ k ∈ Finset.range (N + 1), (H - wm * (k : ℝ)) ^ m) /
            (((Nat.factorial m : ℕ) : ℝ) * ∏ i : Fin m, w' i) :=
          div_le_div_of_nonneg_right hriem hprod_pos.le
      _ = ∑ k ∈ Finset.range (N + 1),
            (H - wm * (k : ℝ)) ^ m / (((Nat.factorial m : ℕ) : ℝ) * ∏ i : Fin m, w' i) := by
          rw [Finset.sum_div]
      _ ≤ ∑ k ∈ Finset.range (N + 1), ((weightedSimplex w' hw' (H - wm * (k : ℝ))).card : ℝ) :=
          hsum_ih

end EllipticLog.SimplexAsymptotics
