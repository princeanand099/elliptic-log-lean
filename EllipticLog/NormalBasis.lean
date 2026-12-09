import Mathlib.Data.Finset.Max
import Mathlib.Data.Finset.SymmDiff
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
import Mathlib.Tactic

/-!
# Weighted Transverse Multiplicity and Normal-Basis Reduction (Section 4.3)

This module formalizes Section 4.3 Proposition 4.4 of
*Irrationality Exponents of Real Elliptic Logarithms*:
- Given weights `w, v : Fin (m + 1) → ℝ` and `C_* : ℝ` satisfying the separated-weight
  inequality `∏_{a ∈ A} w a > C_* * ∏_{b ∈ B} v b` whenever `A, B : Finset (Fin (m + 1))`
  satisfy `A.card = B.card`, `A ≠ B`, and `max (A ∆ B) ∈ A`.
- For any `k × (m + 1)` matrix `M` over a field `K` in reduced row echelon form with columns
  ordered `m, m - 1, ..., 1, 0` and pivot set `A` of cardinality `k` satisfying the transverse
  bound `∀ B, IsFrameNormalBasis M B → ∏_{a ∈ A} w a ≤ C_* * ∏_{b ∈ B} v b` (where the frame
  vectors are `D_j = e_j` for `j ≥ 1` and `D_0 = ∑_r e_r`), we prove the dichotomy:
  1. Either `0 ∈ A` (and the pivot-`0` row of `M` equals `e_0`, so `e_0` lies in the row space
     of `M`), or
  2. `0 ∉ A` and every pivot row `r` (with pivot `i = piv r ∈ A`) equals `e_i - e_0`.
-/

namespace EllipticLog.NormalBasis

open scoped Matrix

section FrameDefinitions

variable {K : Type*} [Field K] {m k : ℕ}

/-- The frame vector `D_b ∈ K^{m+1}`: `D_0 = ∑_r e_r` (the all-ones vector) and `D_j = e_j`
for `j ≥ 1`. -/
def frameVec (b : Fin (m + 1)) : Fin (m + 1) → K :=
  if b = 0 then fun _ => 1 else Pi.single b 1

@[simp] lemma frameVec_zero (j : Fin (m + 1)) :
    (frameVec (K := K) (0 : Fin (m + 1))) j = 1 := by
  simp [frameVec]

lemma frameVec_of_ne_zero {b : Fin (m + 1)} (hb : b ≠ 0) :
    frameVec (K := K) b = Pi.single b 1 := by
  simp [frameVec, hb]

/-- Pairing of the `r`-th conormal row of `M` with the `b`-th frame vector `D_b`:
`ψ_r(D_b) = ∑_j M_{r, j} (D_b)_j`. -/
def evalFrame (M : Matrix (Fin k) (Fin (m + 1)) K) (r : Fin k) (b : Fin (m + 1)) : K :=
  ∑ j : Fin (m + 1), M r j * frameVec b j

lemma evalFrame_zero (M : Matrix (Fin k) (Fin (m + 1)) K) (r : Fin k) :
    evalFrame M r 0 = ∑ j : Fin (m + 1), M r j := by
  simp [evalFrame, frameVec]

lemma evalFrame_of_ne_zero (M : Matrix (Fin k) (Fin (m + 1)) K) (r : Fin k)
    {b : Fin (m + 1)} (hb : b ≠ 0) :
    evalFrame M r b = M r b := by
  unfold evalFrame
  rw [frameVec_of_ne_zero hb]
  simp [Pi.single_apply]

/-- A subset `B ⊆ {0, 1, ..., m}` of size `k` is a *frame normal basis* for `M` if the
`k` frame-evaluation columns `{r ↦ ψ_r(D_b) : b ∈ B}` are linearly independent over `K`
(equivalently, the `k × k` evaluation matrix `(ψ_r(D_b))_{r, b ∈ B}` is nonsingular). -/
def IsFrameNormalBasis (M : Matrix (Fin k) (Fin (m + 1)) K)
    (B : Finset (Fin (m + 1))) : Prop :=
  B.card = k ∧ LinearIndependent K (fun b : B => fun r : Fin k => evalFrame M r b.1)

/-- Equivalence with nonvanishing determinant of the `k × k` evaluation matrix for any
enumeration `e : Fin k ≃ B`. -/
theorem isFrameNormalBasis_iff_det_ne_zero (M : Matrix (Fin k) (Fin (m + 1)) K)
    (B : Finset (Fin (m + 1))) (hcard : B.card = k) (e : Fin k ≃ B) :
    IsFrameNormalBasis M B ↔
      (Matrix.of fun r s : Fin k => evalFrame M r (e s).1).det ≠ 0 := by
  let N : Matrix (Fin k) (Fin k) K := Matrix.of fun r s => evalFrame M r (e s).1
  change IsFrameNormalBasis M B ↔ N.det ≠ 0
  have hmulVec : ∀ v : Fin k → K,
      N *ᵥ v = ∑ s : Fin k, v s • (fun r : Fin k => evalFrame M r (e s).1) := by
    intro v
    ext r
    simp [N, Matrix.mulVec, dotProduct, mul_comm]
  constructor
  · rintro ⟨_, hli⟩ hdet
    have hli_comp : LinearIndependent K (fun s : Fin k => fun r : Fin k => evalFrame M r (e s).1) :=
      hli.comp e e.injective
    obtain ⟨v, hv_ne, hv_zero⟩ := Matrix.exists_mulVec_eq_zero_iff.mpr hdet
    rw [hmulVec] at hv_zero
    have hv_eq : v = 0 := funext ((Fintype.linearIndependent_iff.mp hli_comp) v hv_zero)
    exact hv_ne hv_eq
  · intro hdet
    refine ⟨hcard, ?_⟩
    have hli_comp : LinearIndependent K (fun s : Fin k => fun r : Fin k => evalFrame M r (e s).1) := by
      rw [Fintype.linearIndependent_iff]
      intro v hv
      by_contra hne
      have hv_ne : v ≠ 0 := fun h => hne (by intro s; simp [h])
      have hv_zero : N *ᵥ v = 0 := by rw [hmulVec]; exact hv
      exact hdet (Matrix.exists_mulVec_eq_zero_iff.mp ⟨v, hv_ne, hv_zero⟩)
    have h := hli_comp.comp e.symm e.symm.injective
    convert h using 1
    ext b r
    simp

/-- A `k × (m + 1)` matrix `M` is in *descending-column reduced row echelon form* (columns
ordered `m, m - 1, ..., 1, 0`) with pivot assignment `piv : Fin k → Fin (m + 1)` if:
1. `piv` is injective (so the pivot set `A = univ.image piv` has cardinality `k`);
2. the submatrix on pivot columns is the identity (`M r (piv s) = δ_{r, s}`);
3. all entries strictly to the left of the pivot (column index `j > piv r`) vanish. -/
structure IsDescRREF (M : Matrix (Fin k) (Fin (m + 1)) K)
    (piv : Fin k → Fin (m + 1)) : Prop where
  piv_injective : Function.Injective piv
  pivot_one : ∀ r : Fin k, M r (piv r) = 1
  pivot_col_zero : ∀ r s : Fin k, r ≠ s → M r (piv s) = 0
  left_of_pivot_zero : ∀ r : Fin k, ∀ j : Fin (m + 1), piv r < j → M r j = 0

lemma IsDescRREF.pivotSet_card {M : Matrix (Fin k) (Fin (m + 1)) K}
    {piv : Fin k → Fin (m + 1)} (hM : IsDescRREF M piv) :
    (Finset.univ.image piv).card = k := by
  rw [Finset.card_image_of_injective _ hM.piv_injective, Finset.card_univ, Fintype.card_fin]

/-- The separated-weight condition (eq. (4.77) of the manuscript): whenever `A, B ⊆ {0, ..., m}`
are distinct subsets of the same cardinality with `max (A ∆ B) ∈ A`, one has
`∏_{a ∈ A} w a > C_* * ∏_{b ∈ B} v b`. -/
def SeparatedWeights (w v : Fin (m + 1) → ℝ) (C_star : ℝ) : Prop :=
  ∀ A B : Finset (Fin (m + 1)),
    A.card = B.card →
    (hne : A ≠ B) →
    (symmDiff A B).max' (Finset.symmDiff_nonempty.mpr hne) ∈ A →
    C_star * ∏ b ∈ B, v b < ∏ a ∈ A, w a

end FrameDefinitions

section SymmDiffSwap

variable {m : ℕ}

lemma symmDiff_insert_erase {A : Finset (Fin (m + 1))} {i j : Fin (m + 1)}
    (hi : i ∈ A) (hj : j ∉ A) :
    symmDiff A (insert j (A.erase i)) = {i, j} := by
  ext x
  simp only [Finset.mem_symmDiff, Finset.mem_insert, Finset.mem_erase, Finset.mem_singleton]
  by_cases hxi : x = i
  · subst hxi
    have hxj : x ≠ j := fun h => hj (h ▸ hi)
    simp [hi, hxj]
  · by_cases hxj : x = j
    · subst hxj
      simp [hj, hxi]
    · simp [hxi, hxj]

lemma max'_pair_eq_left {i j : Fin (m + 1)} (hji : j < i) :
    ({i, j} : Finset (Fin (m + 1))).max' (by simp) = i := by
  apply le_antisymm
  · rw [Finset.max'_le_iff]
    intro x hx
    simp only [Finset.mem_insert, Finset.mem_singleton] at hx
    rcases hx with rfl | rfl
    · exact le_rfl
    · exact le_of_lt hji
  · exact Finset.le_max' _ _ (by simp)

lemma card_insert_erase {A : Finset (Fin (m + 1))} {i j : Fin (m + 1)}
    (hi : i ∈ A) (hj : j ∉ A) :
    (insert j (A.erase i)).card = A.card := by
  have hj_not : j ∉ A.erase i := fun h => hj (Finset.mem_of_mem_erase h)
  rw [Finset.card_insert_of_notMem hj_not, Finset.card_erase_of_mem hi]
  have hpos : 1 ≤ A.card := Finset.one_le_card.mpr ⟨i, hi⟩
  omega

lemma ne_insert_erase {A : Finset (Fin (m + 1))} {i j : Fin (m + 1)}
    (hj : j ∉ A) :
    A ≠ insert j (A.erase i) := by
  intro h
  have : j ∈ A := h ▸ Finset.mem_insert_self j _
  exact hj this

end SymmDiffSwap

section MainDichotomy

variable {K : Type*} [Field K] {m k : ℕ}

/-- Helper lemma: if `0 ∉ A` and for a row `r` with pivot `i = piv r`, an index `j ∉ A`
satisfies `evalFrame M r j ≠ 0`, then `B = insert j (A.erase i)` is a frame normal basis
for `M`. -/
lemma isFrameNormalBasis_swap
    {M : Matrix (Fin k) (Fin (m + 1)) K} {piv : Fin k → Fin (m + 1)}
    (hM : IsDescRREF M piv)
    (h0 : (0 : Fin (m + 1)) ∉ Finset.univ.image piv)
    (r : Fin k) {j : Fin (m + 1)}
    (hj : j ∉ Finset.univ.image piv)
    (heval : evalFrame M r j ≠ 0) :
    IsFrameNormalBasis M (insert j ((Finset.univ.image piv).erase (piv r))) := by
  set A : Finset (Fin (m + 1)) := Finset.univ.image piv
  have hiA : piv r ∈ A := Finset.mem_image_of_mem piv (Finset.mem_univ r)
  set B : Finset (Fin (m + 1)) := insert j (A.erase (piv r))
  refine ⟨by rw [card_insert_erase hiA hj, hM.pivotSet_card], ?_⟩
  rw [Fintype.linearIndependent_iff]
  intro c hc
  -- First show `c ⟨j, _⟩ = 0` by evaluating at row `r`.
  have hjB : j ∈ B := Finset.mem_insert_self j _
  have hrow_r : ∑ b : B, c b * evalFrame M r b.1 = 0 := by
    have := congr_fun hc r
    simpa [Finset.sum_apply, Pi.smul_apply, smul_eq_mul] using this
  have hother_r : ∀ b : B, b ≠ ⟨j, hjB⟩ → evalFrame M r b.1 = 0 := by
    intro b hb
    have hb_mem : b.1 ∈ A.erase (piv r) := by
      have := b.2
      rw [Finset.mem_insert] at this
      rcases this with hbj | hbe
      · exfalso; exact hb (Subtype.ext hbj)
      · exact hbe
    have hb_ne_piv : b.1 ≠ piv r := (Finset.mem_erase.mp hb_mem).1
    have hbA : b.1 ∈ A := (Finset.mem_erase.mp hb_mem).2
    have hb_ne_zero : b.1 ≠ 0 := fun h => h0 (h ▸ hbA)
    obtain ⟨t, -, ht⟩ := Finset.mem_image.mp hbA
    have htr : r ≠ t := fun h => hb_ne_piv (by rw [← ht, h])
    rw [evalFrame_of_ne_zero M r hb_ne_zero, ← ht]
    exact hM.pivot_col_zero r t htr
  have hcj_mul : c ⟨j, hjB⟩ * evalFrame M r j = 0 := by
    rw [← hrow_r]
    symm
    refine Finset.sum_eq_single (⟨j, hjB⟩ : B) ?_ ?_
    · intro b _ hb
      rw [hother_r b hb, mul_zero]
    · intro h; exact absurd (Finset.mem_univ _) h
  have hcj : c ⟨j, hjB⟩ = 0 := (mul_eq_zero.mp hcj_mul).resolve_right heval
  -- Now show `c b = 0` for every `b : B`.
  intro b
  by_cases hbj : b = ⟨j, hjB⟩
  · rw [hbj]; exact hcj
  · have hb_mem : b.1 ∈ A.erase (piv r) := by
      have := b.2
      rw [Finset.mem_insert] at this
      rcases this with h | h
      · exfalso; exact hbj (Subtype.ext h)
      · exact h
    have hbA : b.1 ∈ A := (Finset.mem_erase.mp hb_mem).2
    obtain ⟨t, -, ht⟩ := Finset.mem_image.mp hbA
    have hrow_t : ∑ u : B, c u * evalFrame M t u.1 = 0 := by
      have := congr_fun hc t
      simpa [Finset.sum_apply, Pi.smul_apply, smul_eq_mul] using this
    have hcb_mul : c b * evalFrame M t b.1 = 0 := by
      rw [← hrow_t]
      symm
      refine Finset.sum_eq_single b ?_ ?_
      · intro u _ hub
        by_cases huj : u = ⟨j, hjB⟩
        · rw [huj, hcj, zero_mul]
        · have hu_mem : u.1 ∈ A.erase (piv r) := by
            have := u.2
            rw [Finset.mem_insert] at this
            rcases this with h | h
            · exfalso; exact huj (Subtype.ext h)
            · exact h
          have huA : u.1 ∈ A := (Finset.mem_erase.mp hu_mem).2
          have hu_ne_zero : u.1 ≠ 0 := fun h => h0 (h ▸ huA)
          obtain ⟨s, -, hs⟩ := Finset.mem_image.mp huA
          have hts : t ≠ s := fun h => hub (Subtype.ext (by rw [← hs, ← ht, h]))
          rw [evalFrame_of_ne_zero M t hu_ne_zero, ← hs, hM.pivot_col_zero t s hts, mul_zero]
      · intro h; exact absurd (Finset.mem_univ _) h
    have hb_ne_zero : b.1 ≠ 0 := fun h => h0 (h ▸ hbA)
    rw [evalFrame_of_ne_zero M t hb_ne_zero, ← ht, hM.pivot_one t, mul_one] at hcb_mul
    exact hcb_mul

/-- **Proposition 4.4 (RREF Normal-Basis Dichotomy):**
Suppose `w, v : Fin (m + 1) → ℝ` and `C_* : ℝ` satisfy the separated-weight inequality, and
`M : Matrix (Fin k) (Fin (m + 1)) K` is a `k × (m + 1)` matrix in descending-column RREF
with pivot assignment `piv` and pivot set `A = univ.image piv` satisfying the transverse bound
`∀ B, IsFrameNormalBasis M B → ∏ a ∈ A, w a ≤ C_* * ∏ b ∈ B, v b`.
Then EITHER:
1. `0 ∈ A`, and the row with pivot `0` equals `e_0` (`Pi.single 0 1`), so `e_0` lies in the
   row space of `M`; OR
2. `0 ∉ A`, and every row `r` (with pivot `i = piv r ∈ A`) equals `e_i - e_0`
   (`Pi.single (piv r) 1 - Pi.single 0 1`). -/
theorem normalBasis_dichotomy
    {w v : Fin (m + 1) → ℝ} {C_star : ℝ}
    (hsep : SeparatedWeights w v C_star)
    {M : Matrix (Fin k) (Fin (m + 1)) K} {piv : Fin k → Fin (m + 1)}
    (hM : IsDescRREF M piv)
    (htrans : ∀ B : Finset (Fin (m + 1)), IsFrameNormalBasis M B →
      ∏ a ∈ Finset.univ.image piv, w a ≤ C_star * ∏ b ∈ B, v b) :
    ((0 : Fin (m + 1)) ∈ Finset.univ.image piv ∧
        ∃ r : Fin k, piv r = 0 ∧ M r = Pi.single 0 1) ∨
    ((0 : Fin (m + 1)) ∉ Finset.univ.image piv ∧
        ∀ r : Fin k, M r = Pi.single (piv r) 1 - Pi.single 0 1) := by
  set A : Finset (Fin (m + 1)) := Finset.univ.image piv
  by_cases h0 : (0 : Fin (m + 1)) ∈ A
  · -- Case 1: `0 ∈ A`, so the pivot-0 row is `e_0`.
    left
    refine ⟨h0, ?_⟩
    obtain ⟨r, -, hr⟩ := Finset.mem_image.mp h0
    refine ⟨r, hr, ?_⟩
    ext j
    by_cases hj : j = 0
    · subst hj
      rw [← hr, hM.pivot_one r]
      simp [hr]
    · have hlt : piv r < j := by
        rw [hr]
        exact Fin.pos_iff_ne_zero.mpr hj
      rw [hM.left_of_pivot_zero r j hlt]
      simp [hj]
  · -- Case 2: `0 ∉ A`.
    right
    refine ⟨h0, ?_⟩
    intro r
    set i : Fin (m + 1) := piv r
    have hiA : i ∈ A := Finset.mem_image_of_mem piv (Finset.mem_univ r)
    have hi_ne_zero : i ≠ 0 := fun h => h0 (h ▸ hiA)
    have hi_pos : (0 : Fin (m + 1)) < i := Fin.pos_iff_ne_zero.mpr hi_ne_zero
    -- Step 2a: For every `j` with `j ≠ 0` and `j ≠ i`, `M r j = 0`.
    have hvanish : ∀ j : Fin (m + 1), j ≠ 0 → j ≠ i → M r j = 0 := by
      intro j hj0 hji
      by_cases hgt : i < j
      · exact hM.left_of_pivot_zero r j hgt
      · by_cases hjA : j ∈ A
        · obtain ⟨s, -, hs⟩ := Finset.mem_image.mp hjA
          have hrs : r ≠ s := fun h => hji (by rw [← hs, ← h])
          rw [← hs]
          exact hM.pivot_col_zero r s hrs
        · -- Here `0 < j < i` and `j ∉ A`.
          have hlt : j < i := lt_of_le_of_ne (not_lt.mp hgt) hji
          by_contra hMrj
          have heval : evalFrame M r j ≠ 0 := by
            rwa [evalFrame_of_ne_zero M r hj0]
          have hB : IsFrameNormalBasis M (insert j (A.erase i)) :=
            isFrameNormalBasis_swap hM h0 r hjA heval
          have hle := htrans _ hB
          have hne : A ≠ insert j (A.erase i) := ne_insert_erase hjA
          have hcard : A.card = (insert j (A.erase i)).card :=
            (card_insert_erase hiA hjA).symm
          have hmax : (symmDiff A (insert j (A.erase i))).max'
              (Finset.symmDiff_nonempty.mpr hne) ∈ A := by
            have hsd := symmDiff_insert_erase hiA hjA
            have hmax_eq : (symmDiff A (insert j (A.erase i))).max'
                (Finset.symmDiff_nonempty.mpr hne) = i := by
              simpa [hsd] using max'_pair_eq_left hlt
            rw [hmax_eq]
            exact hiA
          have hlt_prod := hsep A (insert j (A.erase i)) hcard hne hmax
          linarith
    -- Step 2b: `M r 0 = -1`.
    have hMr0 : M r 0 = -1 := by
      have heval0 : evalFrame M r 0 = 1 + M r 0 := by
        rw [evalFrame_zero]
        have hpair : ({i, (0 : Fin (m + 1))} : Finset (Fin (m + 1))) ⊆ Finset.univ :=
          Finset.subset_univ _
        rw [← Finset.sum_subset hpair]
        · rw [Finset.sum_pair hi_ne_zero, hM.pivot_one r]
        · intro j _ hj_not
          simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hj_not
          exact hvanish j hj_not.2 hj_not.1
      by_contra hne_neg1
      have heval_ne : evalFrame M r 0 ≠ 0 := by
        rw [heval0]
        intro hsum
        apply hne_neg1
        exact eq_neg_of_add_eq_zero_right hsum
      have hB : IsFrameNormalBasis M (insert 0 (A.erase i)) :=
        isFrameNormalBasis_swap hM h0 r h0 heval_ne
      have hle := htrans _ hB
      have hne : A ≠ insert 0 (A.erase i) := ne_insert_erase h0
      have hcard : A.card = (insert 0 (A.erase i)).card :=
        (card_insert_erase hiA h0).symm
      have hmax : (symmDiff A (insert 0 (A.erase i))).max'
          (Finset.symmDiff_nonempty.mpr hne) ∈ A := by
        have hsd := symmDiff_insert_erase hiA h0
        have hmax_eq : (symmDiff A (insert 0 (A.erase i))).max'
            (Finset.symmDiff_nonempty.mpr hne) = i := by
          simp [hsd]
        rw [hmax_eq]
        exact hiA
      have hlt_prod := hsep A (insert 0 (A.erase i)) hcard hne hmax
      linarith
    -- Combine Steps 2a and 2b.
    ext j
    simp only [Pi.sub_apply, Pi.single_apply]
    by_cases hj0 : j = 0
    · subst hj0
      have : (0 : Fin (m + 1)) ≠ i := Ne.symm hi_ne_zero
      simp [this, hMr0]
    · by_cases hji : j = i
      · subst hji
        simp only [hj0, ↓reduceIte, sub_zero]
        exact hM.pivot_one r
      · simp [hj0, hji, hvanish j hj0 hji]

end MainDichotomy

end EllipticLog.NormalBasis
