import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.LinearAlgebra.Matrix.Block
import Mathlib.LinearAlgebra.Dimension.Finrank
import Mathlib.Tactic

/-!
# Triangular Jet Automorphisms and Nonzero Minor Extraction (Section 5.1 & 6.1)

Formalizes the linear-algebraic core of Proposition 5.1 and Lemma 6.1:
1. `det_block_lowerTriangular_const_diag`: if `T` is a block-diagonal matrix over `Λ × I`
   whose `λ`-th block is lower-triangular with constant diagonal `c λ`, then
   `det (T * A) = (∏ λ, (c λ) ^ |I|) * det A`.
2. `exists_nonzero_minor_of_surjective`: if a linear map `ev : V →ₗ[K] (Fin M → K)` is
   surjective and a family `basis : ι → V` spans `V`, then there exist `M` indices
   `col : Fin M → ι` such that the `M × M` evaluation matrix `M_{i, j} = ev (basis (col j)) i`
   has nonzero determinant `det ≠ 0` (Proposition 5.1 minor extraction!).
-/

namespace EllipticLog.MatrixTransport

open Matrix

/-- If `L : Matrix (Fin n) (Fin n) K` is lower-triangular (`∀ i j, i < j → L i j = 0`)
    with constant diagonal `c`, then `L.det = c ^ n`. -/
theorem det_lowerTriangular_const_diag {K : Type*} [CommRing K] {n : ℕ}
    (L : Matrix (Fin n) (Fin n) K) (c : K)
    (hlow : ∀ i j : Fin n, i < j → L i j = 0)
    (hdiag : ∀ i : Fin n, L i i = c) :
    L.det = c ^ n := by
  have htri : L.IsLowerTriangular := fun i j hij => hlow i j hij
  rw [Matrix.det_of_isLowerTriangular L htri]
  simp [hdiag]

/-- Block-diagonal product of lower-triangular matrices with constant diagonal `c λ`:
    multiplying a matrix `A` indexed by `Λ × Fin J` on the left by `T` multiplies `det A`
    by `∏ λ : Λ, (c λ) ^ J`. -/
theorem det_blockDiag_lowerTriangular_mul {K : Type*} [CommRing K]
    {Λ : Type*} [Fintype Λ] [DecidableEq Λ] {J : ℕ}
    (T : Λ → Matrix (Fin J) (Fin J) K) (c : Λ → K)
    (hlow : ∀ l : Λ, ∀ i j : Fin J, i < j → T l i j = 0)
    (hdiag : ∀ l : Λ, ∀ i : Fin J, T l i i = c l)
    (A : Matrix (Λ × Fin J) (Λ × Fin J) K) :
    let B : Matrix (Λ × Fin J) (Λ × Fin J) K :=
      Matrix.of fun p q => if p.1 = q.1 then T p.1 p.2 q.2 else 0
    (B * A).det = (∏ l : Λ, (c l) ^ J) * A.det := by
  intro B
  rw [Matrix.det_mul]
  congr 1
  have hB : B = (Matrix.blockDiagonal T).submatrix (Equiv.prodComm Λ (Fin J)) (Equiv.prodComm Λ (Fin J)) := by
    ext ⟨l₁, i₁⟩ ⟨l₂, i₂⟩
    simp [B, Matrix.blockDiagonal_apply]
  rw [hB, Matrix.det_submatrix_equiv_self, Matrix.det_blockDiagonal]
  refine Finset.prod_congr rfl fun l _ => ?_
  exact det_lowerTriangular_const_diag (T l) (c l) (hlow l) (hdiag l)

/-- Proposition 5.1 minor extraction: if `ev : V →ₗ[K] (Fin M → K)` is surjective and
    `v : ι → V` spans `V`, then there exist `M` columns `col : Fin M → ι` such that the
    `M × M` matrix `A i j = ev (v (col j)) i` has nonzero determinant (`A.det ≠ 0`). -/
theorem exists_nonzero_minor_of_surjective {K : Type*} [Field K]
    {V : Type*} [AddCommGroup V] [Module K V]
    {ι : Type*} {M : ℕ}
    (ev : V →ₗ[K] (Fin M → K)) (hsurj : Function.Surjective ev)
    (v : ι → V) (hspan : Submodule.span K (Set.range v) = ⊤) :
    ∃ col : Fin M → ι,
      (Matrix.of (fun i j : Fin M => ev (v (col j)) i)).det ≠ 0 := by
  -- The image `Set.range (ev ∘ v)` spans `Fin M → K`.
  have hspan_im : Submodule.span K (Set.range (ev ∘ v)) = ⊤ := by
    have h1 : Set.range (ev ∘ v) = ev '' Set.range v := Set.range_comp ev v
    rw [h1, ← Submodule.map_span, hspan, Submodule.map_top, LinearMap.range_eq_top.mpr hsurj]
  -- Extract a basis of `Fin M → K` from `Set.range (ev ∘ v)`!
  obtain ⟨s, hs_sub, hs_basis⟩ :=
    exists_linearIndependent K (Set.range (ev ∘ v))
  -- Wait: `exists_linearIndependent` gives a maximal linearly independent subset `s ⊆ Set.range (ev ∘ v)`
  -- whose span equals `span (Set.range (ev ∘ v)) = ⊤`!
  have hs_span : Submodule.span K s = ⊤ := hs_basis.1.trans hspan_im
  let b : Module.Basis s K (Fin M → K) := Module.Basis.mk hs_basis.2 (by rw [Subtype.range_val, hs_span])
  have : Fintype s := by
    have hfin : Finite s := Module.Finite.finite_basis b
    exact Fintype.ofFinite s
  have hcard : Fintype.card s = M := by
    have h1 := Module.finrank_eq_card_basis b
    have h2 : Module.finrank K (Fin M → K) = M := Module.finrank_fin_fun K
    omega
  let e : Fin M ≃ s := (Fintype.equivFinOfCardEq hcard).symm
  -- For each `j : Fin M`, `(e j).val ∈ s ⊆ Set.range (ev ∘ v)`, so pick `col j : ι` with `ev (v (col j)) = (e j).val`.
  have hpick : ∀ j : Fin M, ∃ idx : ι, ev (v idx) = (e j).val := fun j => hs_sub (e j).property
  choose col hcol using hpick
  refine ⟨col, ?_⟩
  -- The columns of `A = Matrix.of (fun i j => ev (v (col j)) i)` are `(e j).val`, which are linearly independent!
  have hli_cols : LinearIndependent K (fun j : Fin M => fun i : Fin M => ev (v (col j)) i) := by
    have heq : (fun j : Fin M => fun i : Fin M => ev (v (col j)) i) = (fun j : Fin M => (e j).val) := by
      ext j i
      exact congrFun (hcol j) i
    rw [heq]
    exact hs_basis.2.comp e e.injective
  have hli_rows : LinearIndependent K (Matrix.of (fun i j : Fin M => ev (v (col j)) i))ᵀ := hli_cols
  have hdet_t : (Matrix.of (fun i j : Fin M => ev (v (col j)) i))ᵀ.det ≠ 0 := by
    have h := Matrix.linearIndependent_row_iff_isUnit.mp hli_rows
    exact ((Matrix.isUnit_iff_isUnit_det _).mp h).ne_zero
  rwa [Matrix.det_transpose] at hdet_t

end EllipticLog.MatrixTransport
