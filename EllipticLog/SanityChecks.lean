import ChallengeDefs
import EllipticLog.WeierstrassPeriodScaling
import EllipticLog.FormalGroupAnalytic
import Mathlib.FieldTheory.IntermediateField.Adjoin.Basic
import Mathlib.Tactic

/-!
# Concrete Sanity Checks and Irrationality Exponent Properties

This file provides concrete, nontrivial witnesses for the definitions in `ChallengeDefs` and
verifies basic properties of `irrationalityExponent`:

1. **Mordell curve** `y² = x³ - 2` (`mordellCurve`): verified nonsingular (`Δ = -1728 ≠ 0`,
   `j = 0`), with concrete rational point `mordellPoint = (3, 5)` on `mordellCurve.toAffine.Point`.
2. **Non-CM curve** `y² = x³ - 2x + 4` (`nonCMCurve`): verified nonsingular (`Δ = -6400 ≠ 0`,
   `j = -3456/25`), with concrete rational point `nonCMPoint = (0, 2)` on
   `nonCMCurve.toAffine.Point`.
3. **Irrationality exponent well-behavedness** (`irrationalityExponent_le_of_eventually_gt`):
   if for every `ν > μ₀` there exists `Q ≥ 1` such that `q ^ (-ν) < |u - p / q|` for all
   `p, q : ℤ` with `Q ≤ q`, then `Irrational u` and `irrationalityExponent u ≤ ENNReal.ofReal μ₀`.
-/

open scoped Topology

namespace EllipticLog

/-! ### 1. Mordell curve `y² = x³ - 2` and rational point `(3, 5)` -/

/-- The Mordell elliptic curve `E : y² = x³ - 2` over `ℚ`. -/
def mordellCurve : WeierstrassCurve ℚ := ⟨0, 0, 0, 0, -2⟩

theorem mordellCurve_Δ : mordellCurve.Δ = -1728 := by
  unfold mordellCurve
  simp [WeierstrassCurve.Δ, WeierstrassCurve.b₂, WeierstrassCurve.b₄,
    WeierstrassCurve.b₆, WeierstrassCurve.b₈]
  norm_num

instance mordellCurve_isElliptic : mordellCurve.IsElliptic := by
  refine ⟨Units.mk0 mordellCurve.Δ ?_, rfl⟩
  rw [mordellCurve_Δ]
  norm_num

theorem mordellCurve_j : mordellCurve.j = 0 := by
  rw [WeierstrassCurve.j]
  have hc4 : mordellCurve.c₄ = 0 := by
    unfold mordellCurve
    simp [WeierstrassCurve.c₄, WeierstrassCurve.b₂, WeierstrassCurve.b₄]
  simp [hc4]

theorem mordellPoint_nonsingular :
    mordellCurve.toAffine.Nonsingular (3 : ℚ) (5 : ℚ) := by
  rw [WeierstrassCurve.Affine.nonsingular_iff]
  refine ⟨?_, Or.inr ?_⟩
  · simp [WeierstrassCurve.Affine.equation_iff, mordellCurve]
    norm_num
  · simp [mordellCurve]
    norm_num

/-- The rational point `P = (3, 5)` on the Mordell curve `y² = x³ - 2`. -/
def mordellPoint : mordellCurve.toAffine.Point :=
  WeierstrassCurve.Affine.Point.some (3 : ℚ) (5 : ℚ) mordellPoint_nonsingular

theorem mordellPoint_toComplex :
    pointToComplex (Rat.castHom ℂ) mordellPoint = some ((3 : ℂ), (5 : ℂ)) := by
  simp [pointToComplex, mordellPoint]

/-! ### 2. Non-CM curve `y² = x³ - 2x + 4` and rational point `(0, 2)` -/

/-- The non-CM elliptic curve `E : y² = x³ - 2x + 4` over `ℚ` (Section 7 example). -/
def nonCMCurve : WeierstrassCurve ℚ := ⟨0, 0, 0, -2, 4⟩

theorem nonCMCurve_Δ : nonCMCurve.Δ = -6400 := by
  unfold nonCMCurve
  simp [WeierstrassCurve.Δ, WeierstrassCurve.b₂, WeierstrassCurve.b₄,
    WeierstrassCurve.b₆, WeierstrassCurve.b₈]
  norm_num

instance nonCMCurve_isElliptic : nonCMCurve.IsElliptic := by
  refine ⟨Units.mk0 nonCMCurve.Δ ?_, rfl⟩
  rw [nonCMCurve_Δ]
  norm_num

theorem nonCMCurve_j : nonCMCurve.j = -3456 / 25 := by
  rw [WeierstrassCurve.j]
  have hc4 : nonCMCurve.c₄ = 96 := by
    unfold nonCMCurve
    simp [WeierstrassCurve.c₄, WeierstrassCurve.b₂, WeierstrassCurve.b₄]
    norm_num
  have hΔ' : ((nonCMCurve.Δ' : ℚˣ) : ℚ) = -6400 := by
    rw [WeierstrassCurve.coe_Δ', nonCMCurve_Δ]
  have hinv : ((nonCMCurve.Δ'⁻¹ : ℚˣ) : ℚ) = (-6400 : ℚ)⁻¹ := by
    rw [Units.val_inv_eq_inv_val, hΔ']
  rw [hc4, hinv]
  norm_num

theorem nonCMPoint_nonsingular :
    nonCMCurve.toAffine.Nonsingular (0 : ℚ) (2 : ℚ) := by
  rw [WeierstrassCurve.Affine.nonsingular_iff]
  refine ⟨?_, Or.inr ?_⟩
  · simp [WeierstrassCurve.Affine.equation_iff, nonCMCurve]
    norm_num
  · simp [nonCMCurve]
    norm_num

/-- The rational point `P = (0, 2)` on the non-CM curve `y² = x³ - 2x + 4`. -/
def nonCMPoint : nonCMCurve.toAffine.Point :=
  WeierstrassCurve.Affine.Point.some (0 : ℚ) (2 : ℚ) nonCMPoint_nonsingular

theorem nonCMPoint_toComplex :
    pointToComplex (Rat.castHom ℂ) nonCMPoint = some ((0 : ℂ), (2 : ℂ)) := by
  simp [pointToComplex, nonCMPoint]

/-! ### 3. Well-behavedness of `irrationalityExponent` -/

/-- If for every `ν > μ₀` there is `Q ≥ 1` such that `q ^ (-ν) < |u - p / q|` for all integers
`p, q` with `Q ≤ q`, then `u` is irrational and `irrationalityExponent u ≤ ENNReal.ofReal μ₀`. -/
theorem irrationalityExponent_le_of_eventually_gt (u μ₀ : ℝ)
    (h : ∀ ν : ℝ, μ₀ < ν →
      ∃ Q : ℝ, 1 ≤ Q ∧ ∀ p q : ℤ, Q ≤ (q : ℝ) →
        ((q : ℝ)) ^ (-ν) < |u - (p : ℝ) / (q : ℝ)|) :
    Irrational u ∧ irrationalityExponent u ≤ ENNReal.ofReal μ₀ := by
  constructor
  · -- Part 1: Irrational u
    rw [irrational_iff_ne_rational]
    intro a b hb hu
    obtain ⟨Q, hQ1, hQ⟩ := h (max μ₀ 0 + 1) (by linarith [le_max_left μ₀ 0])
    let k : ℕ := Nat.ceil Q + 1
    have hk_pos : (0 : ℝ) < (k : ℝ) := by positivity
    have hQ_le_k : Q ≤ (k : ℝ) := by
      have h1 : Q ≤ (Nat.ceil Q : ℝ) := Nat.le_ceil Q
      have h2 : (Nat.ceil Q : ℝ) ≤ (k : ℝ) := by
        simp only [k, Nat.cast_add, Nat.cast_one]
        linarith
      linarith
    let s : ℤ := if 0 < b then 1 else -1
    have hs_ne : (s : ℝ) ≠ 0 := by
      dsimp only [s]
      split_ifs <;> norm_num
    have hsb_pos : (1 : ℝ) ≤ ((s * b : ℤ) : ℝ) := by
      have hsb_int : 1 ≤ s * b := by
        dsimp only [s]
        split_ifs with hpos <;> omega
      exact_mod_cast hsb_int
    let p : ℤ := (k : ℤ) * (s * a)
    let q : ℤ := (k : ℤ) * (s * b)
    have hQ_le_q : Q ≤ (q : ℝ) := by
      have hq_eq : (q : ℝ) = (k : ℝ) * ((s * b : ℤ) : ℝ) := by
        simp [q]
      rw [hq_eq]
      nlinarith
    have hq_pos : (0 : ℝ) < (q : ℝ) := lt_of_lt_of_le (by linarith) hQ_le_q
    have hpq_eq : (p : ℝ) / (q : ℝ) = (a : ℝ) / (b : ℝ) := by
      have hk_ne : (k : ℝ) ≠ 0 := ne_of_gt hk_pos
      have hb_ne : (b : ℝ) ≠ 0 := Int.cast_ne_zero.mpr hb
      simp only [p, q, Int.cast_mul, Int.cast_natCast]
      field_simp
    have hlt := hQ p q hQ_le_q
    rw [hpq_eq, ← hu, sub_self, abs_zero] at hlt
    have hrpow_pos : (0 : ℝ) < ((q : ℝ)) ^ (-(max μ₀ 0 + 1)) := Real.rpow_pos_of_pos hq_pos _
    linarith
  · -- Part 2: irrationalityExponent u ≤ ENNReal.ofReal μ₀
    unfold irrationalityExponent
    refine sSup_le ?_
    rintro x ⟨ν, hν, rfl⟩
    refine ENNReal.ofReal_le_ofReal ?_
    by_contra hlt
    push Not at hlt
    obtain ⟨hν_pos, hinf⟩ := hν
    obtain ⟨Q, hQ1, hQ⟩ := h ν hlt
    let N : ℕ := Nat.ceil Q + 1
    let M : ℤ := Int.ceil ((|u| + 1) * (N : ℝ)) + 1
    have hsub :
        {pq : ℤ × ℕ | 1 ≤ pq.2 ∧
          0 < |u - (pq.1 : ℝ) / (pq.2 : ℝ)| ∧
          |u - (pq.1 : ℝ) / (pq.2 : ℝ)| < ((pq.2 : ℝ)) ^ (-ν)} ⊆
        ((Finset.Icc (-M) M ×ˢ Finset.range N : Finset (ℤ × ℕ)) : Set (ℤ × ℕ)) := by
      rintro ⟨p, q⟩ ⟨hq1, _, hlt_pq⟩
      simp only [Finset.coe_product, Set.mem_prod, Finset.mem_coe, Finset.mem_Icc,
        Finset.mem_range]
      have hq_lt_Q : (q : ℝ) < Q := by
        by_contra hge
        push Not at hge
        have hgt := hQ p (q : ℤ) (by exact_mod_cast hge)
        simp only [Int.cast_natCast] at hgt
        linarith
      have hq_lt_N : q < N := by
        have h1 : (q : ℝ) < (Nat.ceil Q : ℝ) + 1 := by
          linarith [Nat.le_ceil Q]
        exact_mod_cast h1
      have hq_pos : (0 : ℝ) < (q : ℝ) := by exact_mod_cast (Nat.lt_of_lt_of_le Nat.zero_lt_one hq1)
      have hq_ge1 : (1 : ℝ) ≤ (q : ℝ) := by exact_mod_cast hq1
      have hrpow_le1 : ((q : ℝ)) ^ (-ν) ≤ 1 := by
        calc ((q : ℝ)) ^ (-ν) ≤ ((q : ℝ)) ^ (0 : ℝ) :=
              Real.rpow_le_rpow_of_exponent_le hq_ge1 (by linarith)
          _ = 1 := Real.rpow_zero _
      have habs_lt1 : |u - (p : ℝ) / (q : ℝ)| < 1 := lt_of_lt_of_le hlt_pq hrpow_le1
      have hpq_le : |(p : ℝ) / (q : ℝ)| ≤ |u| + 1 := by
        have htri : |(p : ℝ) / (q : ℝ)| ≤ |u| + |u - (p : ℝ) / (q : ℝ)| := by
          have := abs_sub_le ((p : ℝ) / (q : ℝ)) u 0
          rw [sub_zero, sub_zero, abs_sub_comm] at this
          linarith
        linarith
      have hp_le : |(p : ℝ)| ≤ (|u| + 1) * (N : ℝ) := by
        rw [abs_div, abs_of_pos hq_pos, div_le_iff₀ hq_pos] at hpq_le
        have hq_le_N : (q : ℝ) ≤ (N : ℝ) := by exact_mod_cast (le_of_lt hq_lt_N)
        have hu1_nn : (0 : ℝ) ≤ |u| + 1 := by positivity
        nlinarith
      have hp_le_M : |(p : ℝ)| ≤ (M : ℝ) := by
        have hceil : (|u| + 1) * (N : ℝ) ≤ (Int.ceil ((|u| + 1) * (N : ℝ)) : ℝ) := Int.le_ceil _
        have hM : (M : ℝ) = (Int.ceil ((|u| + 1) * (N : ℝ)) : ℝ) + 1 := by
          simp [M]
        linarith
      rw [abs_le] at hp_le_M
      refine ⟨⟨?_, ?_⟩, hq_lt_N⟩
      · exact_mod_cast hp_le_M.1
      · exact_mod_cast hp_le_M.2
    exact hinf ((Finset.finite_toSet _).subset hsub)


/-! ### 4. Concrete non-vacuity witnesses for `IsImaginaryQuadraticField`, `HasCMBy`, and `IsEllipticLog` -/

/-- The Gaussian subfield `ℚ(i) ⊆ ℂ` as a `Subfield ℂ`. -/
noncomputable def gaussianSubfield : Subfield ℂ :=
  (IntermediateField.adjoin ℚ ({Complex.I} : Set ℂ)).toSubfield

lemma I_mem_gaussianSubfield : Complex.I ∈ gaussianSubfield :=
  IntermediateField.subset_adjoin ℚ ({Complex.I} : Set ℂ) (Set.mem_singleton _)

/-- `ℚ(i) ⊆ ℂ` satisfies `IsImaginaryQuadraticField`. -/
theorem gaussianSubfield_isImaginaryQuadratic :
    IsImaginaryQuadraticField gaussianSubfield := by
  have hI_mem : Complex.I ∈ gaussianSubfield := I_mem_gaussianSubfield
  have hval_smul : ∀ (q : ℚ) (z : gaussianSubfield),
      ((q • z : gaussianSubfield) : ℂ) = (q : ℂ) * (z : ℂ) := fun q z => by
    simp [Algebra.smul_def]
  have hli : LinearIndependent ℚ ![ (1 : gaussianSubfield), ⟨Complex.I, hI_mem⟩ ] := by
    rw [Fintype.linearIndependent_iff]
    intro g hg
    rw [Fin.sum_univ_two] at hg
    have hval := congrArg Subtype.val hg
    simp only [Subfield.coe_add, AddSubmonoid.coe_add, ZeroMemClass.coe_zero, Fin.isValue,
      Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.head_cons] at hval
    rw [hval_smul, hval_smul, Subfield.coe_one, mul_one] at hval
    have him := congrArg Complex.im hval
    simp only [Complex.add_im, Complex.mul_im, Complex.ratCast_im, Complex.ratCast_re,
      Complex.I_re, Complex.I_im, mul_one, mul_zero, zero_mul, add_zero, zero_add,
      Complex.zero_im] at him
    have hg1 : g 1 = 0 := by exact_mod_cast him
    rw [hg1, Rat.cast_zero, zero_mul, add_zero] at hval
    have hg0 : g 0 = 0 := by exact_mod_cast hval
    intro i; fin_cases i <;> assumption
  have hspan : Submodule.span ℚ (Set.range ![ (1 : gaussianSubfield), ⟨Complex.I, hI_mem⟩ ]) = ⊤ := by
    rw [eq_top_iff]
    intro x _
    have hx_adjoin : (x : ℂ) ∈ IntermediateField.adjoin ℚ ({Complex.I} : Set ℂ) := x.2
    -- Every element of `ℚ(i)` is of the form `a + b * i` with `a, b : ℚ`.
    let S : IntermediateField ℚ ℂ :=
      { carrier := { z : ℂ | ∃ a b : ℚ, z = (a : ℂ) + (b : ℂ) * Complex.I }
        add_mem' := by
          rintro _ _ ⟨a₁, b₁, rfl⟩ ⟨a₂, b₂, rfl⟩
          exact ⟨a₁ + a₂, b₁ + b₂, by push_cast; ring⟩
        zero_mem' := ⟨0, 0, by simp⟩
        mul_mem' := by
          rintro _ _ ⟨a₁, b₁, rfl⟩ ⟨a₂, b₂, rfl⟩
          refine ⟨a₁ * a₂ - b₁ * b₂, a₁ * b₂ + b₁ * a₂, ?_⟩
          push_cast
          linear_combination (b₁ : ℂ) * (b₂ : ℂ) * Complex.I_sq
        one_mem' := ⟨1, 0, by simp⟩
        inv_mem' := by
          rintro z ⟨a, b, rfl⟩
          by_cases h0 : (a : ℂ) + (b : ℂ) * Complex.I = 0
          · rw [h0, inv_zero]; exact ⟨0, 0, by simp⟩
          · have hden_ne : (a ^ 2 + b ^ 2 : ℚ) ≠ 0 := by
              intro hd
              have h1 : (a : ℝ) ^ 2 + (b : ℝ) ^ 2 = 0 := by exact_mod_cast hd
              have ha0 : (a : ℝ) = 0 := by nlinarith
              have hb0 : (b : ℝ) = 0 := by nlinarith
              have ha' : a = 0 := by exact_mod_cast ha0
              have hb' : b = 0 := by exact_mod_cast hb0
              exact h0 (by simp [ha', hb'])
            refine ⟨a / (a ^ 2 + b ^ 2), -b / (a ^ 2 + b ^ 2), ?_⟩
            have hden_c : (a : ℂ) ^ 2 + (b : ℂ) ^ 2 ≠ 0 := by exact_mod_cast hden_ne
            rw [inv_eq_iff_eq_inv]
            symm
            rw [inv_eq_of_mul_eq_one_right]
            push_cast
            field_simp [hden_c]
            linear_combination -(b : ℂ) ^ 2 * Complex.I_sq
        algebraMap_mem' := fun q => ⟨q, 0, by simp⟩ }
    have hle : IntermediateField.adjoin ℚ ({Complex.I} : Set ℂ) ≤ S := by
      rw [IntermediateField.adjoin_le_iff]
      intro z hz
      rw [Set.mem_singleton_iff.mp hz]
      exact ⟨0, 1, by simp⟩
    obtain ⟨a, b, hab⟩ := hle hx_adjoin
    rw [Submodule.mem_span_range_iff_exists_fun]
    refine ⟨![a, b], ?_⟩
    rw [Fin.sum_univ_two]
    apply Subtype.ext
    simp only [Subfield.coe_add, AddSubmonoid.coe_add, Fin.isValue, Matrix.cons_val_zero,
      Matrix.cons_val_one, Matrix.head_cons]
    rw [hval_smul, hval_smul, Subfield.coe_one, mul_one, hab]
  refine ⟨?_, ⟨Complex.I, hI_mem, by simp⟩⟩
  have hcard := Module.finrank_eq_card_basis (Module.Basis.mk hli hspan.ge)
  simpa using hcard

/-- The congruent-number CM elliptic curve `E : y² = x³ - x` over `ℚ` (`j = 1728`). -/
def congruentCurve : WeierstrassCurve ℚ := ⟨0, 0, 0, -1, 0⟩

theorem congruentCurve_Δ : congruentCurve.Δ = 64 := by
  unfold congruentCurve
  simp [WeierstrassCurve.Δ, WeierstrassCurve.b₂, WeierstrassCurve.b₄,
    WeierstrassCurve.b₆, WeierstrassCurve.b₈]
  norm_num

instance congruentCurve_isElliptic : congruentCurve.IsElliptic :=
  ⟨by rw [congruentCurve_Δ]; norm_num⟩

theorem congruentCurve_c₄ : congruentCurve.c₄ = 48 := by
  unfold congruentCurve
  simp [WeierstrassCurve.c₄, WeierstrassCurve.b₂, WeierstrassCurve.b₄]
  norm_num

theorem congruentCurve_c₆ : congruentCurve.c₆ = 0 := by
  unfold congruentCurve
  simp [WeierstrassCurve.c₆, WeierstrassCurve.b₂, WeierstrassCurve.b₄, WeierstrassCurve.b₆]

/-- If two period pairs `L₁, L₂` have the same short Weierstrass invariants `g₂ = -4 A` and
`g₃ = -4 B` (`A, B ∈ ℤ`), then they generate the exact same period lattice. -/
private lemma lattice_eq_of_g₂_g₃_eq (A B : ℤ) (L₁ L₂ : PeriodPair)
    (hg₂₁ : L₁.g₂ = -4 * (A : ℂ)) (hg₃₁ : L₁.g₃ = -4 * (B : ℂ))
    (hg₂₂ : L₂.g₂ = -4 * (A : ℂ)) (hg₃₂ : L₂.g₃ = -4 * (B : ℂ)) :
    L₁.lattice = L₂.lattice := by
  obtain ⟨r₁, hr₁_pos, hr₁_le, hbr₁⟩ := FormalGroupAnalytic.uniformization_bridge A B L₁ hg₂₁ hg₃₁
  obtain ⟨r₂, hr₂_pos, hr₂_le, hbr₂⟩ := FormalGroupAnalytic.uniformization_bridge A B L₂ hg₂₂ hg₃₂
  let r := min r₁ r₂
  have hr_pos : 0 < r := lt_min hr₁_pos hr₂_pos
  have hr_le : r ≤ FormalGroupAnalytic.rE A B := le_trans (min_le_left _ _) hr₁_le
  -- `ellFun A B` is locally open at `0` (derivative `1` at `0`), so `℘_{L₁} = ℘_{L₂}` on a
  -- punctured neighborhood of `0`, and by analytic continuation on `ℂ \ (L₁.lattice ∪ L₂.lattice)`.
  have hU_open : IsOpen ((L₁.lattice ∪ L₂.lattice : Set ℂ)ᶜ) :=
    (L₁.isClosed_lattice.union L₂.isClosed_lattice).isOpen_compl
  have hU_conn : IsPreconnected ((L₁.lattice ∪ L₂.lattice : Set ℂ)ᶜ) := by
    have hct : (L₁.lattice ∪ L₂.lattice : Set ℂ).Countable := by
      refine Set.Countable.union ?_ ?_
      · exact (Set.countable_range fun p : ℤ × ℤ => (p.1 : ℂ) * L₁.ω₁ + (p.2 : ℂ) * L₁.ω₂).mono
          (fun x hx => by obtain ⟨m, n, rfl⟩ := PeriodPair.mem_lattice.mp hx; exact ⟨(m, n), rfl⟩)
      · exact (Set.countable_range fun p : ℤ × ℤ => (p.1 : ℂ) * L₂.ω₁ + (p.2 : ℂ) * L₂.ω₂).mono
          (fun x hx => by obtain ⟨m, n, rfl⟩ := PeriodPair.mem_lattice.mp hx; exact ⟨(m, n), rfl⟩)
    exact (hct.isConnected_compl_of_one_lt_rank (by simp [Complex.finrank_real_complex])).isPreconnected
  have hA₁ : AnalyticOnNhd ℂ L₁.weierstrassP ((L₁.lattice ∪ L₂.lattice : Set ℂ)ᶜ) :=
    fun z hz => L₁.analyticOnNhd_weierstrassP z (fun h => hz (Or.inl h))
  have hA₂ : AnalyticOnNhd ℂ L₂.weierstrassP ((L₁.lattice ∪ L₂.lattice : Set ℂ)ᶜ) :=
    fun z hz => L₂.analyticOnNhd_weierstrassP z (fun h => hz (Or.inr h))
  have hd_ell : HasDerivAt (FormalGroupAnalytic.ellFun A B) 1 0 := by
    have h0 : (0 : ℂ) ∈ Metric.ball (0 : ℂ) (FormalGroupAnalytic.rE A B) :=
      Metric.mem_ball_self (FormalGroupAnalytic.rE_pos A B)
    have h := FormalGroupAnalytic.hasDerivAt_ellFun A B h0
    simpa [FormalGroupAnalytic.omegaFun_zero] using h
  have hcont_ell : ContinuousAt (FormalGroupAnalytic.ellFun A B) 0 := hd_ell.continuousAt
  have hell0 : FormalGroupAnalytic.ellFun A B 0 = 0 := FormalGroupAnalytic.ellFun_zero A B
  -- Pick a small `z₀` with `0 < ‖z₀‖ < r` where `ellFun A B` is non-constant near `z₀`
  -- and `ellFun A B z₀ ∈ U`, giving a sequence of agreement points accumulating at `w₀`.
  have hfreq : ∃ᶠ z in nhdsWithin (0 : ℂ) {0}ᶜ,
      FormalGroupAnalytic.ellFun A B z ≠ 0 := by
    have hne : ∀ᶠ z in nhdsWithin (0 : ℂ) {0}ᶜ, FormalGroupAnalytic.ellFun A B z ≠ 0 := by
      have hball : ∀ᶠ z in nhdsWithin (0 : ℂ) {0}ᶜ, 0 < ‖z‖ ∧ ‖z‖ < r := by
        filter_upwards [self_mem_nhdsWithin, nhdsWithin_le_nhds (Metric.ball_mem_nhds 0 hr_pos)]
          with z hz1 hz2
        exact ⟨norm_pos_iff.mpr hz1, by simpa [Metric.mem_ball] using hz2⟩
      filter_upwards [hball] with z ⟨hz1, hz2⟩
      intro hzero
      have hnot := (hbr₁ z hz1 (lt_of_lt_of_le hz2 (min_le_left _ _))).1
      rw [hzero] at hnot
      exact hnot L₁.lattice.zero_mem
    exact hne.frequently
  -- Pick a concrete small `z₁` with `0 < ‖z₁‖ < r / 2` and `w₁ = ellFun A B z₁ ∈ U`.
  let z₁ : ℂ := (r / 4 : ℝ)
  have hz₁_pos : 0 < ‖z₁‖ := by simp [z₁, abs_of_pos (by positivity : (0 : ℝ) < r / 4)]; positivity
  have hz₁_lt : ‖z₁‖ < r := by
    simp only [z₁, Complex.norm_real, Real.norm_eq_abs, abs_of_pos (by positivity : (0 : ℝ) < r / 4)]
    linarith
  let w₁ : ℂ := FormalGroupAnalytic.ellFun A B z₁
  have hw₁_mem : w₁ ∈ ((L₁.lattice ∪ L₂.lattice : Set ℂ)ᶜ) := by
    rintro (h | h)
    · exact (hbr₁ z₁ hz₁_pos (lt_of_lt_of_le hz₁_lt (min_le_left _ _))).1 h
    · exact (hbr₂ z₁ hz₁_pos (lt_of_lt_of_le hz₁_lt (min_le_right _ _))).1 h
  -- `L₁.weierstrassP (ellFun A B z) = L₂.weierstrassP (ellFun A B z)` for all `z` near `z₁`.
  have heq_U : Set.EqOn L₁.weierstrassP L₂.weierstrassP ((L₁.lattice ∪ L₂.lattice : Set ℂ)ᶜ) := by
    apply hA₁.eqOn_of_preconnected_of_frequently_eq hA₂ hU_conn hw₁_mem
    -- Since `ellFun` has derivative `1` at `0`, we work around a point `z_s` near `0` where
    -- `deriv (ellFun A B) z_s ≠ 0`, or even simpler: `ellFun` is non-constant near `z₁`!
    -- Wait: `ellFun` maps a punctured neighborhood of `z₁` to infinitely many points near `w₁`
    -- because `ellFun A B` is analytic on `ball 0 (rE A B)` and non-constant (`deriv = 1` at `0`)!
    have hana_ell : AnalyticOnNhd ℂ (FormalGroupAnalytic.ellFun A B)
        (Metric.ball 0 (FormalGroupAnalytic.rE A B)) :=
      fun z hz => (FormalGroupAnalytic.hasFPowerSeriesOnBall_ellFun A B).analyticAt_of_mem (Metric.mem_eball.mpr (by rw [edist_dist]; exact (ENNReal.ofReal_lt_ofReal_iff (FormalGroupAnalytic.rE_pos A B)).mpr (Metric.mem_ball.mp hz)))
    have hz₁_ball : z₁ ∈ Metric.ball (0 : ℂ) (FormalGroupAnalytic.rE A B) := by
      rw [Metric.mem_ball, dist_zero_right]; exact lt_of_lt_of_le hz₁_lt hr_le
    have hnot_const : ¬ (FormalGroupAnalytic.ellFun A B =ᶠ[𝓝 z₁] fun _ => w₁) := by
      intro hconst
      have hglob : Set.EqOn (FormalGroupAnalytic.ellFun A B) (fun _ => w₁)
          (Metric.ball 0 (FormalGroupAnalytic.rE A B)) :=
        hana_ell.eqOn_of_preconnected_of_eventuallyEq analyticOnNhd_const
          (convex_ball 0 (FormalGroupAnalytic.rE A B)).isPreconnected hz₁_ball hconst
      have hderiv0 : HasDerivAt (FormalGroupAnalytic.ellFun A B) 0 0 := by
        have hconst0 : FormalGroupAnalytic.ellFun A B =ᶠ[𝓝 0] fun _ => w₁ :=
          Filter.eventuallyEq_of_mem (Metric.ball_mem_nhds 0 (FormalGroupAnalytic.rE_pos A B)) hglob
        exact (hasDerivAt_const (0 : ℂ) w₁).congr_of_eventuallyEq hconst0
      exact one_ne_zero (hd_ell.unique hderiv0)
    have hfreq_z : ∃ᶠ z in 𝓝 z₁, FormalGroupAnalytic.ellFun A B z ≠ w₁ := by
      rw [Filter.Frequently]
      exact fun hev => hnot_const (by simpa [Filter.EventuallyEq] using hev)
    have hcont_z₁ : ContinuousAt (FormalGroupAnalytic.ellFun A B) z₁ :=
      (hana_ell z₁ hz₁_ball).continuousAt
    rw [Filter.frequently_iff]
    intro S hS
    rw [mem_nhdsWithin] at hS
    obtain ⟨V, hVopen, hw₁V, hVS⟩ := hS
    have hpre : FormalGroupAnalytic.ellFun A B ⁻¹' V ∈ 𝓝 z₁ :=
      hcont_z₁.preimage_mem_nhds (hVopen.mem_nhds hw₁V)
    have hball_z₁ : { z : ℂ | 0 < ‖z‖ ∧ ‖z‖ < r } ∈ 𝓝 z₁ := by
      have hopen : IsOpen { z : ℂ | 0 < ‖z‖ ∧ ‖z‖ < r } :=
        (isOpen_lt continuous_const continuous_norm).inter
          (isOpen_lt continuous_norm continuous_const)
      exact hopen.mem_nhds ⟨hz₁_pos, hz₁_lt⟩
    have hev_both : ∀ᶠ z in 𝓝 z₁, FormalGroupAnalytic.ellFun A B z ∈ V ∧ 0 < ‖z‖ ∧ ‖z‖ < r :=
      Filter.inter_mem hpre hball_z₁
    obtain ⟨z, hzne, hzV, hz_pos, hz_lt⟩ := (hfreq_z.and_eventually hev_both).exists
    refine ⟨FormalGroupAnalytic.ellFun A B z, hVS ⟨hzV, hzne⟩, ?_⟩
    rw [(hbr₁ z hz_pos (lt_of_lt_of_le hz_lt (min_le_left _ _))).2.1,
      (hbr₂ z hz_pos (lt_of_lt_of_le hz_lt (min_le_right _ _))).2.1]
  -- Deduce `L₁.lattice = L₂.lattice`: any `ω ∈ L₁.lattice \ L₂.lattice` gives a contradiction
  -- because `L₂.weierstrassP` is bounded near `ω` while `‖L₁.weierstrassP z‖ → ∞` as `z → ω`.
  ext ω
  constructor
  · intro hω₁
    by_contra hω₂
    have hcont₂ : ContinuousAt L₂.weierstrassP ω :=
      (L₂.analyticOnNhd_weierstrassP ω hω₂).continuousAt
    obtain ⟨C, hC⟩ := (hcont₂.norm.eventually_le_const (by linarith : ‖L₂.weierstrassP ω‖ < ‖L₂.weierstrassP ω‖ + 1)).exists_mem
    -- Actually, use `Filter.Tendsto` directly: `L₁.weierstrassP (ω + z) = L₁.weierstrassP z`
    -- and `‖L₁.weierstrassP (ellFun A B t)‖ = ‖t / wFun A B t‖ → ∞` as `t → 0`.
    have hlim_inf : Filter.Tendsto (fun z => ‖L₁.weierstrassP (ω + z)‖) (nhdsWithin 0 {0}ᶜ) Filter.atTop := by
      have hper : ∀ z, L₁.weierstrassP (ω + z) = L₁.weierstrassP z := fun z => by
        rw [add_comm]; exact L₁.weierstrassP_add_coe z ⟨ω, hω₁⟩
      simp_rw [hper]
      -- `L₁.weierstrassP z - 1 / z^2` is continuous at `0`, while `‖1 / z^2‖ → ∞` as `z → 0`.
      have hpole : Filter.Tendsto (fun z : ℂ => ‖(z ^ 2)⁻¹‖) (nhdsWithin 0 {0}ᶜ) Filter.atTop := by
        simp_rw [norm_inv, norm_pow]
        have h0 : Filter.Tendsto (fun z : ℂ => ‖z‖ ^ 2) (nhdsWithin 0 {0}ᶜ) (nhdsWithin 0 (Set.Ioi 0)) := by
          refine tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ ?_ ?_
          · have hc : ContinuousAt (fun z : ℂ => ‖z‖ ^ 2) 0 := continuousAt_id.norm.pow 2; simpa using hc.tendsto.mono_left nhdsWithin_le_nhds
          · filter_upwards [self_mem_nhdsWithin] with z hz
            exact pow_pos (norm_pos_iff.mpr hz) 2
        exact tendsto_inv_nhdsGT_zero.comp h0
      have hdiff_cont : ContinuousAt (fun z : ℂ => L₁.weierstrassP z - (z ^ 2)⁻¹) 0 := by
        have h := L₁.analyticOnNhd_weierstrassPExcept 0 0 (by simp)
        exact h.continuousAt.congr (by
          filter_upwards [L₁.compl_lattice_sdiff_singleton_mem_nhds 0] with z _
          have heq' := L₁.weierstrassPExcept_add ⟨0, L₁.lattice.zero_mem⟩ z
          simp only [ZeroMemClass.coe_zero, sub_zero, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true,
            zero_pow, div_zero, one_div] at heq'
          linear_combination heq')
      have hbdd : ∀ᶠ z in nhdsWithin (0 : ℂ) {0}ᶜ,
          ‖L₁.weierstrassP z - (z ^ 2)⁻¹‖ ≤ ‖L₁.weierstrassP 0 - (0 ^ 2 : ℂ)⁻¹‖ + 1 := by
        have := hdiff_cont.norm.eventually (gt_mem_nhds (by linarith :
          ‖L₁.weierstrassP 0 - (0 ^ 2 : ℂ)⁻¹‖ < ‖L₁.weierstrassP 0 - (0 ^ 2 : ℂ)⁻¹‖ + 1))
        filter_upwards [nhdsWithin_le_nhds this] with z hz using hz.le
      rw [Filter.tendsto_atTop] at hpole ⊢
      intro M
      filter_upwards [hpole (M + ‖L₁.weierstrassP 0 - (0 ^ 2 : ℂ)⁻¹‖ + 1), hbdd] with z hz1 hz2
      have htri := norm_sub_norm_le (z ^ 2)⁻¹ (L₁.weierstrassP z)
      rw [norm_sub_rev] at htri
      linarith
    have hlim_bdd : ∀ᶠ z in nhdsWithin (0 : ℂ) {0}ᶜ,
        ‖L₁.weierstrassP (ω + z)‖ ≤ ‖L₂.weierstrassP ω‖ + 1 := by
      have h1 : ∀ᶠ z in nhdsWithin (0 : ℂ) {0}ᶜ, ω + z ∉ L₁.lattice := by
        filter_upwards [nhdsWithin_le_nhds (L₁.compl_lattice_sdiff_singleton_mem_nhds 0),
          self_mem_nhdsWithin] with z hz hne
        intro hmem
        have hz_lat : z ∈ L₁.lattice := by
          have := L₁.lattice.sub_mem hmem hω₁; simpa using this
        exact hz ⟨hz_lat, hne⟩
      have h2 : ∀ᶠ z in nhdsWithin (0 : ℂ) {0}ᶜ, ω + z ∉ L₂.lattice := by
        have hopen : IsOpen (L₂.latticeᶜ : Set ℂ) := L₂.isClosed_lattice.isOpen_compl
        have hmem : (fun z : ℂ => ω + z) ⁻¹' (L₂.latticeᶜ : Set ℂ) ∈ 𝓝 (0 : ℂ) :=
          (continuousAt_const.add continuousAt_id).preimage_mem_nhds
            (hopen.mem_nhds (by simpa using hω₂))
        exact nhdsWithin_le_nhds hmem
      have h3 : ∀ᶠ z in nhdsWithin (0 : ℂ) {0}ᶜ,
          ‖L₂.weierstrassP (ω + z)‖ ≤ ‖L₂.weierstrassP ω‖ + 1 := by
        have hcomp : ContinuousAt (fun z : ℂ => ‖L₂.weierstrassP (ω + z)‖) 0 :=
          (ContinuousAt.comp (f := fun z : ℂ => ω + z) (g := L₂.weierstrassP)
            (by simpa using hcont₂) (continuousAt_const.add continuousAt_id)).norm
        have := hcomp.eventually (gt_mem_nhds (show ‖L₂.weierstrassP (ω + 0)‖ < ‖L₂.weierstrassP ω‖ + 1 by simp))
        filter_upwards [nhdsWithin_le_nhds this] with z hz using hz.le
      filter_upwards [h1, h2, h3] with z hz1 hz2 hz3
      rw [heq_U (by rintro (h | h); exact hz1 h; exact hz2 h)]
      exact hz3
    have hgt := (Filter.tendsto_atTop.mp hlim_inf) (‖L₂.weierstrassP ω‖ + 2)
    obtain ⟨z, hz1, hz2⟩ := (hgt.and hlim_bdd).exists
    linarith
  · intro hω₂
    by_contra hω₁
    have hcont₁ : ContinuousAt L₁.weierstrassP ω :=
      (L₁.analyticOnNhd_weierstrassP ω hω₁).continuousAt
    have hlim_inf : Filter.Tendsto (fun z => ‖L₂.weierstrassP (ω + z)‖) (nhdsWithin 0 {0}ᶜ) Filter.atTop := by
      have hper : ∀ z, L₂.weierstrassP (ω + z) = L₂.weierstrassP z := fun z => by
        rw [add_comm]; exact L₂.weierstrassP_add_coe z ⟨ω, hω₂⟩
      simp_rw [hper]
      have hpole : Filter.Tendsto (fun z : ℂ => ‖(z ^ 2)⁻¹‖) (nhdsWithin 0 {0}ᶜ) Filter.atTop := by
        simp_rw [norm_inv, norm_pow]
        have h0 : Filter.Tendsto (fun z : ℂ => ‖z‖ ^ 2) (nhdsWithin 0 {0}ᶜ) (nhdsWithin 0 (Set.Ioi 0)) := by
          refine tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ ?_ ?_
          · have hc : ContinuousAt (fun z : ℂ => ‖z‖ ^ 2) 0 := continuousAt_id.norm.pow 2; simpa using hc.tendsto.mono_left nhdsWithin_le_nhds
          · filter_upwards [self_mem_nhdsWithin] with z hz
            exact pow_pos (norm_pos_iff.mpr hz) 2
        exact tendsto_inv_nhdsGT_zero.comp h0
      have hdiff_cont : ContinuousAt (fun z : ℂ => L₂.weierstrassP z - (z ^ 2)⁻¹) 0 := by
        have h := L₂.analyticOnNhd_weierstrassPExcept 0 0 (by simp)
        exact h.continuousAt.congr (by
          filter_upwards [L₂.compl_lattice_sdiff_singleton_mem_nhds 0] with z _
          have heq' := L₂.weierstrassPExcept_add ⟨0, L₂.lattice.zero_mem⟩ z
          simp only [ZeroMemClass.coe_zero, sub_zero, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true,
            zero_pow, div_zero, one_div] at heq'
          linear_combination heq')
      have hbdd : ∀ᶠ z in nhdsWithin (0 : ℂ) {0}ᶜ,
          ‖L₂.weierstrassP z - (z ^ 2)⁻¹‖ ≤ ‖L₂.weierstrassP 0 - (0 ^ 2 : ℂ)⁻¹‖ + 1 := by
        have := hdiff_cont.norm.eventually (gt_mem_nhds (by linarith :
          ‖L₂.weierstrassP 0 - (0 ^ 2 : ℂ)⁻¹‖ < ‖L₂.weierstrassP 0 - (0 ^ 2 : ℂ)⁻¹‖ + 1))
        filter_upwards [nhdsWithin_le_nhds this] with z hz using hz.le
      rw [Filter.tendsto_atTop] at hpole ⊢
      intro M
      filter_upwards [hpole (M + ‖L₂.weierstrassP 0 - (0 ^ 2 : ℂ)⁻¹‖ + 1), hbdd] with z hz1 hz2
      have htri := norm_sub_norm_le (z ^ 2)⁻¹ (L₂.weierstrassP z)
      rw [norm_sub_rev] at htri
      linarith
    have hlim_bdd : ∀ᶠ z in nhdsWithin (0 : ℂ) {0}ᶜ,
        ‖L₂.weierstrassP (ω + z)‖ ≤ ‖L₁.weierstrassP ω‖ + 1 := by
      have h1 : ∀ᶠ z in nhdsWithin (0 : ℂ) {0}ᶜ, ω + z ∉ L₂.lattice := by
        filter_upwards [nhdsWithin_le_nhds (L₂.compl_lattice_sdiff_singleton_mem_nhds 0),
          self_mem_nhdsWithin] with z hz hne
        intro hmem
        have hz_lat : z ∈ L₂.lattice := by
          have := L₂.lattice.sub_mem hmem hω₂; simpa using this
        exact hz ⟨hz_lat, hne⟩
      have h2 : ∀ᶠ z in nhdsWithin (0 : ℂ) {0}ᶜ, ω + z ∉ L₁.lattice := by
        have hopen : IsOpen (L₁.latticeᶜ : Set ℂ) := L₁.isClosed_lattice.isOpen_compl
        have hmem : (fun z : ℂ => ω + z) ⁻¹' (L₁.latticeᶜ : Set ℂ) ∈ 𝓝 (0 : ℂ) :=
          (continuousAt_const.add continuousAt_id).preimage_mem_nhds
            (hopen.mem_nhds (by simpa using hω₁))
        exact nhdsWithin_le_nhds hmem
      have h3 : ∀ᶠ z in nhdsWithin (0 : ℂ) {0}ᶜ,
          ‖L₁.weierstrassP (ω + z)‖ ≤ ‖L₁.weierstrassP ω‖ + 1 := by
        have hcomp : ContinuousAt (fun z : ℂ => ‖L₁.weierstrassP (ω + z)‖) 0 :=
          (ContinuousAt.comp (f := fun z : ℂ => ω + z) (g := L₁.weierstrassP)
            (by simpa using hcont₁) (continuousAt_const.add continuousAt_id)).norm
        have := hcomp.eventually (gt_mem_nhds (show ‖L₁.weierstrassP (ω + 0)‖ < ‖L₁.weierstrassP ω‖ + 1 by simp))
        filter_upwards [nhdsWithin_le_nhds this] with z hz using hz.le
      filter_upwards [h1, h2, h3] with z hz1 hz2 hz3
      rw [← heq_U (by rintro (h | h); exact hz2 h; exact hz1 h)]
      exact hz3
    have hgt := (Filter.tendsto_atTop.mp hlim_inf) (‖L₁.weierstrassP ω‖ + 2)
    obtain ⟨z, hz1, hz2⟩ := (hgt.and hlim_bdd).exists
    linarith

/-- Concrete non-vacuity witness for `HasCMBy`: `y² = x³ - x` has complex multiplication by `ℚ(i)`. -/
theorem congruentCurve_hasCMBy_gaussianSubfield :
    HasCMBy congruentCurve gaussianSubfield := by
  refine ⟨gaussianSubfield_isImaginaryQuadratic, fun L hL => ?_⟩
  refine ⟨Complex.I, I_mem_gaussianSubfield, by simp, fun z hz => ?_⟩
  have hg₂ : L.g₂ = -4 * ((-1 : ℤ) : ℂ) := by
    rw [hL.1, congruentCurve_c₄]; norm_num
  have hg₃ : L.g₃ = -4 * ((0 : ℤ) : ℂ) := by
    rw [hL.2, congruentCurve_c₆]; norm_num
  let L' := WeierstrassPeriodScaling.scalePeriodPair L Complex.I Complex.I_ne_zero
  have hg₂' : L'.g₂ = -4 * ((-1 : ℤ) : ℂ) := by
    rw [WeierstrassPeriodScaling.scalePeriodPair_g₂, hg₂]
    rw [Complex.I_pow_four, inv_one, one_mul]
  have hg₃' : L'.g₃ = -4 * ((0 : ℤ) : ℂ) := by
    rw [WeierstrassPeriodScaling.scalePeriodPair_g₃, hg₃]; ring
  have hlat_eq : L'.lattice = L.lattice :=
    lattice_eq_of_g₂_g₃_eq (-1) 0 L' L hg₂' hg₃' hg₂ hg₃
  rw [← hlat_eq, WeierstrassPeriodScaling.mem_scalePeriodPair_lattice]
  rwa [inv_mul_cancel_left₀ Complex.I_ne_zero]

/-- The square period pair `ℤ + ℤi`. -/
noncomputable def squarePeriodPair : PeriodPair where
  ω₁ := 1
  ω₂ := Complex.I
  indep := by
    rw [Fintype.linearIndependent_iff]
    intro g hg
    rw [Fin.sum_univ_two] at hg
    simp only [Fin.isValue, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.head_cons,
      Complex.real_smul, mul_one] at hg
    have hre := congrArg Complex.re hg
    have him := congrArg Complex.im hg
    simp only [Complex.add_re, Complex.ofReal_re, Complex.mul_re, Complex.I_re, Complex.ofReal_im,
      Complex.I_im, mul_zero, mul_one, sub_zero, add_zero, Complex.zero_re,
      Complex.add_im, Complex.mul_im, zero_add, Complex.zero_im] at hre him
    intro i; fin_cases i <;> assumption

lemma squarePeriodPair_g₃_eq_zero : squarePeriodPair.g₃ = 0 := by
  let L' := WeierstrassPeriodScaling.scalePeriodPair squarePeriodPair Complex.I Complex.I_ne_zero
  have hlat : L'.lattice = squarePeriodPair.lattice := by
    ext x
    rw [WeierstrassPeriodScaling.mem_scalePeriodPair_lattice,
      PeriodPair.mem_lattice, PeriodPair.mem_lattice]
    simp only [squarePeriodPair]
    constructor
    · rintro ⟨m, n, h⟩
      refine ⟨-n, m, ?_⟩
      have hx : x = Complex.I * ((m : ℂ) * 1 + (n : ℂ) * Complex.I) := by
        rw [h]; field_simp [Complex.I_ne_zero]
      rw [hx]; push_cast; linear_combination -(n : ℂ) * Complex.I_sq
    · rintro ⟨m, n, h⟩
      refine ⟨n, -m, ?_⟩
      rw [← h]; push_cast
      have hIinv : Complex.I⁻¹ = -Complex.I := by
        rw [inv_eq_iff_eq_inv]; simp [Complex.inv_I]
      rw [hIinv]; linear_combination (n : ℂ) * Complex.I_sq
  have hg₃_same : L'.g₃ = squarePeriodPair.g₃ := by
    simp only [PeriodPair.g₃, PeriodPair.G]
    congr 1
    let e : L'.lattice ≃ squarePeriodPair.lattice :=
      Equiv.subtypeEquivRight (fun x => by rw [hlat])
    exact Equiv.tsum_eq e (fun l : squarePeriodPair.lattice => ((l : ℂ) ^ 6)⁻¹)
  rw [WeierstrassPeriodScaling.scalePeriodPair_g₃] at hg₃_same
  have hI6 : Complex.I ^ 6 = -1 := by
    calc Complex.I ^ 6 = (Complex.I ^ 2) ^ 3 := by ring
      _ = (-1) ^ 3 := by rw [Complex.I_sq]
      _ = -1 := by norm_num
  rw [hI6, inv_neg, inv_one, neg_one_mul] at hg₃_same
  linear_combination -hg₃_same / 2

lemma squarePeriodPair_g₂_ne_zero : squarePeriodPair.g₂ ≠ 0 := by
  intro hg₂_zero
  -- If `g₂ = g₃ = 0`, `uniformization_bridge 0 0` forces `℘(z) = 1 / z^2` on `ℂ \ L`,
  -- contradicting `1`-periodicity at `z = 1/2`.
  have hg₂ : squarePeriodPair.g₂ = -4 * ((0 : ℤ) : ℂ) := by simpa using hg₂_zero
  have hg₃ : squarePeriodPair.g₃ = -4 * ((0 : ℤ) : ℂ) := by
    simpa using squarePeriodPair_g₃_eq_zero
  obtain ⟨r, hr_pos, hr_le, hbr⟩ :=
    FormalGroupAnalytic.uniformization_bridge 0 0 squarePeriodPair hg₂ hg₃
  have hU_conn : IsPreconnected ((squarePeriodPair.lattice : Set ℂ)ᶜ) := by
    have hct : (squarePeriodPair.lattice : Set ℂ).Countable :=
      (Set.countable_range fun p : ℤ × ℤ => (p.1 : ℂ) * squarePeriodPair.ω₁ + (p.2 : ℂ) * squarePeriodPair.ω₂).mono
        (fun x hx => by obtain ⟨m, n, rfl⟩ := PeriodPair.mem_lattice.mp hx; exact ⟨(m, n), rfl⟩)
    exact (hct.isConnected_compl_of_one_lt_rank (by simp [Complex.finrank_real_complex])).isPreconnected
  -- For `A = 0, B = 0`, `wSeries 0 0 = X^3`, `omegaSeries 0 0 = 1`, `ellSeries 0 0 = X`,
  -- hence `wFun 0 0 z = z^3` and `ellFun 0 0 z = z` on `ball 0 (rE 0 0)`.
  have hw0 : ∀ z ∈ Metric.ball (0 : ℂ) (FormalGroupAnalytic.rE 0 0),
      FormalGroupAnalytic.wFun 0 0 z = z ^ 3 := by
    intro z hz
    have h := FormalGroupAnalytic.wFun_eq 0 0 hz
    simpa using h
  have hdom : ∀ z ∈ Metric.ball (0 : ℂ) (FormalGroupAnalytic.rE 0 0),
      FormalGroupAnalytic.omegaFun 0 0 z = 1 := by
    intro z hz
    have h := FormalGroupAnalytic.omegaFun_eq_inv 0 0 hz
    simpa [hw0 z hz] using h
  have hell_id : ∀ z ∈ Metric.ball (0 : ℂ) (FormalGroupAnalytic.rE 0 0),
      FormalGroupAnalytic.ellFun 0 0 z = z := by
    intro z hz
    have hdiff : ∀ w ∈ Metric.ball (0 : ℂ) (FormalGroupAnalytic.rE 0 0),
        HasDerivAt (fun t => FormalGroupAnalytic.ellFun 0 0 t - t) 0 w := fun w hw => by
      have h1 := FormalGroupAnalytic.hasDerivAt_ellFun 0 0 hw
      have h1' : HasDerivAt (FormalGroupAnalytic.ellFun 0 0) 1 w := by
        simpa using h1
      have hsub : HasDerivAt (fun t : ℂ => FormalGroupAnalytic.ellFun 0 0 t - t) (1 - 1) w :=
        h1'.sub (hasDerivAt_id w)
      simpa [sub_self] using hsub
    have hconst : (fun t => FormalGroupAnalytic.ellFun 0 0 t - t) z =
        (fun t => FormalGroupAnalytic.ellFun 0 0 t - t) 0 := by
      refine Convex.is_const_of_fderivWithin_eq_zero (𝕜 := ℂ)
        (convex_ball (0 : ℂ) (FormalGroupAnalytic.rE 0 0))
        (fun w hw => (hdiff w hw).differentiableAt.differentiableWithinAt)
        (fun w hw => by
          rw [fderivWithin_of_isOpen Metric.isOpen_ball hw, (hdiff w hw).hasFDerivAt.fderiv]
          ext; simp)
        hz (Metric.mem_ball_self (FormalGroupAnalytic.rE_pos 0 0))
    simp only [FormalGroupAnalytic.ellFun_zero, sub_zero] at hconst
    exact sub_eq_zero.mp hconst
  let z₁ : ℂ := (min (r / 2) (1 / 4) : ℝ)
  have hz₁_pos : 0 < ‖z₁‖ := by
    have hpos : (0 : ℝ) < min (r / 2) (1 / 4) := lt_min (by positivity) (by norm_num)
    dsimp only [z₁]
    rw [Complex.norm_real, Real.norm_eq_abs, abs_of_pos hpos]
    exact hpos
  have hz₁_lt : ‖z₁‖ < r := by
    have h1 : min (r / 2) (1 / 4) ≤ r / 2 := min_le_left _ _
    have h2 : (0 : ℝ) < min (r / 2) (1 / 4) := lt_min (by positivity) (by norm_num)
    simp only [z₁, Complex.norm_real, Real.norm_eq_abs, abs_of_pos h2]
    linarith
  have hz₁_ball : z₁ ∈ Metric.ball (0 : ℂ) (FormalGroupAnalytic.rE 0 0) := by
    rw [Metric.mem_ball, dist_zero_right]; exact lt_of_lt_of_le hz₁_lt hr_le
  have hz₁_not : z₁ ∉ squarePeriodPair.lattice := by
    have h := (hbr z₁ hz₁_pos hz₁_lt).1
    rwa [hell_id z₁ hz₁_ball] at h
  have hA1 : AnalyticOnNhd ℂ squarePeriodPair.weierstrassP ((squarePeriodPair.lattice : Set ℂ)ᶜ) :=
    fun z hz => squarePeriodPair.analyticOnNhd_weierstrassP z hz
  have hA2 : AnalyticOnNhd ℂ (fun z : ℂ => (z ^ 2)⁻¹) ((squarePeriodPair.lattice : Set ℂ)ᶜ) :=
    fun z hz => (analyticAt_id.pow 2).inv (pow_ne_zero 2 (fun h0 => by
      change z = 0 at h0; subst h0; exact hz squarePeriodPair.lattice.zero_mem))
  have hev : squarePeriodPair.weierstrassP =ᶠ[𝓝 z₁] fun z : ℂ => (z ^ 2)⁻¹ := by
    have hopen : IsOpen { z : ℂ | 0 < ‖z‖ ∧ ‖z‖ < r } :=
      (isOpen_lt continuous_const continuous_norm).inter
        (isOpen_lt continuous_norm continuous_const)
    filter_upwards [hopen.mem_nhds ⟨hz₁_pos, hz₁_lt⟩] with z ⟨hzp, hzl⟩
    have hzb : z ∈ Metric.ball (0 : ℂ) (FormalGroupAnalytic.rE 0 0) := by
      rw [Metric.mem_ball, dist_zero_right]; exact lt_of_lt_of_le hzl hr_le
    have h := (hbr z hzp hzl).2.1
    rw [hell_id z hzb, hw0 z hzb] at h
    rw [h]
    have hz_ne : z ≠ 0 := norm_pos_iff.mp hzp
    field_simp [hz_ne]
  have heq : Set.EqOn squarePeriodPair.weierstrassP (fun z : ℂ => (z ^ 2)⁻¹)
      ((squarePeriodPair.lattice : Set ℂ)ᶜ) :=
    hA1.eqOn_of_preconnected_of_eventuallyEq hA2 hU_conn hz₁_not hev
  have hhalf_not : ((1 / 2 : ℂ)) ∉ squarePeriodPair.lattice := by
    intro h
    obtain ⟨m, n, hmn⟩ := PeriodPair.mem_lattice.mp h
    simp only [squarePeriodPair, mul_one] at hmn
    have hre := congrArg Complex.re hmn
    simp only [Complex.add_re, Complex.intCast_re, Complex.mul_re, Complex.I_re, Complex.intCast_im,
      Complex.I_im, mul_zero, mul_one, sub_zero, add_zero, Complex.div_ofNat_re, Complex.one_re] at hre
    have h2 : (2 * m : ℤ) = 1 := by exact_mod_cast (by linarith : (2 : ℝ) * (m : ℝ) = 1)
    omega
  have hthree_not : ((1 / 2 : ℂ) + 1) ∉ squarePeriodPair.lattice := by
    intro h
    have h1 : (1 : ℂ) ∈ squarePeriodPair.lattice := by
      rw [PeriodPair.mem_lattice]; exact ⟨1, 0, by simp [squarePeriodPair]⟩
    exact hhalf_not (by simpa using squarePeriodPair.lattice.sub_mem h h1)
  have hper : squarePeriodPair.weierstrassP ((1 / 2 : ℂ) + 1) =
      squarePeriodPair.weierstrassP (1 / 2 : ℂ) := by
    have h1 : (1 : ℂ) ∈ squarePeriodPair.lattice := by
      rw [PeriodPair.mem_lattice]; exact ⟨1, 0, by simp [squarePeriodPair]⟩
    exact squarePeriodPair.weierstrassP_add_coe (1 / 2 : ℂ) ⟨1, h1⟩
  rw [heq hthree_not, heq hhalf_not] at hper
  norm_num at hper

/-- Concrete non-vacuity witness for `IsEllipticLog`: `y² = x³ - x` admits a period lattice `L`
and a nonzero elliptic logarithm `w ≠ 0` of the identity point `O ∈ E(ℚ)`. -/
theorem congruentCurve_isEllipticLog_witness :
    ∃ w : ℂ, w ≠ 0 ∧
      IsEllipticLog congruentCurve ⟨1⟩ w (pointToComplex (Rat.castHom ℂ) (.zero : congruentCurve.toAffine.Point)) := by
  have hg2_ne : squarePeriodPair.g₂ / 4 ≠ 0 := div_ne_zero squarePeriodPair_g₂_ne_zero (by norm_num)
  let c : ℂ := Complex.exp (Complex.log (squarePeriodPair.g₂ / 4) / 4)
  have hc_ne : c ≠ 0 := Complex.exp_ne_zero _
  have hc4 : c ^ 4 = squarePeriodPair.g₂ / 4 := by
    dsimp [c]
    rw [← Complex.exp_nat_mul]
    have h4 : (4 : ℕ) * (Complex.log (squarePeriodPair.g₂ / 4) / 4) =
        Complex.log (squarePeriodPair.g₂ / 4) := by push_cast; ring
    rw [h4, Complex.exp_log hg2_ne]
  let L : PeriodPair := WeierstrassPeriodScaling.scalePeriodPair squarePeriodPair c hc_ne
  have hL : IsPeriodLattice congruentCurve L := by
    constructor
    · rw [congruentCurve_c₄, WeierstrassPeriodScaling.scalePeriodPair_g₂]
      rw [hc4]
      field_simp [squarePeriodPair_g₂_ne_zero]
      norm_num
    · rw [congruentCurve_c₆, WeierstrassPeriodScaling.scalePeriodPair_g₃,
        squarePeriodPair_g₃_eq_zero]
      simp
  refine ⟨L.ω₁, ?_, L, hL, ?_⟩
  · simp [L, WeierstrassPeriodScaling.scalePeriodPair, squarePeriodPair, hc_ne]
  · simp [ExpEq, pointToComplex, PeriodPair.mem_lattice]
    exact ⟨1, 0, by simp⟩

end EllipticLog
