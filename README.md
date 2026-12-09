# Irrationality Exponents of Real Elliptic Logarithms

Prince Anand · December 2026

We prove in Lean 4 that for any nonsingular elliptic curve $E/\mathbb{Q}$ with a nonzero $\mathbb{Q}$-rational invariant differential $\omega_E$ and a nonzero real elliptic logarithm $u \in \mathbb{R} \setminus \{0\}$ satisfying $\exp_{E, \omega_E}(u) = P$:

- If $E$ has complex multiplication by an order in an imaginary quadratic field $F$ and $P \in E(F)$, then $u$ is irrational and satisfies
$$\mu(u) = 2.$$
- In general, if $P \in E(\mathbb{Q})$, then $u$ is irrational and satisfies
$$2 \le \mu(u) \le 3.$$

The proof passes to an integral short Weierstrass model, constructs a two-dimensional complex-multiplication or one-dimensional rational evaluation grid via Bosma–Lenstra complete addition laws and Weierstrass sigma-function factorization, establishes weighted blow-up jet surjectivity on $E \times \mathbb{A}^m$ from an elliptic curve inequality, extracts a nonvanishing formal evaluation minor with an arithmetic lower bound via Chebyshev denominator clearing, and derives a contradicting analytic upper bound via a two-case Schwarz-lemma and fiber-sum dichotomy closed by a non-circular parameter selection.

## Lean formalization

The Lean 4 development (pinned to `v4.35.0` in `lean-toolchain`, with Mathlib4 and `leanprover/comparator` pinned in `lakefile.toml`) formalizes Theorems 1.1 and 1.2 of the accompanying manuscript ([PDF](Irrationality%20Exponents%20Real%20Elliptic%20Logarithms.pdf), [LaTeX](irrationality_exponents_real_elliptic_logarithms.tex)) with no extra hypotheses and no external axioms, including self-contained developments of the formal group of a short Weierstrass curve, Bosma–Lenstra addition laws, Weierstrass $\sigma$-function quasi-periodicity and growth bounds, weighted blow-up jet surjectivity, and the structural optimality of the threshold $\nu > 3$.

*Note on the manuscript:* Because the accompanying PDF/LaTeX write-up was prepared alongside and after the Lean 4 formalization, it may still contain minor repairable errors, subtleties, or discrepancies relative to the formal proof. The manuscript has been synced to the Lean formalization as closely as possible, and community pull requests to further align the exposition with the formal proof are welcome.

| Manuscript Result | Lean Declaration | Module |
| :--- | :--- | :--- |
| Theorem 1.1 (CM irrationality exponent $\mu(u) = 2$) | `EllipticLog.thm_cm` | `EllipticLog/MainClosure.lean`, `comparator/Challenge.lean` |
| Theorem 1.2 (General bound $2 \le \mu(u) \le 3$) | `EllipticLog.thm_general` | `EllipticLog/MainClosure.lean`, `comparator/Challenge.lean` |
| Section 1 (Corollary 1.3 & Proposition 1.4: linear combinations & Möbius invariance) | `lincomb_diophantine_transfer`, `diophantine_bound_of_add_rat`, `diophantine_bound_of_inv` | `EllipticLog/CorollariesCore.lean`, `EllipticLog/MobiusInvariance.lean` |
| Section 2 (Short Weierstrass reduction, formal group majorants, Bosma–Lenstra, $\sigma$-bounds) | `exists_short_weierstrass_periodPair`, `abs_wCoeff_le_weighted`, `uniformization_bridge`, `bosmaLenstra_factorization`, `theta_growth_bound` | `EllipticLog/WeierstrassPeriodScaling.lean`, `EllipticLog/FormalGroupAnalytic.lean`, `EllipticLog/BosmaLenstraAnalytic.lean`, `EllipticLog/WeierstrassSigma.lean` |
| Section 3 (Quadratic height, CM rationality, non-torsion & origin-period grids) | `naiveHeight_nsmul_le`, `exists_integral_proj_rep_of_naiveHeight`, `cm_endomorphism_mem_subfield`, `cm_grid_x_injective`, `sigma_lower_bound_period_shift` | `EllipticLog/HeightQuadCore.lean`, `EllipticLog/CMRationality.lean`, `EllipticLog/PointGridCore.lean`, `EllipticLog/PeriodCaseCore.lean` |
| Section 4 (Invariant frame, normal basis, weighted Bézout, elliptic curve inequality, blow-up jet surjectivity) | `inPolarSectionSpace_frameIter_costV`, `normalBasis_dichotomy`, `colength_ge_simplex_volume`, `concrete_curve_inequality`, `concrete_period_curve_inequality`, `canonical_surjectivity_of_blowup_system` | `EllipticLog/InvariantFrame.lean`, `EllipticLog/NormalBasis.lean`, `EllipticLog/WeightedBezout.lean`, `EllipticLog/ConcreteTheorem46Bridge.lean` |
| Section 5 (Simplex asymptotics, minor extraction, Chebyshev clearing, arithmetic lower bound) | `WH_tendsto`, `MH_div_BA_tendsto`, `minor_extraction_ellLog`, `arith_lower_bound_unconditional` | `EllipticLog/MomentAsymptotic.lean`, `EllipticLog/TruncatedEvalMap.lean`, `EllipticLog/ArithmeticLower.lean` |
| Section 6 (Perturbation, row expansion, fiber dichotomy, analytic determinant upper bound) | `norm_eps_le`, `Kmin_cauchy_schwarz`, `case1_transverse_sum_ge`, `analytic_upper_bound_assembled` | `EllipticLog/RowExpansionBridge.lean`, `EllipticLog/AnalyticUpperCore.lean`, `EllipticLog/AnalyticDeterminant.lean` |
| Section 7 (Non-circular parameter closure & proof of Theorems 1.1 and 1.2) | `parameter_closure`, `exists_nonCircularParams`, `thm_cm_proved`, `thm_general_proved` | `EllipticLog/ParameterClosure.lean`, `EllipticLog/Section567Pipeline.lean`, `EllipticLog/MainClosure.lean` |
| Section 8 (Structural optimality of $\nu > 3$) | `prop_8_1_a_height_barrier`, `prop_8_1_a_volume_barrier`, `prop_8_1_b_limit`, `three_le_nuCrit`, `nuCrit_eq_three_iff` | `EllipticLog/Optimality.lean` |

## Setup

Install `elan` if `lake` is not already available, then clone and build:

```bash
git clone https://github.com/princeanand099/elliptic-log-lean.git
cd elliptic-log-lean
lake exe cache get
lake build EllipticLog Solution
```

## Verification

```bash
sha256sum -c statement_lock.sha256
lake env lean AuditAxioms.lean
lake env lean EllipticLog/AuditAxioms.lean
lake comparator
```

`AuditAxioms.lean` checks axiom dependencies for `EllipticLog.thm_cm` and `EllipticLog.thm_general`, and `EllipticLog/AuditAxioms.lean` checks 50 core intermediate declarations across Sections 2–8 (`propext`, `Classical.choice`, `Quot.sound`); `lake comparator` checks the standalone challenge statements `EllipticLog.thm_cm` and `EllipticLog.thm_general` in `comparator/Challenge.lean` against `comparator/Solution.lean`.

## Repository Documentation

- [`PROOF-PATH.md`](PROOF-PATH.md): Module dependency structure and proof architecture.
- [`PROGRESS.md`](PROGRESS.md): Module inventory (90 library modules plus axiom audit and comparator modules).
- [`EXTERNAL-AXIOMS.md`](EXTERNAL-AXIOMS.md): Axiom dependency record.
- [`ATTRIBUTION.md`](ATTRIBUTION.md) and [`CITATION.cff`](CITATION.cff): References and citation metadata.

## Citation

```bibtex
@misc{Anand2026EllipticLog,
  author       = {Prince Anand},
  title        = {{Irrationality Exponents of Real Elliptic Logarithms}},
  howpublished = {\url{https://github.com/princeanand099/elliptic-log-lean}},
  month        = {December},
  year         = {2026}
}
```
