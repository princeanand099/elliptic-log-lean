# Proof Architecture

1. **Short Weierstrass Reduction, Formal Group, and Analytic Uniformization (Section 2)**
   - `ReductionToShortWeierstrass`, `WeierstrassPeriodScaling`, and `ShortWeierstrassReduction` reduce a general rational Weierstrass curve $(E, \omega_E)$ and real elliptic logarithm $u$ to an integral short Weierstrass model $E' : y^2 = x^3 + Ax + B$ with $\omega_{E'} = dx / (2y)$ and rescaled logarithm $u'$.
   - `FormalGroup` and `FormalGroupAnalytic` construct the formal group coordinate $w(z) \in z^3 \mathbb{Z}[[z]]$ and formal logarithm $\ell(z) \in \mathbb{Q}[[z]]$, prove weighted Cauchy majorants (`abs_wCoeff_le_weighted`), and establish the analytic uniformization bridge and truncation tail bound (`uniformization_bridge`, `norm_tauFun_le_of_rE`).
   - `BosmaLenstra`, `BosmaLenstraAnalytic`, `WeierstrassAddition`, and `WeierstrassSigma` prove the Bosma–Lenstra complete addition laws, $\sigma$-function quasi-periodicity and growth/lower bounds, and the analytic factorization $`F_k^{(Q)}(z) = \Phi_Q(z)\Theta_k(z_Q + \ell(z))`$ (`bosmaLenstra_factorization`).

2. **Height Growth, CM Arithmetic, and Evaluation Grids (Section 3)**
   - `HeightQuadCore`, `CMArithmeticCore`, and `CMRationality` prove quadratic naive height growth (`naiveHeight_nsmul_le`), integral projective representatives (`exists_integral_proj_rep_of_naiveHeight`), and CM integrality/rationality (`cm_endomorphism_mem_subfield`).
   - `PointGridCore`, `PeriodReduction`, `PeriodCaseCore`, `GridDataAssembly`, and `OriginPeriodEval` construct both the non-torsion grids (2D CM grids of size $K = L_{\mathrm{grid}}^2$ with $e = 1$, and 1D rational grids of size $K = L_{\mathrm{grid}}$ with $e = 2$) and the origin-period grids for torsion points.

3. **Elliptic Curve Inequality and Weighted Blow-Up Jet Surjectivity (Section 4)**
   - `InvariantFrame`, `FormalJetIntertwining`, and `FormalToUnifEquiv` develop the global invariant frame $`D_0, \dots, D_m`$, polar weight bounds, and unitriangular formal-to-uniformizing equivalence.
   - `NormalBasis`, `WeightedBezout`, `SmoothCurveModel`, `EllipticCurveInequality`, `PrimeCurveInequalityClosure`, and `ConcreteTheorem46Bridge` prove the descending-column normal-basis dichotomy (`normalBasis_dichotomy`), the weighted Bézout bound, non-exactness of $`\pi^*\omega_{E'}`$, and the elliptic curve inequality in both the non-torsion and origin-period regimes (`concrete_curve_inequality`, `concrete_period_curve_inequality`).
   - `CechSerreVanishing`, `WeightedBlowupCore`, `ReesBlowup`, `NefAmpleCore`, `SnapperKleimanBlowup`, `RatliffRushAndBlowupIdeal`, `LerayEdgeInjection`, `ConcreteTheorem46Bridge`, and the `Bivariate*` modules establish weighted blow-up ampleness, Čech–Serre vanishing, and jet surjectivity (`canonical_surjectivity_of_blowup_system`).

4. **Arithmetic Lower Bound and Analytic Determinant Upper Bound (Sections 5–6)**
   - `SimplexCount`, `SimplexAsymptotics`, `MomentAsymptotic`, `MatrixTransport`, `TruncatedEvalMap`, and `ArithmeticLower` prove the simplex counting and linear moment limits (`WH_tendsto`, `MH_div_BA_tendsto`), extract a nonvanishing $`M_H \times M_H`$ minor $\Delta_H$ (`minor_extraction_ellLog`), and bound $`\log|\Delta_H|/(M_H H)`$ from below via Chebyshev $\mathrm{lcm}$ clearing (`arith_lower_bound_unconditional`).
   - `AnalyticUpperCore`, `RowExpansionBridge`, `ConcreteEvalAndRowExpansion`, and `AnalyticDeterminant` factor out the block-diagonal Toeplitz $`\Phi_\lambda(0)^{d_H|I_V(H)|}`$ determinant, expand $\det(B_H)$ by rows, and apply Cauchy estimates together with Schwarz's lemma and the two-case fiber-sum dichotomy (`Kmin_cauchy_schwarz`, `case1_transverse_sum_ge`, `analytic_upper_bound_assembled`).

5. **Non-Circular Parameter Closure, Main Theorems, and Optimality (Sections 1, 7–8)**
   - `ParameterClosure`, `Section567Pipeline`, `DirichletLower`, `MobiusInvariance`, `CorollariesCore`, and `MainClosure` close all parameters in six non-circular steps (`parameter_closure`), derive the contradiction for every $\nu > e + 1$, and prove `thm_cm_proved` and `thm_general_proved` (re-exported as `EllipticLog.thm_cm` and `EllipticLog.thm_general` in `comparator/Solution.lean`).
   - `Optimality` proves the height/volume barrier and Bernstein ellipse threshold showing structural optimality of $\nu > 3$ (`prop_8_1_a_height_barrier`, `prop_8_1_b_limit`).

6. **Verification**
   - `AuditAxioms.lean` and `EllipticLog/AuditAxioms.lean` audit axiom dependencies across the main theorems and 50 core intermediate declarations.
   - `comparator/` provides standalone statement definitions (`ChallengeDefs.lean`), the locked zero-hypothesis statements (`Challenge.lean`), and the re-export entry point (`Solution.lean`) checked by `lake comparator`.
