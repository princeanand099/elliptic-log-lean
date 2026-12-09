import EllipticLog

-- Section 2: Formal Group, Bosma–Lenstra, Uniformization, Scaling, Addition, Sigma
#print axioms EllipticLog.FormalGroup.wSeries_eq
#print axioms EllipticLog.FormalGroup.wSeries_unique
#print axioms EllipticLog.FormalGroup.formal_differential_identity
#print axioms EllipticLog.FormalGroup.derivative_ellSeries
#print axioms EllipticLog.FormalGroupAnalytic.uniformization_bridge
#print axioms EllipticLog.FormalGroupAnalytic.norm_tauFun_le_of_rE
#print axioms EllipticLog.BosmaLenstra.F0_div_F2_eq_affine_add
#print axioms EllipticLog.BosmaLenstra.F1_div_F2_eq_affine_add
#print axioms EllipticLog.UniformizationCore.general_weierstrass_eq_of_isPeriodLattice
#print axioms EllipticLog.ReductionToShortWeierstrass.exists_integral_short_weierstrass_invariants
#print axioms EllipticLog.WeierstrassPeriodScaling.exists_short_weierstrass_periodPair
#print axioms EllipticLog.WeierstrassAddition.weierstrassP_add
#print axioms EllipticLog.WeierstrassAddition.derivWeierstrassP_add
#print axioms EllipticLog.WeierstrassSigma.differentiable_sigma
#print axioms EllipticLog.WeierstrassSigma.sigma_quasi_periodic
#print axioms EllipticLog.WeierstrassSigma.theta_growth_bound
#print axioms EllipticLog.WeierstrassSigma.sigma_lower_bound

-- Section 3: Point Grids, Heights, CM Arithmetic & Rationality, Period Reduction
#print axioms EllipticLog.PointGridCore.cm_grid_x_injective
#print axioms EllipticLog.PointGridCore.multiplier_bound
#print axioms EllipticLog.HeightQuadCore.naiveHeight_nsmul_le
#print axioms EllipticLog.CMArithmeticCore.one_le_norm_of_isIntegral_imagQuad
#print axioms EllipticLog.PeriodReduction.cm_order_faithful_on_non_torsion
#print axioms EllipticLog.PeriodCaseCore.sigma_lower_bound_period_shift

-- Section 4: Invariant Frame, Normal Basis, Weighted Bézout, Curve Inequality, Serre Vanishing, Blow-up
#print axioms EllipticLog.InvariantFrame.frameD_comm
#print axioms EllipticLog.InvariantFrame.inPolarSectionSpace_frameIter_costV
#print axioms EllipticLog.FormalJetIntertwining.hasDerivAt_evalWeierstrass_eq_delta
#print axioms EllipticLog.NormalBasis.normalBasis_dichotomy
#print axioms EllipticLog.CurveInequalityCore.nef_plus_ample_identity
#print axioms EllipticLog.EllipticCurveInequality.exists_nonzero_auxiliary_section
#print axioms EllipticLog.EllipticCurveInequality.elliptic_curve_inequality_assembled
#print axioms CechSerreVanishing.serre_vanishing
#print axioms EllipticLog.WeightedBlowupCore.centreIdeal_pow_le_weightGeIdeal
#print axioms EllipticLog.ReesBlowup.serre_iInf_ideal_pow_surjective
#print axioms EllipticLog.ProjectiveEmbedding.R_EA_surjects_piQuotient_centreWeightedIdeal_pow
#print axioms EllipticLog.NefAmpleCore.blowup_divisor_top_intersection_pos

-- Sections 5–8: Simplex Asymptotics, Minor Extraction, Arithmetic Lower, Analytic Upper, Closure, Optimality
#print axioms EllipticLog.MatrixTransport.exists_nonzero_minor_of_surjective
#print axioms EllipticLog.SimplexCount.truncation_strictly_increases_V_weight
#print axioms EllipticLog.SimplexAsymptotics.weightedSimplex_card_ge
#print axioms EllipticLog.SimplexMomentAsymptotics.weightedSimplex_card_le_add
#print axioms EllipticLog.MomentAsymptotic.WH_tendsto
#print axioms EllipticLog.MomentAsymptotic.MH_div_BA_tendsto
#print axioms EllipticLog.TruncatedEvalMap.minor_extraction_ellLog
#print axioms EllipticLog.ArithmeticLower.arith_lower_bound_unconditional
#print axioms EllipticLog.AnalyticUpperCore.Kmin_cauchy_schwarz
#print axioms EllipticLog.RowExpansionBridge.norm_G_entire_le
#print axioms EllipticLog.parameter_closure
#print axioms EllipticLog.DirichletLower.conclude_cm_exponent
#print axioms EllipticLog.DirichletLower.conclude_general_exponent
#print axioms EllipticLog.prop_8_1_b_limit
#print axioms EllipticLog.mordellPoint_toComplex
