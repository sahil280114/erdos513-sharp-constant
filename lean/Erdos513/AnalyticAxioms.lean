import Erdos513.AnalyticTransport
import Erdos513.ThetaAnalytic
import Erdos513.ThetaExplicitBound
import Erdos513.ThetaLimit
import Erdos513.ThetaMinimization
import Erdos513.ThetaDerivatives
import Erdos513.NumericalLowerBound
import Erdos513.ExposedSequence
import Erdos513.ProfilePeriodic

/- Kernel dependency audit for the analytic infrastructure. -/
#print axioms Mt51a.coeff_mul_pow_eq_integral
#print axioms Mt51a.norm_sum_cc_mul_le
#print axioms Mt51a.hasSum_coeff
#print axioms Mt51a.exists_isMax
#print axioms Mt51a.isMax_mono
#print axioms Mt51a.exists_event
#print axioms Mt51a.l1_window
#print axioms Mt51a.equal_case
#print axioms Erdos513.Analytic.exp_isTranscendentalEntire
#print axioms Erdos513.Analytic.B_nonneg
#print axioms Erdos513.Analytic.B_le_one
#print axioms Erdos513.Analytic.B_eq_of_upper_and_attainer
#print axioms Erdos513.Analytic.three_knot_window_bound
#print axioms Erdos513.Theta.formalSeries_radius
#print axioms Erdos513.Theta.summable_entire
#print axioms Erdos513.Theta.differentiable_entire
#print axioms Erdos513.Theta.coeff_entire
#print axioms Erdos513.Theta.isTranscendentalEntire_entire
#print axioms Erdos513.Theta.tendsto_knotRadius_atTop
#print axioms Erdos513.Theta.isMax_knot
#print axioms Erdos513.Theta.isMax_knot_succ
#print axioms Erdos513.Theta.maxTerm_knot
#print axioms Erdos513.Theta.bilateral_functionalEquation
#print axioms Erdos513.Theta.bilateral_scale_pow
#print axioms Erdos513.Theta.norm_negativeTail_le
#print axioms Erdos513.Theta.maxModulus_knot_error
#print axioms Erdos513.Theta.tendsto_maxModulus_div_maxTerm_knots
#print axioms Erdos513.Theta.tendsto_ratio_knots
#print axioms Erdos513.Theta.bilateral_pair_innerSeries
#print axioms Erdos513.Theta.norm_bilateral_sq_eq_squaredValue
#print axioms Erdos513.Theta.bilateralNorm_eq_activeNorm_of_le
#print axioms Erdos513.Certificates.Section3.explicit_bilateralNorm_lt
#print axioms Erdos513.Certificates.Section3.explicit_bilateralNorm_inv_gt
#print axioms Erdos513.Theta.lowerRatio_entire
#print axioms Erdos513.Theta.inv_bilateralNorm_le_B
#print axioms Erdos513.Theta.continuousAt_innerSeries
#print axioms Erdos513.Theta.continuousAt_squaredValue
#print axioms Erdos513.Theta.bilateralNorm_eq_sSup_sqrt
#print axioms Erdos513.Theta.continuousOn_bilateralNorm
#print axioms Erdos513.Theta.exists_minimum_on_rectangle
#print axioms Erdos513.Theta.analyticAt_curvatureSeries
#print axioms Erdos513.Theta.hasSum_deriv_innerSeries_q
#print axioms Erdos513.Theta.analyticAt_angularSeries
#print axioms Erdos513.Theta.hasSum_deriv_innerSeries_y
#print axioms Erdos513.Theta.differentiableAt_squaredValue_q
#print axioms Erdos513.Theta.differentiableAt_squaredValue_t
#print axioms Erdos513.Theta.differentiableAt_squaredValue_y
#print axioms Erdos513.Theta.deriv_squaredValue_q
#print axioms Erdos513.Theta.deriv_squaredValue_t
#print axioms Erdos513.Theta.deriv_squaredValue_y
#print axioms Erdos513.NumericalLowerBound.B_gt_rational
#print axioms Erdos513.Analytic.exists_consecutive_exposed_sequence_of_cap
#print axioms Erdos513.Analytic.nonsummable_log_plateau_lengths
#print axioms Erdos513.CurvatureProfiles.norm_positiveProduct_le
#print axioms Erdos513.CurvatureProfiles.norm_negativeProduct_le
#print axioms Erdos513.CurvatureProfiles.summable_profileTerms
#print axioms Erdos513.CurvatureProfiles.norm_profile_sub_truncated_le
#print axioms Erdos513.CurvatureProfiles.tendsto_tailBound_zero
#print axioms Erdos513.CurvatureProfiles.continuousOn_profile
#print axioms Erdos513.CurvatureProfiles.profile_const_theta
#print axioms Erdos513.CurvatureProfiles.norm_profile_sub_le_of_window
#print axioms Erdos513.CurvatureProfiles.continuous_windowEnergy
#print axioms Erdos513.CurvatureProfiles.norm_profile_le_windowEnergy_add_tail
#print axioms Erdos513.CurvatureProfiles.exists_periodic_profile_cap
