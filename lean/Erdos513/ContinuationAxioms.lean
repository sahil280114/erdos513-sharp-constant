/- Independent endpoint inspection for the continuation. This file asserts
no new mathematics and deliberately contains no proof of the sharp target. -/
import Erdos513.ArithmeticLocalizationA5
import Erdos513.MixedGapReductionVerified
import Erdos513.StrictCapKnots
import Erdos513.SurrogateNormsIntegerSamples
import Erdos513.ArithmeticLocalizationA8
import Erdos513.CurvatureCorrectedVirtual
import Erdos513.CurvatureVirtualTail
import Erdos513.ArithmeticLocalizationA11
import Erdos513.ArithmeticPairTail
import Erdos513.ArithmeticChiDerivatives
import Erdos513.ArithmeticLocalizationK
import Erdos513.MixedArithmeticComparisonCore
import Erdos513.ThreeKnotAnchors
import Erdos513.SurrogateComputedSamples
import Erdos513.FinalAssembly
import Erdos513.LocalKnotsReversal
import Erdos513.LocalKnotsDuality
import Erdos513.Certificates.SurrogateDCornerFast
import Erdos513.FinalAssemblyDrop
import Erdos513.PeakExclusionFinal
import Erdos513.PeakExclusionReduced
import Erdos513.SharpMaximumTerm

#check Erdos513.ArithmeticLocalizationA5.exists_model
#check Erdos513.MixedGapReductionVerified.bilateral_of_gap_comparisons
#check Erdos513.StrictCapKnots.exists_knots_of_liminf_gt
#check Erdos513.ArithmeticLocalizationA8.exists_model
#check Erdos513.ArithmeticLocalizationA11.exists_model

#print axioms Erdos513.Certificates.ArithmeticA5.exists_rows_lower_gt
#print axioms Erdos513.MixedSeparatedCertificate.separated_integral_comparison
#print axioms Erdos513.ArithmeticSectorSupport.norm_le_linearMajorant
#print axioms Erdos513.ArithmeticA5Virtual.norm_virtualSymmetric_two_corrected
#print axioms Erdos513.ArithmeticA5Series.norm_virtual_sub_polynomial_le
#print axioms Erdos513.ArithmeticA5Analytic.rowLower_le_cap
#print axioms Erdos513.ArithmeticLocalizationA5.exists_model
#print axioms Erdos513.MixedTaylorTruncation.eventually_strict_cap
#print axioms Erdos513.MixedPlateauLength.reversed_plateau_bound
#print axioms Erdos513.MixedPlateauLength.knot_length_bound
#print axioms Erdos513.MixedPlateauLength.reciprocal_nonsummable
#print axioms Erdos513.MixedGapReductionVerified.increasing_impossible
#print axioms Erdos513.MixedGapReductionVerified.eventually_constant_gap
#print axioms Erdos513.MixedGapReductionVerified.bilateral_of_gap_comparisons
#print axioms Erdos513.StrictCapKnots.exists_eventual_cap
#print axioms Erdos513.StrictCapKnots.exists_knots_of_liminf_gt
#print axioms Erdos513.SurrogateIntegerSamples.graphCheck_sound
#print axioms Erdos513.SurrogateIntegerSamples.extraCheck_sound
#print axioms Erdos513.SurrogateIntegerSamples.apCheck_sound
#print axioms Erdos513.ArithmeticA6Analytic.rowLower_le_cap
#print axioms Erdos513.ArithmeticLocalizationA6.exists_model
#print axioms Erdos513.ArithmeticLocalizationA7.exists_model
#print axioms Erdos513.ArithmeticLocalizationA8.exists_model
#print axioms Erdos513.CurvatureCorrectedVirtual.norm_virtualSymmetric_le_corrected
#print axioms Erdos513.CurvatureVirtualTail.norm_virtual_sub_truncation_le
#print axioms Erdos513.ArithmeticWindowBridge.rowLower_le_cap
#print axioms Erdos513.ArithmeticLocalizationA9.exists_model
#print axioms Erdos513.ArithmeticLocalizationA10.exists_model
#print axioms Erdos513.ArithmeticLocalizationA11.exists_model
#print axioms Erdos513.ArithmeticPairRows.corrected_row_le_cap
#print axioms Erdos513.ArithmeticPairTail.norm_circle_sub_truncation_le
#print axioms Erdos513.ArithmeticChiDerivatives.norm_phaseSecond_le
#check Erdos513.ArithmeticLocalizationK.bilateral_cap_ge
#print axioms Erdos513.Certificates.ArithmeticKData.alternative
#print axioms Erdos513.ArithmeticPairBridge.rowLower_le_cap
#print axioms Erdos513.ArithmeticLocalizationK.exists_model
#print axioms Erdos513.ArithmeticLocalizationK.bilateral_cap_ge
#print axioms Erdos513.MixedArithmeticComparisonCore.comparison_of_ball_margin
#print axioms Erdos513.ThreeKnotDuality.actual_margin_nonpos
#print axioms Erdos513.ThreeKnotAnchors.norm_pivot_of_known

-- 25 November 2026 push: arithmetic comparison closed, final assembly conditional
-- on the Section 9/10 exclusions only, reversal, local duality.
#check @Erdos513.FinalAssembly.sharp_of_exclusions
#check @Erdos513.riseFlat_of_drop
#print axioms Erdos513.MixedArithmeticComparison.arithmetic_test_comparison
#print axioms Erdos513.FinalAssembly.sharp_of_exclusions
#print axioms Erdos513.riseFlat_of_drop
#print axioms Erdos513.LocalKnots.exists_reversed
#print axioms Erdos513.LocalKnotsDuality.attenuated_margin_nonpos
#print axioms Erdos513.Certificates.SurrogateDCornerFast.FastData.margin_lower

-- 26 November 2026: Section 10 closed. Only the Section 9 peak exclusion remains.
#check @Erdos513.dropExclusion
#check @Erdos513.FinalAssembly.sharp_of_peakExclusion
#print axioms Erdos513.DropModelMargin.drop_margin_nonpos
#print axioms Erdos513.SurrogateBox.boxCheck_sound8
#print axioms Erdos513.Certificates.SurrogateDCornerNat.NatData.margin_lower
#print axioms Erdos513.Certificates.SurrogateDCover.order2.cover
#print axioms Erdos513.Certificates.SurrogateDCover.orders3to5.cover
#print axioms Erdos513.Certificates.SurrogateDCover.order6up.cover
#print axioms Erdos513.dropExclusion
#print axioms Erdos513.FinalAssembly.riseFlatExclusion
#print axioms Erdos513.FinalAssembly.sharp_of_peakExclusion

-- 26 November 2026, midday: Section 9 assembled. The full target follows from
-- three named analytic statements; nothing else is assumed.
#check @Erdos513.peakExclusion_of
#check @Erdos513.sharp_of_three
#print axioms Erdos513.peakExclusion_of
#print axioms Erdos513.sharp_of_three

-- 26 November 2026, 12:30: the relation-free estimate is proved and the
-- weighted tail bound is reduced to its profile form. Two statements remain.
#check @Erdos513.CyclicRelationFree.relationFreeEstimate
#check @Erdos513.sharp_of_two
#print axioms Erdos513.CyclicRelationFree.relationFreeEstimate
#print axioms Erdos513.PeakWeighted.weightedTailBound_of_profile
#print axioms Erdos513.sharp_of_two

-- 26 November 2026, 13:15: the two-edge estimate and the weighted tail bound
-- are proved; the target is a theorem with no hypotheses.
#check @Erdos513.CyclicTwoEdge.twoEdgeEstimate
#check @Erdos513.PeakWeighted.weightedTailBound
#check @Erdos513.sharpMaximumTermTheorem
#print axioms Erdos513.CyclicTwoEdge.twoEdgeEstimate
#print axioms Erdos513.PeakWeighted.weightedTailBound
#print axioms Erdos513.peakExclusion
#print axioms Erdos513.sharpMaximumTermTheorem
