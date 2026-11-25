/-
# Erdős 513: verified formalization components

This project is a partial formalization of the corrected
Howe--Huffman--Kohlmeyer--Kruer manuscript. Every imported theorem is proved;
the complete sharp theorem, defined in `Erdos513.Target`, is not yet proved.
Successful compilation of this library must not be described as completion
of Erdős513 or a prize-ready submission.
-/
import Erdos513.Correction
import Erdos513.GapSequence
import Erdos513.Periodic
import Erdos513.PeriodicApproximation
import Erdos513.AnalyticBasic
import Erdos513.AnalyticTransport
import Erdos513.AnnulusComparison
import Erdos513.ExposedTies
import Erdos513.ExposedSequence
import Erdos513.Theta
import Erdos513.ThetaAnalytic
import Erdos513.ThetaBilateral
import Erdos513.ThetaTrigonometric
import Erdos513.ThetaPairing
import Erdos513.ThetaLimit
import Erdos513.ThetaExplicitBound
import Erdos513.ThetaContinuity
import Erdos513.ThetaMinimization
import Erdos513.ThetaHolomorphic
import Erdos513.ThetaAngularAnalytic
import Erdos513.ThetaDerivatives
import Erdos513.NumericalLowerBound
import Erdos513.ScalarComparison
import Erdos513.SpectralTail
import Erdos513.RawSpectral
import Erdos513.RawSpectralAnalytic
import Erdos513.RawCurvatureDerivative
import Erdos513.RawSecondDerivative
import Erdos513.AngularWindows
import Erdos513.ActiveGradients
import Erdos513.ActiveAngles
import Erdos513.MeanCancellation
import Erdos513.SpectralCoercivity
import Erdos513.PeriodicComparison
import Erdos513.ThetaCriticalUniqueness
import Erdos513.ThetaRoot
import Erdos513.ThetaGlobalBounds
import Erdos513.ThetaMinimaxFirstOrder
import Erdos513.CurvatureBesselLimit
import Erdos513.CurvatureCoefficientProducts
import Erdos513.LocalizationGeometry
import Erdos513.ProductExpansion
import Erdos513.ProductQuadratic
import Erdos513.CurvatureVariations
import Erdos513.CurvatureMeanTest
import Erdos513.CurvatureTestCap
import Erdos513.TaylorCap
import Erdos513.CyclicLoss
import Erdos513.CyclicMoments
import Erdos513.CyclicComparisons
import Erdos513.CyclicSparseMoments
import Erdos513.CyclicAPMoments
import Erdos513.CyclicTwoBounds
import Erdos513.ProfilePeriodic
import Erdos513.Certificates.Section3
import Erdos513.Certificates.Section3Theta
import Erdos513.Certificates.Section3Infinite
import Erdos513.Certificates.IntervalExpr
import Erdos513.Certificates.IntervalDAG
import Erdos513.Certificates.SpectralMatrices
import Erdos513.Certificates.SpectralInfinite
import Erdos513.Certificates.SpectralWeightInfinite
import Erdos513.Certificates.SpectralWindowInfinite
import Erdos513.Target
import Erdos513.LongArithmeticRuns
import Erdos513.CurvatureMaximum
import Erdos513.CurvatureSymmetric
import Erdos513.SurrogateNorms
import Erdos513.Certificates.PlateauP
import Erdos513.PlateauScalarTransport
import Erdos513.PlateauEntireProjection
import Erdos513.PlateauAnalyticCompression
import Erdos513.PlateauActualKnots
import Erdos513.SurrogateNormsDirectedQuadrature
import Erdos513.ArithmeticLocalizationA1
import Erdos513.ArithmeticLocalizationA4
import Erdos513.SurrogateNormsMeanCertificates
import Erdos513.SurrogateNormsPhaseCertificates
import Erdos513.SurrogateNormsTransport
import Erdos513.SurrogateNormsRationalGrid
import Erdos513.SurrogateNormsCyclicCaps
import Erdos513.SurrogateNormsSCorner
import Erdos513.IncreasingGapReduction
