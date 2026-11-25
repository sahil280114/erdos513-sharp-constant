/- The complete arithmetic-residue mixed comparison, Section 7.
Original mathematics: Howe--Huffman--Kohlmeyer--Kruer, Hexagon 2611.00583v1.
Prepared with AI assistance. -/
import Erdos513.MixedArithmeticComparisonCore
import Erdos513.Certificates.MixedArithmeticData

namespace Erdos513.MixedArithmeticComparison

theorem arithmetic_test_comparison : IncreasingGapReduction.ArithmeticTestComparison :=
  MixedArithmeticComparisonCore.comparison_of_ball_margin
    Certificates.MixedArithmeticData.ball_margin

end Erdos513.MixedArithmeticComparison
