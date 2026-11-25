/- The sharp maximum-term theorem from the three local gap exclusions alone.
The arithmetic-residue comparison of Section 7 is discharged by the verified
torus-margin certificate; the three exclusions of Sections 9--10 remain the
only hypotheses.
Original mathematics: Will Howe, Grant Huffman, Jensen Kohlmeyer, Liam Kruer,
Hexagon 2611.00583v1. Reused Lean foundations: Tejasvi Singh Tomar (Apache-2.0).
Prepared with AI assistance. -/
import Erdos513.FinalAssemblyCore
import Erdos513.MixedArithmeticComparison

namespace Erdos513.FinalAssembly

/-- The complete target, conditional on exactly the peak, drop and reversed
rise--flat exclusions for three consecutive double transitions. -/
theorem sharp_of_exclusions (hpeak : PeakExclusion) (hdrop : DropExclusion)
    (hrise : RiseFlatExclusion) : Target.SharpMaximumTermTheorem :=
  sharp_of_exclusions_and_arith MixedArithmeticComparison.arithmetic_test_comparison
    hpeak hdrop hrise

/-- The same with the weaker late-pattern form of the exclusions. -/
theorem sharp_of_lateGapExclusions (hgap : LateGapExclusions) :
    Target.SharpMaximumTermTheorem :=
  sharp_of_lateGapExclusions_and_arith MixedArithmeticComparison.arithmetic_test_comparison hgap

end Erdos513.FinalAssembly
