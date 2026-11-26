/- The sharp maximum-term theorem from the Section 9 peak exclusion alone.
Section 10 (`dropExclusion`) is now proved, and the reversed rise--flat
exclusion follows from it by finite Taylor reversal, so one statement remains.
Original mathematics: Will Howe, Grant Huffman, Jensen Kohlmeyer, Liam Kruer,
Hexagon 2611.00583v1. Reused Lean foundations: Tejasvi Singh Tomar (Apache-2.0).
Prepared with AI assistance. -/
import Erdos513.FinalAssembly
import Erdos513.LocalKnotsReversal
import Erdos513.DropExclusionProof

namespace Erdos513.FinalAssembly

/-- The reversed equal-pair exclusion, unconditionally. -/
theorem riseFlatExclusion : RiseFlatExclusion := riseFlat_of_drop dropExclusion

/-- The complete target, conditional on exactly the Section 9 peak exclusion. -/
theorem sharp_of_peakExclusion (hpeak : PeakExclusion) : Target.SharpMaximumTermTheorem :=
  sharp_of_exclusions hpeak dropExclusion riseFlatExclusion

end Erdos513.FinalAssembly
