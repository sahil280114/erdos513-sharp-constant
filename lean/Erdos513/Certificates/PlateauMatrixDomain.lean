import Erdos513.Certificates.PlateauMatrixChecker

namespace Erdos513.Certificates.PlateauMatrixChecker
open EndpointInterval CompactBoxChecker

/-- The ten exact rational source slabs, enclosed outward at the fixed scale. -/
def initial (j : ℕ) : MatrixBox := ![
  ⟨(Interval.rat exponent (41+5*(j:ℤ)) 100).lo,
    (Interval.rat exponent (46+5*(j:ℤ)) 100).hi⟩,
  ⟨(Interval.rat exponent 41 100).lo,(Interval.rat exponent 97 100).hi⟩,
  unit,
  ⟨(Interval.rat exponent (-20000*1214100+343889*19241) (19241*1214100)).lo,
    (Interval.rat exponent (-343889) 1214100).hi⟩,
  unit,unit]

end Erdos513.Certificates.PlateauMatrixChecker
