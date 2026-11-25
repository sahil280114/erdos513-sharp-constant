import Erdos513.Certificates.ArithmeticA11Part2Moments

/- Original A11 rows, Howe--Huffman--Kohlmeyer--Kruer, Hexagon 2611.00583v1.
AI-assisted certificate generation. Every proof field is kernel checked;
the external arithmetic only proposes witnesses. -/
set_option maxHeartbeats 0
set_option maxRecDepth 300000
set_option Elab.async false

namespace Erdos513.Certificates.ArithmeticA11Part2Data
open ArithmeticWindowCertificate ArithmeticRows EndpointInterval
open ArithmeticGroupedMoments

def leaf0128 : Leaf 80 window where
  rectangle := ⟨(309/1000),(619/2000),(10191/16000),(4089/6400)⟩
  data := momentData0002
  roots := ![24200218876591363189554,1928111423385283863,5871190551190335902,-12093354248640,26472741552563712450,38686563102490,81807379664597434,1279311900550842]
  phase_lower := by decide +kernel
  phase_upper := by decide +kernel
  accepted := by decide +kernel

def leaf0129 : Leaf 80 window where
  rectangle := ⟨(309/1000),(619/2000),(633/1000),(10191/16000)⟩
  data := momentData0002
  roots := ![24291983224283419150162,1938695127942815147,13072701513946626557,-9659055476791,27061399468429120036,38686563102490,81807379664597434,1279311900550842]
  phase_lower := by decide +kernel
  phase_upper := by decide +kernel
  accepted := by decide +kernel

end Erdos513.Certificates.ArithmeticA11Part2Data
