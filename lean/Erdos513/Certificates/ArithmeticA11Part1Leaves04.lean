import Erdos513.Certificates.ArithmeticA11Part1Moments

/- Original A11 rows, Howe--Huffman--Kohlmeyer--Kruer, Hexagon 2611.00583v1.
AI-assisted certificate generation. Every proof field is kernel checked;
the external arithmetic only proposes witnesses. -/
set_option maxHeartbeats 0
set_option maxRecDepth 300000
set_option Elab.async false

namespace Erdos513.Certificates.ArithmeticA11Part1Data
open ArithmeticWindowCertificate ArithmeticRows EndpointInterval
open ArithmeticGroupedMoments

def leaf0128 : Leaf 80 window where
  rectangle := ⟨(617/2000),(247/800),(5127/8000),(20571/32000)⟩
  data := momentData0002
  roots := ![3555490182203475602,1641038446679618191,3111645503223158289,2005158106467048,978245590842406,2442028512044628313,73732441647615197,227869640097728]
  phase_lower := by decide +kernel
  phase_upper := by decide +kernel
  accepted := by decide +kernel

def leaf0129 : Leaf 80 window where
  rectangle := ⟨(617/2000),(309/1000),(633/1000),(5127/8000)⟩
  data := momentData0002
  roots := ![4141454674768307656,5153224401001940332,13854960738090045909,2182755034552206,1046424781196902,2442028512055519410,73732441647615197,227869640097728]
  phase_lower := by decide +kernel
  phase_upper := by decide +kernel
  accepted := by decide +kernel

end Erdos513.Certificates.ArithmeticA11Part1Data
