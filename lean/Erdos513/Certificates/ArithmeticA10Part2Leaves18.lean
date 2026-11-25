import Erdos513.Certificates.ArithmeticA10Part2Moments

/- Original A10 rows, Howe--Huffman--Kohlmeyer--Kruer, Hexagon 2611.00583v1.
AI-assisted certificate generation. Every proof field is kernel checked;
the external arithmetic only proposes witnesses. -/
set_option maxHeartbeats 0
set_option maxRecDepth 300000
set_option Elab.async false

namespace Erdos513.Certificates.ArithmeticA10Part2Data
open ArithmeticWindowCertificate ArithmeticRows EndpointInterval
open ArithmeticGroupedMoments

def leaf0576 : Leaf 80 window where
  rectangle := ⟨(29307/128000),(7337/32000),(87/125),(697/1000)⟩
  data := momentData0000
  roots := ![-1130947820414658265523,202553191015683064778,15942299181563772446,16410444254981290,721598914697213,12578650513944298806,50232914257918624,3211011468675713]
  phase_lower := by decide +kernel
  phase_upper := by decide +kernel
  accepted := by decide +kernel

def leaf0577 : Leaf 80 window where
  rectangle := ⟨(14633/64000),(29307/128000),(697/1000),(349/500)⟩
  data := momentData0000
  roots := ![-1116338211509045264038,220055554774582456931,10831356785789478979,16435193370217539,713920977523671,12578650513946076829,50232914257918624,3211011468675713]
  phase_lower := by decide +kernel
  phase_upper := by decide +kernel
  accepted := by decide +kernel

def leaf0578 : Leaf 80 window where
  rectangle := ⟨(14633/64000),(29307/128000),(87/125),(697/1000)⟩
  data := momentData0000
  roots := ![-1139891437699794601495,203560731463866982217,15939641067539381138,16435877703776662,721611373829517,12578650513946076829,50232914257918624,3211011468675713]
  phase_lower := by decide +kernel
  phase_upper := by decide +kernel
  accepted := by decide +kernel

def leaf0579 : Leaf 80 window where
  rectangle := ⟨(1169/5120),(14633/64000),(349/500),(699/1000)⟩
  data := momentData0000
  roots := ![-1101205484504820162764,241173583137629734761,11460275139820860015,16459835720238505,706204705651436,12578650513947902907,50232914257918624,3211011468675713]
  phase_lower := by decide +kernel
  phase_upper := by decide +kernel
  accepted := by decide +kernel

def leaf0580 : Leaf 80 window where
  rectangle := ⟨(1169/5120),(14633/64000),(699/1000),(7/10)⟩
  data := momentData0000
  roots := ![-1076886977030413192045,261423143288274528479,16523249229600999905,16459137776113342,698438159275446,12578650513947902907,50232914257918624,3211011468675713]
  phase_lower := by decide +kernel
  phase_upper := by decide +kernel
  accepted := by decide +kernel

def leaf0581 : Leaf 80 window where
  rectangle := ⟨(57/250),(1169/5120),(349/500),(699/1000)⟩
  data := momentData0000
  roots := ![-1109954528457236308760,242294149148119179258,11463156844873078609,16485067728666367,706217176366609,12578650513949680930,50232914257918624,3211011468675713]
  phase_lower := by decide +kernel
  phase_upper := by decide +kernel
  accepted := by decide +kernel

def leaf0582 : Leaf 80 window where
  rectangle := ⟨(57/250),(1169/5120),(699/1000),(7/10)⟩
  data := momentData0000
  roots := ![-1085551227233488219551,262545822596976447925,16526153473596067033,16484371101491546,698450721209350,12578650513949680930,50232914257918624,3211011468675713]
  phase_lower := by decide +kernel
  phase_upper := by decide +kernel
  accepted := by decide +kernel

def leaf0583 : Leaf 80 window where
  rectangle := ⟨(1169/5120),(14633/64000),(697/1000),(349/500)⟩
  data := momentData0000
  roots := ![-1125184415527314263517,221177130654391743352,10828733610374329120,16460526243913287,713933443306298,12578650513947902907,50232914257918624,3211011468675713]
  phase_lower := by decide +kernel
  phase_upper := by decide +kernel
  accepted := by decide +kernel

def leaf0584 : Leaf 80 window where
  rectangle := ⟨(1169/5120),(14633/64000),(87/125),(697/1000)⟩
  data := momentData0000
  roots := ![-1148822585639105224619,204568056922172671206,15936994082398023364,16461209220214717,721623745942632,12578650513947902907,50232914257918624,3211011468675713]
  phase_lower := by decide +kernel
  phase_upper := by decide +kernel
  accepted := by decide +kernel

def leaf0585 : Leaf 80 window where
  rectangle := ⟨(57/250),(1169/5120),(697/1000),(349/500)⟩
  data := momentData0000
  roots := ![-1134018269195886235270,222295563122078920551,10826121432747114784,16485756918398090,713945821902554,12578650513949680930,50232914257918624,3211011468675713]
  phase_lower := by decide +kernel
  phase_upper := by decide +kernel
  accepted := by decide +kernel

def leaf0586 : Leaf 80 window where
  rectangle := ⟨(57/250),(1169/5120),(87/125),(697/1000)⟩
  data := momentData0000
  roots := ![-1157741264232590134896,205575111401793570396,15934358195033645885,16486438543862816,721636031523456,12578650513949680930,50232914257918624,3211011468675713]
  phase_lower := by decide +kernel
  phase_upper := by decide +kernel
  accepted := by decide +kernel

end Erdos513.Certificates.ArithmeticA10Part2Data
