import Erdos513.Certificates.ArithmeticA5Moments12

/- Original A5 integer rows with proposed endpoint enclosures. All proof
fields below are checked in the Lean kernel; no external computation is trusted. -/
set_option maxHeartbeats 0
set_option maxRecDepth 300000
set_option Elab.async false

namespace Erdos513.Certificates.ArithmeticA5Data
open ArithmeticA5Certificate ArithmeticRows EndpointInterval
open ArithmeticGroupedMoments

def leaf0640 : Leaf 80 where
  rectangle := ⟨(59/200),(123/400),(19/25),(79/100)⟩
  data := momentData0203
  roots := ![7454393535384844141697,37768061436617672164,521004833606415853,8987680363469858,39873401095110797169]
  phase_lower := by decide +kernel
  phase_upper := by decide +kernel
  accepted := by decide +kernel

def leaf0641 : Leaf 80 where
  rectangle := ⟨(27/100),(59/200),(41/50),(22/25)⟩
  data := momentData0204
  roots := ![12040112735515257862817,75540539226641811626,772222480343355450,437872400285510876532,48020281867307479268]
  phase_lower := by decide +kernel
  phase_upper := by decide +kernel
  accepted := by decide +kernel

def leaf0642 : Leaf 80 where
  rectangle := ⟨(113/400),(59/200),(79/100),(41/50)⟩
  data := momentData0205
  roots := ![6107356174742695860159,36120258176968365424,449434650047618645,4718201949137146,40091813813103831200]
  phase_lower := by decide +kernel
  phase_upper := by decide +kernel
  accepted := by decide +kernel

def leaf0643 : Leaf 80 where
  rectangle := ⟨(113/400),(59/200),(19/25),(79/100)⟩
  data := momentData0205
  roots := ![7482703182192140684509,36293705209006098362,449434650047618645,4718201949137146,40091813813103831200]
  phase_lower := by decide +kernel
  phase_upper := by decide +kernel
  accepted := by decide +kernel

def leaf0644 : Leaf 80 where
  rectangle := ⟨(27/100),(113/400),(79/100),(41/50)⟩
  data := momentData0206
  roots := ![6324841874061394013144,37486970068395434452,377782806905066493,333667309727043092949,46399211518881500099]
  phase_lower := by decide +kernel
  phase_upper := by decide +kernel
  accepted := by decide +kernel

def leaf0645 : Leaf 80 where
  rectangle := ⟨(221/800),(113/400),(19/25),(79/100)⟩
  data := momentData0205
  roots := ![6629896471017051912540,67647791160327260396,776106471763220430,7175941474755767,40091812588473698947]
  phase_lower := by decide +kernel
  phase_upper := by decide +kernel
  accepted := by decide +kernel

def leaf0646 : Leaf 80 where
  rectangle := ⟨(27/100),(221/800),(31/40),(79/100)⟩
  data := momentData0207
  roots := ![3207898915930696952299,17850429831434566919,198192004013500981,238669663541302231838,44441842390192813083]
  phase_lower := by decide +kernel
  phase_upper := by decide +kernel
  accepted := by decide +kernel

def leaf0647 : Leaf 80 where
  rectangle := ⟨(27/100),(221/800),(19/25),(31/40)⟩
  data := momentData0207
  roots := ![3841520224959111426732,17873629555561416135,198192004013500981,238669663541302231838,44441842390192813083]
  phase_lower := by decide +kernel
  phase_upper := by decide +kernel
  accepted := by decide +kernel

end Erdos513.Certificates.ArithmeticA5Data
