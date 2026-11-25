import Erdos513.Certificates.ArithmeticA3Moments04

/- Original A3 integer rows with proposed endpoint enclosures. All proof
fields below are checked in the Lean kernel; no external computation is trusted. -/
set_option maxHeartbeats 0
set_option maxRecDepth 300000
set_option Elab.async false

namespace Erdos513.Certificates.ArithmeticA3Data
open ArithmeticA3Certificate ArithmeticRows EndpointInterval
open ArithmeticA2Certificate (MomentData)

def leaf0384 : Leaf 80 where
  rectangle := ⟨(7/25),(57/200),(93/160),(3/5)⟩
  data := momentData0133
  roots := ![76517863371144164119,82711976106364712004,27800523256840039785275,25291562928298978732739,53062565357357093807014]
  phase_lower := by decide +kernel
  phase_upper := by decide +kernel
  accepted := by decide +kernel

def leaf0385 : Leaf 80 where
  rectangle := ⟨(7/25),(57/200),(9/16),(93/160)⟩
  data := momentData0133
  roots := ![76517863371144164119,82711976106364712004,27800523256840039785275,25291562928298978732739,53062565357357093807014]
  phase_lower := by decide +kernel
  phase_upper := by decide +kernel
  accepted := by decide +kernel

def leaf0386 : Leaf 80 where
  rectangle := ⟨(7/25),(29/100),(21/40),(9/16)⟩
  data := momentData0132
  roots := ![323528697204083214548,236743298524005327018,16816359698654403838257,15812745123039774588563,71232798693448951943919]
  phase_lower := by decide +kernel
  phase_upper := by decide +kernel
  accepted := by decide +kernel

def leaf0387 : Leaf 80 where
  rectangle := ⟨(7/25),(3/10),(9/20),(21/40)⟩
  data := momentData0131
  roots := ![598901029865343634525,405569579298742478426,21312713562928054340133,9483936357494888326957,75659416687834132200565]
  phase_lower := by decide +kernel
  phase_upper := by decide +kernel
  accepted := by decide +kernel

def leaf0388 : Leaf 80 where
  rectangle := ⟨(3/10),(8/25),(3/8),(9/20)⟩
  data := momentData0134
  roots := ![202473927975759460151702,88919025406565183768,16265805522836546201600,15545574537704232306448,7346961498291574364945]
  phase_lower := by decide +kernel
  phase_upper := by decide +kernel
  accepted := by decide +kernel

def leaf0389 : Leaf 80 where
  rectangle := ⟨(3/10),(8/25),(3/10),(3/8)⟩
  data := momentData0134
  roots := ![202473927975759460151702,88919025406565183768,16265805522836546201600,15545574537704232306448,7346961498291574364945]
  phase_lower := by decide +kernel
  phase_upper := by decide +kernel
  accepted := by decide +kernel

def leaf0390 : Leaf 80 where
  rectangle := ⟨(7/25),(3/10),(3/8),(9/20)⟩
  data := momentData0134
  roots := ![201482744874973762727097,77774122331088565277,16264788767061343088712,15549851645823862040553,7347817123606281558261]
  phase_lower := by decide +kernel
  phase_upper := by decide +kernel
  accepted := by decide +kernel

def leaf0391 : Leaf 80 where
  rectangle := ⟨(7/25),(3/10),(3/10),(3/8)⟩
  data := momentData0134
  roots := ![201482744874973762727097,77774122331088565277,16264788767061343088712,15549851645823862040553,7347817123606281558261]
  phase_lower := by decide +kernel
  phase_upper := by decide +kernel
  accepted := by decide +kernel

def leaf0392 : Leaf 80 where
  rectangle := ⟨(7/25),(8/25),(3/20),(3/10)⟩
  data := momentData0128
  roots := ![199139047975966955539451,100430318464327120541,11118098236423801712563,21331117462369378413240,14561954125864507933800]
  phase_lower := by decide +kernel
  phase_upper := by decide +kernel
  accepted := by decide +kernel

def leaf0393 : Leaf 80 where
  rectangle := ⟨(7/25),(8/25),0,(3/20)⟩
  data := momentData0128
  roots := ![199139047975966955539451,100430318464327120541,11118098236423801712563,21331117462369378413240,14561954125864507933800]
  phase_lower := by decide +kernel
  phase_upper := by decide +kernel
  accepted := by decide +kernel

end Erdos513.Certificates.ArithmeticA3Data
