import Erdos513.Certificates.ArithmeticA10Part0Moments

/- Original A10 rows, Howe--Huffman--Kohlmeyer--Kruer, Hexagon 2611.00583v1.
AI-assisted certificate generation. Every proof field is kernel checked;
the external arithmetic only proposes witnesses. -/
set_option maxHeartbeats 0
set_option maxRecDepth 300000
set_option Elab.async false

namespace Erdos513.Certificates.ArithmeticA10Part0Data
open ArithmeticWindowCertificate ArithmeticRows EndpointInterval
open ArithmeticGroupedMoments

def leaf0096 : Leaf 80 window where
  rectangle := ⟨(43/200),(57/250),(5209/8000),(20853/32000)⟩
  data := momentData0002
  roots := ![1604783612923600354573,-48286223276871144691,-637213318261712308,-4870278605582,-24995100942739,51914013532444255,14794470648429283,128483003027007]
  phase_lower := by decide +kernel
  phase_upper := by decide +kernel
  accepted := by decide +kernel

def leaf0097 : Leaf 80 window where
  rectangle := ⟨(43/200),(57/250),(20853/32000),(2087/3200)⟩
  data := momentData0002
  roots := ![1885474226827008843671,-62452718275723630108,-834705267242070176,-4619196059426,-32436085414976,51914013532444255,14794470648429283,128483003027007]
  phase_lower := by decide +kernel
  phase_upper := by decide +kernel
  accepted := by decide +kernel

def leaf0098 : Leaf 80 window where
  rectangle := ⟨(43/200),(57/250),(10401/16000),(5209/8000)⟩
  data := momentData0002
  roots := ![1360003322107938915860,-12468566391747873118,-92339777481827863,-4857758385830,-3413508762699,51914013532444255,14794470648429283,128483003027007]
  phase_lower := by decide +kernel
  phase_upper := by decide +kernel
  accepted := by decide +kernel

def leaf0099 : Leaf 80 window where
  rectangle := ⟨(43/200),(57/250),(649/1000),(10401/16000)⟩
  data := momentData0002
  roots := ![798193811215181946143,47783823697696762793,2731943720690107307,-5358926893310,2791173259469359,51914013532444255,14794470648429283,128483003027007]
  phase_lower := by decide +kernel
  phase_upper := by decide +kernel
  accepted := by decide +kernel

def leaf0100 : Leaf 80 window where
  rectangle := ⟨(43/200),(57/250),(207/320),(10367/16000)⟩
  data := momentData0002
  roots := ![-226823590094156514294,218349928797745340458,9869462877064947660,-6361686925116,10036405444662553,51914013532444255,14794470648429283,128483003027007]
  phase_lower := by decide +kernel
  phase_upper := by decide +kernel
  accepted := by decide +kernel

def leaf0101 : Leaf 80 window where
  rectangle := ⟨(43/200),(57/250),(10367/16000),(649/1000)⟩
  data := momentData0002
  roots := ![235841755926835522048,133026174511585841550,6298376827011650520,-5860246049796,6412115735627463,51914013532444255,14794470648429283,128483003027007]
  phase_lower := by decide +kernel
  phase_upper := by decide +kernel
  accepted := by decide +kernel

def leaf0102 : Leaf 80 window where
  rectangle := ⟨(43/200),(57/250),(2579/4000),(10333/16000)⟩
  data := momentData0002
  roots := ![-1008711167373650490573,389234830654598687402,17025098606641763989,-7364817382230,17293858801385254,51914013532444255,14794470648429283,128483003027007]
  phase_lower := by decide +kernel
  phase_upper := by decide +kernel
  accepted := by decide +kernel

def leaf0103 : Leaf 80 window where
  rectangle := ⟨(43/200),(57/250),(10333/16000),(207/320)⟩
  data := momentData0002
  roots := ![-617584344276065161547,303753384847827991590,13445078268776883046,-6863220442970,13663750866819787,51914013532444255,14794470648429283,128483003027007]
  phase_lower := by decide +kernel
  phase_upper := by decide +kernel
  accepted := by decide +kernel

def leaf0104 : Leaf 80 window where
  rectangle := ⟨(43/200),(57/250),(5141/8000),(10299/16000)⟩
  data := momentData0002
  roots := ![-1792049208198299518735,560424792044880867288,24197852583717333286,-8368083924312,24561181114721963,51914013532444255,14794470648429283,128483003027007]
  phase_lower := by decide +kernel
  phase_upper := by decide +kernel
  accepted := by decide +kernel

def leaf0105 : Leaf 80 window where
  rectangle := ⟨(43/200),(57/250),(10299/16000),(2579/4000)⟩
  data := momentData0002
  roots := ![-1400200611822233806458,474792543916851246349,20609398703721763234,-7866448378269,20926434385732957,51914013532444255,14794470648429283,128483003027007]
  phase_lower := by decide +kernel
  phase_upper := by decide +kernel
  accepted := by decide +kernel

def leaf0106 : Leaf 80 window where
  rectangle := ⟨(43/200),(57/250),(1281/2000),(2053/3200)⟩
  data := momentData0002
  roots := ![-2576809869549886974034,731905911133718089930,31386713853364294211,-9371249936819,31835993892325385,51914013532444255,14794470648429283,128483003027007]
  phase_lower := by decide +kernel
  phase_upper := by decide +kernel
  accepted := by decide +kernel

def leaf0107 : Leaf 80 window where
  rectangle := ⟨(43/200),(57/250),(2053/3200),(5141/8000)⟩
  data := momentData0002
  roots := ![-2184253465186944299883,646129832166516591685,27790333483108044232,-8869694372806,28197800860444454,51914013532444255,14794470648429283,128483003027007]
  phase_lower := by decide +kernel
  phase_upper := by decide +kernel
  accepted := by decide +kernel

def leaf0108 : Leaf 80 window where
  rectangle := ⟨(43/200),(57/250),(10231/16000),(1281/2000)⟩
  data := momentData0002
  roots := ![-2969714886094044934661,817751265529741085014,34986865363230339130,-9872720691462,35475458897574438,51914013532444255,14794470648429283,128483003027007]
  phase_lower := by decide +kernel
  phase_upper := by decide +kernel
  accepted := by decide +kernel

def leaf0109 : Leaf 80 window where
  rectangle := ⟨(43/200),(57/250),(5107/8000),(10231/16000)⟩
  data := momentData0002
  roots := ![-3362964957640682906560,903664121676875723229,38590658901079085678,-10374076575334,39115893001990850,51914013532444255,14794470648429283,128483003027007]
  phase_lower := by decide +kernel
  phase_upper := by decide +kernel
  accepted := by decide +kernel

def leaf0110 : Leaf 80 window where
  rectangle := ⟨(43/200),(57/250),(10197/16000),(5107/8000)⟩
  data := momentData0002
  roots := ![-3756556504995139883723,989642695644762197618,42197964577339088920,-10875287391988,42756991791121707,51914013532444255,14794470648429283,128483003027007]
  phase_lower := by decide +kernel
  phase_upper := by decide +kernel
  accepted := by decide +kernel

def leaf0111 : Leaf 80 window where
  rectangle := ⟨(43/200),(57/250),(509/800),(10197/16000)⟩
  data := momentData0002
  roots := ![-4150485926917140090714,1075685193259287925464,45808651726994193038,-11376322811430,46398449331774208,51914013532444255,14794470648429283,128483003027007]
  phase_lower := by decide +kernel
  phase_upper := by decide +kernel
  accepted := by decide +kernel

def leaf0112 : Leaf 80 window where
  rectangle := ⟨(43/200),(57/250),(10163/16000),(509/800)⟩
  data := momentData0002
  roots := ![-4544749600091693830866,1161789810112070576236,49422588912156250904,-11877152371631,50039958193882380,51914013532444255,14794470648429283,128483003027007]
  phase_lower := by decide +kernel
  phase_upper := by decide +kernel
  accepted := by decide +kernel

def leaf0113 : Leaf 80 window where
  rectangle := ⟨(43/200),(57/250),(5073/8000),(10163/16000)⟩
  data := momentData0002
  roots := ![-4939343879100594100095,1247954731570531241032,53039643924711355225,-12377745480071,53681209472728648,51914013532444255,14794470648429283,128483003027007]
  phase_lower := by decide +kernel
  phase_upper := by decide +kernel
  accepted := by decide +kernel

def leaf0114 : Leaf 80 window where
  rectangle := ⟨(43/200),(57/250),(10129/16000),(5073/8000)⟩
  data := momentData0002
  roots := ![-5334265096394514860240,1334178132788562028868,56659683789040010999,-12878071415303,57321892811520644,51914013532444255,14794470648429283,128483003027007]
  phase_lower := by decide +kernel
  phase_upper := by decide +kernel
  accepted := by decide +kernel

def leaf0115 : Leaf 80 window where
  rectangle := ⟨(43/200),(57/250),(79/125),(10129/16000)⟩
  data := momentData0002
  roots := ![-5729509562265716880745,1420458178717792368771,60282574764811675895,-13378099328544,60961696424323569,51914013532444255,14794470648429283,128483003027007]
  phase_lower := by decide +kernel
  phase_upper := by decide +kernel
  accepted := by decide +kernel

end Erdos513.Certificates.ArithmeticA10Part0Data
