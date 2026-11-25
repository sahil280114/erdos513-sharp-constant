import Erdos513.Certificates.ArithmeticA9Part1Moments

/- Original A9 rows, Howe--Huffman--Kohlmeyer--Kruer, Hexagon 2611.00583v1.
AI-assisted certificate generation. Every proof field is kernel checked;
the external arithmetic only proposes witnesses. -/
set_option maxHeartbeats 0
set_option maxRecDepth 300000
set_option Elab.async false

namespace Erdos513.Certificates.ArithmeticA9Part1Data
open ArithmeticWindowCertificate ArithmeticRows EndpointInterval
open ArithmeticGroupedMoments

def leaf0128 : Leaf 80 window where
  rectangle := ⟨(1249/5120),(12509/51200),(1261/2000),(101/160)⟩
  data := momentData0000
  roots := ![-240452706818687318494,-9745880505000604011,983886875274095077,285678644392202515232,8103247051925090467,69855204554454095,199793697693034]
  phase_lower := by decide +kernel
  phase_upper := by decide +kernel
  accepted := by decide +kernel

def leaf0129 : Leaf 80 window where
  rectangle := ⟨(1249/5120),(783/3200),(629/1000),(1261/2000)⟩
  data := momentData0000
  roots := ![-212972038962839335297,-9322526434808880231,988725050527506983,287766438146569390298,8103247051953287432,69855204563107179,199793697693034]
  phase_lower := by decide +kernel
  phase_upper := by decide +kernel
  accepted := by decide +kernel

def leaf0130 : Leaf 80 window where
  rectangle := ⟨(12471/51200),(1249/5120),(101/160),(79/125)⟩
  data := momentData0000
  roots := ![-248567046727287055916,-10002985686629832163,1003970622997643286,285679543027095953540,8103247058085679918,69855204554454095,199793697693034]
  phase_lower := by decide +kernel
  phase_upper := by decide +kernel
  accepted := by decide +kernel

def leaf0131 : Leaf 80 window where
  rectangle := ⟨(12471/51200),(1249/5120),(1261/2000),(101/160)⟩
  data := momentData0000
  roots := ![-245208592189312755396,-9932615767784210413,1001517429354734569,285678617558656248133,8103247058085679918,69855204554454095,199793697693034]
  phase_lower := by decide +kernel
  phase_upper := by decide +kernel
  accepted := by decide +kernel

def leaf0132 : Leaf 80 window where
  rectangle := ⟨(3113/12800),(12471/51200),(101/160),(79/125)⟩
  data := momentData0000
  roots := ![-253333922541346004282,-10190456443102827797,1021564865472162166,285679516356074703082,8103247064199498208,69855204545801012,199793697693034]
  phase_lower := by decide +kernel
  phase_upper := by decide +kernel
  accepted := by decide +kernel

def leaf0133 : Leaf 80 window where
  rectangle := ⟨(3113/12800),(12471/51200),(1261/2000),(101/160)⟩
  data := momentData0000
  roots := ![-249957258513291757787,-10118784095947386990,1019067567216589339,285678590887865636427,8103247064199498208,69855204545801012,199793697693034]
  phase_lower := by decide +kernel
  phase_upper := by decide +kernel
  accepted := by decide +kernel

def leaf0134 : Leaf 80 window where
  rectangle := ⟨(3113/12800),(1249/5120),(629/1000),(1261/2000)⟩
  data := momentData0000
  roots := ![-222451454176780490330,-9690679911985446473,1023959591473575878,287766383888081837287,8103247064227247603,69855204554454095,199793697693034]
  phase_lower := by decide +kernel
  phase_upper := by decide +kernel
  accepted := by decide +kernel

def leaf0135 : Leaf 80 window where
  rectangle := ⟨(3113/12800),(783/3200),(313/500),(629/1000)⟩
  data := momentData0000
  roots := ![-167022937908827667350,-8847773577121675839,1033980767237838370,291945025862741438942,8103247064283417749,69855204571760262,199793697693034]
  phase_lower := by decide +kernel
  phase_upper := by decide +kernel
  accepted := by decide +kernel

def leaf0136 : Leaf 80 window where
  rectangle := ⟨(4977/20480),(3113/12800),(101/160),(79/125)⟩
  data := momentData0000
  roots := ![-260283541039127658295,-10412974275500986353,1029082850447656362,285679488384789776153,8103247067225151984,69855204537147929,199793697693034]
  phase_lower := by decide +kernel
  phase_upper := by decide +kernel
  accepted := by decide +kernel

def leaf0137 : Leaf 80 window where
  rectangle := ⟨(12433/51200),(4977/20480),(101/160),(79/125)⟩
  data := momentData0000
  roots := ![-262658965286189931945,-10506156755726252581,1037832609659804078,285679475195273927201,8103247070253118209,69855204537147929,199793697693034]
  phase_lower := by decide +kernel
  phase_upper := by decide +kernel
  accepted := by decide +kernel

def leaf0138 : Leaf 80 window where
  rectangle := ⟨(12433/51200),(3113/12800),(1261/2000),(101/160)⟩
  data := momentData0000
  roots := ![-254698705790624325669,-10304386351414560858,1036537533760981613,285678564379089173914,8103247070266769121,69855204537147929,199793697693034]
  phase_lower := by decide +kernel
  phase_upper := by decide +kernel
  accepted := by decide +kernel

def leaf0139 : Leaf 80 window where
  rectangle := ⟨(6207/25600),(12433/51200),(101/160),(79/125)⟩
  data := momentData0001
  roots := ![36180331751913075500,946872738483795599,34184123938867749,293632615583688251077,8313517232563659832,71333674338594352,204142329892053]
  phase_lower := by decide +kernel
  phase_upper := by decide +kernel
  accepted := by decide +kernel

def leaf0140 : Leaf 80 window where
  rectangle := ⟨(6207/25600),(12433/51200),(1261/2000),(101/160)⟩
  data := momentData0000
  roots := ![-259432934021310459040,-10489423396110159134,1053927573515750759,285678538031587609996,8103247076287940228,69855204528494845,199793697693034]
  phase_lower := by decide +kernel
  phase_upper := by decide +kernel
  accepted := by decide +kernel

def leaf0141 : Leaf 80 window where
  rectangle := ⟨(6207/25600),(3113/12800),(629/1000),(1261/2000)⟩
  data := momentData0000
  roots := ![-231902154245877721849,-10056602679208436911,1058872882175242205,287766330285689881463,8103247076315242052,69855204537147929,199793697693034]
  phase_lower := by decide +kernel
  phase_upper := by decide +kernel
  accepted := by decide +kernel

def leaf0142 : Leaf 80 window where
  rectangle := ⟨(1547/6400),(6207/25600),(1261/2000),(79/125)⟩
  data := momentData0001
  roots := ![54826751531429104189,-133916973746326813,73716212290931943,295416619570574719843,8313517272846973850,71333674338594352,204142329892053]
  phase_lower := by decide +kernel
  phase_upper := by decide +kernel
  accepted := by decide +kernel

def leaf0143 : Leaf 80 window where
  rectangle := ⟨(1547/6400),(6207/25600),(629/1000),(1261/2000)⟩
  data := momentData0001
  roots := ![64208689248588580154,-132621743934815448,73789569960816738,295396523891521466404,8313517272846973850,71333674338594352,204142329892053]
  phase_lower := by decide +kernel
  phase_upper := by decide +kernel
  accepted := by decide +kernel

def leaf0144 : Leaf 80 window where
  rectangle := ⟨(1547/6400),(3113/12800),(313/500),(629/1000)⟩
  data := momentData0001
  roots := ![162747227717214488304,2988956395048595235,79154935885510920,298918611976747940752,8313517272846973850,71333674347068090,204142329892053]
  phase_lower := by decide +kernel
  phase_upper := by decide +kernel
  accepted := by decide +kernel

def leaf0145 : Leaf 80 window where
  rectangle := ⟨(3113/12800),(783/3200),(31/50),(623/1000)⟩
  data := momentData0001
  roots := ![253188789316624886065,11076106079351535373,76472794776079703,299113134348485027215,8313517191659197370,71333674338594352,204142329892053]
  phase_lower := by decide +kernel
  phase_upper := by decide +kernel
  accepted := by decide +kernel

def leaf0146 : Leaf 80 window where
  rectangle := ⟨(3113/12800),(783/3200),(623/1000),(313/500)⟩
  data := momentData0001
  roots := ![231981417596488523878,11097681757064740559,75292014900097516,298910138349259898836,8313517191659197370,71333674338594352,204142329892053]
  phase_lower := by decide +kernel
  phase_upper := by decide +kernel
  accepted := by decide +kernel

def leaf0147 : Leaf 80 window where
  rectangle := ⟨(1547/6400),(3113/12800),(31/50),(623/1000)⟩
  data := momentData0001
  roots := ![205116954893440281079,2976552288310686401,80055812299899607,299113068211166876398,8313517272846973850,71333674347068090,204142329892053]
  phase_lower := by decide +kernel
  phase_upper := by decide +kernel
  accepted := by decide +kernel

def leaf0148 : Leaf 80 window where
  rectangle := ⟨(1547/6400),(3113/12800),(623/1000),(313/500)⟩
  data := momentData0001
  roots := ![183348870610683974070,2983010854740946825,79616486811875885,298910072302816803195,8313517272846973850,71333674347068090,204142329892053]
  phase_lower := by decide +kernel
  phase_upper := by decide +kernel
  accepted := by decide +kernel

def leaf0149 : Leaf 80 window where
  rectangle := ⟨(6169/25600),(1547/6400),(1261/2000),(79/125)⟩
  data := momentData0001
  roots := ![30109441423718157337,-672159970020427609,110723871864938713,295416587209592428608,8313517312516410278,71333674347068090,204142329892053]
  phase_lower := by decide +kernel
  phase_upper := by decide +kernel
  accepted := by decide +kernel

def leaf0150 : Leaf 80 window where
  rectangle := ⟨(6169/25600),(1547/6400),(629/1000),(1261/2000)⟩
  data := momentData0001
  roots := ![39627385999869160296,-666049854672806106,110705052870053036,295396491529712262763,8313517312516410278,71333674347068090,204142329892053]
  phase_lower := by decide +kernel
  phase_upper := by decide +kernel
  accepted := by decide +kernel

def leaf0151 : Leaf 80 window where
  rectangle := ⟨(123/512),(6169/25600),(1261/2000),(79/125)⟩
  data := momentData0001
  roots := ![5467764271162018722,-1207061976497812118,147391050672975393,295416555243620625215,8313517351579748929,71333674355541829,204142329892053]
  phase_lower := by decide +kernel
  phase_upper := by decide +kernel
  accepted := by decide +kernel

def leaf0152 : Leaf 80 window where
  rectangle := ⟨(123/512),(6169/25600),(629/1000),(1261/2000)⟩
  data := momentData0001
  roots := ![15121298241258720260,-1196166355247946748,147280897997280418,295396459562925870386,8313517351579748929,71333674355541829,204142329892053]
  phase_lower := by decide +kernel
  phase_upper := by decide +kernel
  accepted := by decide +kernel

def leaf0153 : Leaf 80 window where
  rectangle := ⟨(123/512),(1547/6400),(313/500),(629/1000)⟩
  data := momentData0001
  roots := ![113857250677630009989,-650127726173717597,152953071879560752,298918545502016031557,8313517351579748929,71333674364015568,204142329892053]
  phase_lower := by decide +kernel
  phase_upper := by decide +kernel
  accepted := by decide +kernel

def leaf0154 : Leaf 80 window where
  rectangle := ⟨(6131/25600),(123/512),(1261/2000),(79/125)⟩
  data := momentData0001
  roots := ![-11705397374146674885,-1738679229030535870,183719843490244984,295416523669031957687,8313517390044260656,71333674355541829,204142329892053]
  phase_lower := by decide +kernel
  phase_upper := by decide +kernel
  accepted := by decide +kernel

def leaf0155 : Leaf 80 window where
  rectangle := ⟨(6131/25600),(123/512),(629/1000),(1261/2000)⟩
  data := momentData0001
  roots := ![-5705867952181034165,-1723027488528227047,183519194962477587,295396427987534803520,8313517390044260656,71333674355541829,204142329892053]
  phase_lower := by decide +kernel
  phase_upper := by decide +kernel
  accepted := by decide +kernel

def leaf0156 : Leaf 80 window where
  rectangle := ⟨(191/800),(6131/25600),(1261/2000),(79/125)⟩
  data := momentData0001
  roots := ![-26715649425846156197,-2267021844306362713,219712338628096614,295416492482221349611,8313517427917361727,71333674364015568,204142329892053]
  phase_lower := by decide +kernel
  phase_upper := by decide +kernel
  accepted := by decide +kernel

def leaf0157 : Leaf 80 window where
  rectangle := ⟨(191/800),(6131/25600),(629/1000),(1261/2000)⟩
  data := momentData0001
  roots := ![-20633528558292554406,-2246643280695040843,219422026937580805,295396396799933852931,8313517427917361727,71333674364015568,204142329892053]
  phase_lower := by decide +kernel
  phase_upper := by decide +kernel
  accepted := by decide +kernel

def leaf0158 : Leaf 80 window where
  rectangle := ⟨(191/800),(123/512),(313/500),(629/1000)⟩
  data := momentData0001
  roots := ![65265425364321717396,-1684158729789213377,225567413514039492,298918480640183285521,8313517427917361727,71333674372489306,204142329892053]
  phase_lower := by decide +kernel
  phase_upper := by decide +kernel
  accepted := by decide +kernel

def leaf0159 : Leaf 80 window where
  rectangle := ⟨(123/512),(1547/6400),(623/1000),(313/500)⟩
  data := momentData0001
  roots := ![135011086848124162938,-637724483078241085,153011298415801040,298910007849049951457,8313517351579748929,71333674364015568,204142329892053]
  phase_lower := by decide +kernel
  phase_upper := by decide +kernel
  accepted := by decide +kernel

end Erdos513.Certificates.ArithmeticA9Part1Data
