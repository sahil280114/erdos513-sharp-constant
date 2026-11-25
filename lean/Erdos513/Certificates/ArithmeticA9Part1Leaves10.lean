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

def leaf0320 : Leaf 80 window where
  rectangle := ⟨(2213/10240),(2771/12800),(101/160),(79/125)⟩
  data := momentData0001
  roots := ![-488871901282620387125,-17182932916671364548,1159128843375990809,293631688737199365134,8313518334412227442,71333674499595385,204142329892053]
  phase_lower := by decide +kernel
  phase_upper := by decide +kernel
  accepted := by decide +kernel

def leaf0321 : Leaf 80 window where
  rectangle := ⟨(2213/10240),(2771/12800),(1261/2000),(101/160)⟩
  data := momentData0001
  roots := ![-484689867160769722067,-17106836639494313647,1157785207087904825,293626686648618823400,8313518334412227442,71333674499595385,204142329892053]
  phase_lower := by decide +kernel
  phase_upper := by decide +kernel
  accepted := by decide +kernel

def leaf0322 : Leaf 80 window where
  rectangle := ⟨(5523/25600),(2213/10240),(101/160),(79/125)⟩
  data := momentData0001
  roots := ![-495645305052299606391,-17399077298976483406,1172318423867523344,293631678532723753138,8313518345782081710,71333674491121646,204142329892053]
  phase_lower := by decide +kernel
  phase_upper := by decide +kernel
  accepted := by decide +kernel

def leaf0323 : Leaf 80 window where
  rectangle := ⟨(5523/25600),(2213/10240),(1261/2000),(101/160)⟩
  data := momentData0001
  roots := ![-491444690555635423495,-17322024481726521197,1170958549031731890,293626676444082818219,8313518345782081710,71333674491121646,204142329892053]
  phase_lower := by decide +kernel
  phase_upper := by decide +kernel
  accepted := by decide +kernel

def leaf0324 : Leaf 80 window where
  rectangle := ⟨(5523/25600),(2771/12800),(629/1000),(1261/2000)⟩
  data := momentData0001
  roots := ![-460525498354619815934,-16923746491271665571,1177085934746937727,295395603668997164135,8313518345782081710,71333674499595385,204142329892053]
  phase_lower := by decide +kernel
  phase_upper := by decide +kernel
  accepted := by decide +kernel

def leaf0325 : Leaf 80 window where
  rectangle := ⟨(11027/51200),(5523/25600),(101/160),(79/125)⟩
  data := momentData0001
  roots := ![-502407100381788567364,-17614480663260370260,1185440105439912981,293631668398096452949,8313518357054433951,71333674499595385,204142329892053]
  phase_lower := by decide +kernel
  phase_upper := by decide +kernel
  accepted := by decide +kernel

def leaf0326 : Leaf 80 window where
  rectangle := ⟨(11027/51200),(5523/25600),(1261/2000),(101/160)⟩
  data := momentData0001
  roots := ![-498187937409352283835,-17536474585261861283,1184064075367591778,293626666309395651280,8313518357054433951,71333674499595385,204142329892053]
  phase_lower := by decide +kernel
  phase_upper := by decide +kernel
  accepted := by decide +kernel

def leaf0327 : Leaf 80 window where
  rectangle := ⟨(43/200),(11027/51200),(101/160),(79/125)⟩
  data := momentData0001
  roots := ![-509157287271087270045,-17829144281938992525,1198494121519432836,293631658332958270696,8313518368230083959,71333674499595385,204142329892053]
  phase_lower := by decide +kernel
  phase_upper := by decide +kernel
  accepted := by decide +kernel

def leaf0328 : Leaf 80 window where
  rectangle := ⟨(43/200),(11027/51200),(1261/2000),(101/160)⟩
  data := momentData0001
  roots := ![-504919607721920303089,-17750188216885358815,1197102019236320870,293626656244198125419,8313518368230083959,71333674499595385,204142329892053]
  phase_lower := by decide +kernel
  phase_upper := by decide +kernel
  accepted := by decide +kernel

def leaf0329 : Leaf 80 window where
  rectangle := ⟨(43/200),(5523/25600),(629/1000),(1261/2000)⟩
  data := momentData0001
  roots := ![-473977964832142312566,-17348805191583497982,1203315216735382658,295395583116838754652,8313518368230083959,71333674499595385,204142329892053]
  phase_lower := by decide +kernel
  phase_upper := by decide +kernel
  accepted := by decide +kernel

def leaf0330 : Leaf 80 window where
  rectangle := ⟨(5523/25600),(2771/12800),(251/400),(629/1000)⟩
  data := momentData0001
  roots := ![-451819677475959699906,-16769959664319016499,1174311913312408466,295374713268662787902,8313518345782081710,71333674499595385,204142329892053]
  phase_lower := by decide +kernel
  phase_upper := by decide +kernel
  accepted := by decide +kernel

def leaf0331 : Leaf 80 window where
  rectangle := ⟨(5523/25600),(2771/12800),(313/500),(251/400)⟩
  data := momentData0001
  roots := ![-442923014687618897080,-16615262479086290116,1171447888415245026,295353025223120996400,8313518345782081710,71333674499595385,204142329892053]
  phase_lower := by decide +kernel
  phase_upper := by decide +kernel
  accepted := by decide +kernel

def leaf0332 : Leaf 80 window where
  rectangle := ⟨(43/200),(5523/25600),(251/400),(629/1000)⟩
  data := momentData0001
  roots := ![-465197390969386611592,-17191158282183675902,1200473549187676558,295374692716115841395,8313518368230083959,71333674499595385,204142329892053]
  phase_lower := by decide +kernel
  phase_upper := by decide +kernel
  accepted := by decide +kernel

def leaf0333 : Leaf 80 window where
  rectangle := ⟨(43/200),(5523/25600),(313/500),(251/400)⟩
  data := momentData0001
  roots := ![-456225626300969143708,-17032578153068453406,1197539865357495917,295353004670266776919,8313518368230083959,71333674499595385,204142329892053]
  phase_lower := by decide +kernel
  phase_upper := by decide +kernel
  accepted := by decide +kernel

def leaf0334 : Leaf 80 window where
  rectangle := ⟨(2771/12800),(279/1280),(623/1000),(313/500)⟩
  data := momentData0001
  roots := ![-366703465962561894884,-15418378505859216690,1157342426230542743,298909170608522412864,8313518322944434895,71333674499595385,204142329892053]
  phase_lower := by decide +kernel
  phase_upper := by decide +kernel
  accepted := by decide +kernel

def leaf0335 : Leaf 80 window where
  rectangle := ⟨(2771/12800),(279/1280),(31/50),(623/1000)⟩
  data := momentData0001
  roots := ![-347840149350224000612,-15118709495069540963,1151546358428334876,299112165255391863503,8313518322944434895,71333674499595385,204142329892053]
  phase_lower := by decide +kernel
  phase_upper := by decide +kernel
  accepted := by decide +kernel

def leaf0336 : Leaf 80 window where
  rectangle := ⟨(43/200),(2771/12800),(623/1000),(313/500)⟩
  data := momentData0001
  roots := ![-393258606942580792244,-16242801958385208155,1210122804913947980,298909129078239124388,8313518368230083959,71333674508069124,204142329892053]
  phase_lower := by decide +kernel
  phase_upper := by decide +kernel
  accepted := by decide +kernel

def leaf0337 : Leaf 80 window where
  rectangle := ⟨(43/200),(2771/12800),(31/50),(623/1000)⟩
  data := momentData0001
  roots := ![-374089354334998177667,-15927117914474543227,1204020819812819951,299112123665815022021,8313518368230083959,71333674508069124,204142329892053]
  phase_lower := by decide +kernel
  phase_upper := by decide +kernel
  accepted := by decide +kernel

end Erdos513.Certificates.ArithmeticA9Part1Data
