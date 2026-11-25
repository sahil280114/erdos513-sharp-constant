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

def leaf0064 : Leaf 80 window where
  rectangle := ⟨(821/3200),(3303/12800),(313/500),(629/1000)⟩
  data := momentData0000
  roots := ![11468188741962771835,-2058001487175245437,346645943999339596,291946138938636787145,8103246812641383320,69855204865965096,199793697693034]
  phase_lower := by decide +kernel
  phase_upper := by decide +kernel
  accepted := by decide +kernel

def leaf0065 : Leaf 80 window where
  rectangle := ⟨(821/3200),(1661/6400),(31/50),(313/500)⟩
  data := momentData0000
  roots := ![191766857401336544170,-810633147713278676,363904127462767091,300308331812893648971,8103246812791095786,69855204917883597,199793697693034]
  phase_lower := by decide +kernel
  phase_upper := by decide +kernel
  accepted := by decide +kernel

def leaf0066 : Leaf 80 window where
  rectangle := ⟨(6549/25600),(821/3200),(1261/2000),(79/125)⟩
  data := momentData0000
  roots := ![-62985603368332972250,-3170829944552556042,381309589630049086,287771274968082982807,8103246828367905760,69855204822699680,199793697693034]
  phase_lower := by decide +kernel
  phase_upper := by decide +kernel
  accepted := by decide +kernel

def leaf0067 : Leaf 80 window where
  rectangle := ⟨(6549/25600),(821/3200),(629/1000),(1261/2000)⟩
  data := momentData0000
  roots := ![-57396135841007257186,-3123162855609452956,379660915770189575,287767400523862189097,8103246828367905760,69855204822699680,199793697693034]
  phase_lower := by decide +kernel
  phase_upper := by decide +kernel
  accepted := by decide +kernel

def leaf0068 : Leaf 80 window where
  rectangle := ⟨(653/2560),(6549/25600),(1261/2000),(79/125)⟩
  data := momentData0000
  roots := ![-73001116363849969780,-3581371920214780133,422161268325187800,287771209368120314984,8103246843940090806,69855204796740430,199793697693034]
  phase_lower := by decide +kernel
  phase_upper := by decide +kernel
  accepted := by decide +kernel

def leaf0069 : Leaf 80 window where
  rectangle := ⟨(653/2560),(6549/25600),(629/1000),(1261/2000)⟩
  data := momentData0000
  roots := ![-67334993372451188406,-3527929590491241738,420306719818108039,287767334926115245050,8103246843940090806,69855204796740430,199793697693034]
  phase_lower := by decide +kernel
  phase_upper := by decide +kernel
  accepted := by decide +kernel

def leaf0070 : Leaf 80 window where
  rectangle := ⟨(653/2560),(821/3200),(313/500),(629/1000)⟩
  data := momentData0000
  roots := ![-12764465069275186041,-2848211129390969002,428538091254164988,291946003354349854229,8103246844011329173,69855204822699680,199793697693034]
  phase_lower := by decide +kernel
  phase_upper := by decide +kernel
  accepted := by decide +kernel

def leaf0071 : Leaf 80 window where
  rectangle := ⟨(6511/25600),(653/2560),(1261/2000),(79/125)⟩
  data := momentData0000
  roots := ![-82987691873717820868,-3989541309914063679,462657761216955197,287771144524794177307,8103246859287446041,69855204788087346,199793697693034]
  phase_lower := by decide +kernel
  phase_upper := by decide +kernel
  accepted := by decide +kernel

def leaf0072 : Leaf 80 window where
  rectangle := ⟨(6511/25600),(653/2560),(629/1000),(1261/2000)⟩
  data := momentData0000
  roots := ![-77245135759051196114,-3930357156778512401,460599121216086269,287767270084982954851,8103246859287446041,69855204788087346,199793697693034]
  phase_lower := by decide +kernel
  phase_upper := by decide +kernel
  accepted := by decide +kernel

def leaf0073 : Leaf 80 window where
  rectangle := ⟨(1623/6400),(6511/25600),(1261/2000),(79/125)⟩
  data := momentData0000
  roots := ![-92945329897936525515,-4395344989278025462,502801133074282283,287771080431540279709,8103246874412507702,69855204770781180,199793697693034]
  phase_lower := by decide +kernel
  phase_upper := by decide +kernel
  accepted := by decide +kernel

def leaf0074 : Leaf 80 window where
  rectangle := ⟨(1623/6400),(6511/25600),(629/1000),(1261/2000)⟩
  data := momentData0000
  roots := ![-87126563000807280311,-4330452333136323841,500540174406874671,287767205993901186092,8103246874412507702,69855204770781180,199793697693034]
  phase_lower := by decide +kernel
  phase_upper := by decide +kernel
  accepted := by decide +kernel

def leaf0075 : Leaf 80 window where
  rectangle := ⟨(1623/6400),(653/2560),(313/500),(629/1000)⟩
  data := momentData0000
  roots := ![-32444254270781622439,-3629350991184282241,509011728725706768,291945870869951463215,8103246874481657405,69855204796740430,199793697693034]
  phase_lower := by decide +kernel
  phase_upper := by decide +kernel
  accepted := by decide +kernel

def leaf0076 : Leaf 80 window where
  rectangle := ⟨(1623/6400),(821/3200),(31/50),(313/500)⟩
  data := momentData0000
  roots := ![128121973081725579955,-2292781994821553667,527161708286219265,300308049066568922929,8103246874623089808,69855204840005846,199793697693034]
  phase_lower := by decide +kernel
  phase_upper := by decide +kernel
  accepted := by decide +kernel

def leaf0077 : Leaf 80 window where
  rectangle := ⟨(6473/25600),(1623/6400),(1261/2000),(79/125)⟩
  data := momentData0000
  roots := ![-102874030436506083719,-4798789833934284263,542593442647126667,287771017081832408540,8103246889317886621,69855204744821930,199793697693034]
  phase_lower := by decide +kernel
  phase_upper := by decide +kernel
  accepted := by decide +kernel

def leaf0078 : Leaf 80 window where
  rectangle := ⟨(6473/25600),(1623/6400),(629/1000),(1261/2000)⟩
  data := momentData0000
  roots := ![-96979275097719440996,-4728221898229734951,540131927844236411,287767142646343882053,8103246889317886621,69855204744821930,199793697693034]
  phase_lower := by decide +kernel
  phase_upper := by decide +kernel
  accepted := by decide +kernel

def leaf0079 : Leaf 80 window where
  rectangle := ⟨(3227/12800),(6473/25600),(1261/2000),(79/125)⟩
  data := momentData0000
  roots := ![-112773793489426495483,-5199882719510458863,582036742666472566,287770954469182315814,8103246904005969844,69855204736168846,199793697693034]
  phase_lower := by decide +kernel
  phase_upper := by decide +kernel
  accepted := by decide +kernel

def leaf0080 : Leaf 80 window where
  rectangle := ⟨(3227/12800),(6473/25600),(629/1000),(1261/2000)⟩
  data := momentData0000
  roots := ![-106803272049787678170,-5123672630723804626,579376423992947413,287767080035822950952,8103246904005969844,69855204736168846,199793697693034]
  phase_lower := by decide +kernel
  phase_upper := by decide +kernel
  accepted := by decide +kernel

def leaf0081 : Leaf 80 window where
  rectangle := ⟨(3227/12800),(1623/6400),(313/500),(629/1000)⟩
  data := momentData0000
  roots := ![-52010477730413094199,-4401473422617229083,588083332328004162,291945741431980370837,8103246904073180073,69855204753475013,199793697693034]
  phase_lower := by decide +kernel
  phase_upper := by decide +kernel
  accepted := by decide +kernel

def leaf0082 : Leaf 80 window where
  rectangle := ⟨(1287/5120),(3227/12800),(1261/2000),(79/125)⟩
  data := momentData0000
  roots := ![-122644619056697760805,-5598630521634168046,621133079844330797,287770892587139608460,8103246918479517392,69855204718862679,199793697693034]
  phase_lower := by decide +kernel
  phase_upper := by decide +kernel
  accepted := by decide +kernel

def leaf0083 : Leaf 80 window where
  rectangle := ⟨(1287/5120),(3227/12800),(629/1000),(1261/2000)⟩
  data := momentData0000
  roots := ![-116598553857011991831,-5516811309283591761,618275699328796364,287767018155888155200,8103246918479517392,69855204718862679,199793697693034]
  phase_lower := by decide +kernel
  phase_upper := by decide +kernel
  accepted := by decide +kernel

def leaf0084 : Leaf 80 window where
  rectangle := ⟨(401/1600),(1287/5120),(1261/2000),(79/125)⟩
  data := momentData0000
  roots := ![-132486507138319879684,-5995040115933030592,659884494873738785,287770831429291637558,8103246932740916311,69855204701556513,199793697693034]
  phase_lower := by decide +kernel
  phase_upper := by decide +kernel
  accepted := by decide +kernel

def leaf0085 : Leaf 80 window where
  rectangle := ⟨(401/1600),(1287/5120),(629/1000),(1261/2000)⟩
  data := momentData0000
  roots := ![-126365120519392381980,-5907644712574155250,656831784338584708,287766957000127000639,8103246932740916311,69855204701556513,199793697693034]
  phase_lower := by decide +kernel
  phase_upper := by decide +kernel
  accepted := by decide +kernel

def leaf0086 : Leaf 80 window where
  rectangle := ⟨(401/1600),(3227/12800),(313/500),(629/1000)⟩
  data := momentData0000
  roots := ![-71463135448169601320,-5164630773751853457,665769281731953420,291945614987593564013,8103246932806187067,69855204718862679,199793697693034]
  phase_lower := by decide +kernel
  phase_upper := by decide +kernel
  accepted := by decide +kernel

def leaf0087 : Leaf 80 window where
  rectangle := ⟨(401/1600),(1623/6400),(31/50),(313/500)⟩
  data := momentData0000
  roots := ![65201184576118130516,-3741193950519147401,684774587526102187,300307779094995732195,8103246932939563192,69855204762128096,199793697693034]
  phase_lower := by decide +kernel
  phase_upper := by decide +kernel
  accepted := by decide +kernel

def leaf0088 : Leaf 80 window where
  rectangle := ⟨(6397/25600),(401/1600),(1261/2000),(79/125)⟩
  data := momentData0000
  roots := ![-142299457734292852122,-6389118378034665284,698293022428760559,287770770989263387598,8103246946792777433,69855204684250346,199793697693034]
  phase_lower := by decide +kernel
  phase_upper := by decide +kernel
  accepted := by decide +kernel

def leaf0089 : Leaf 80 window where
  rectangle := ⟨(6397/25600),(401/1600),(629/1000),(1261/2000)⟩
  data := momentData0000
  roots := ![-136102972036928848618,-6296179619260553989,695046703520126650,287766896562164625793,8103246946792777433,69855204684250346,199793697693034]
  phase_lower := by decide +kernel
  phase_upper := by decide +kernel
  accepted := by decide +kernel

def leaf0090 : Leaf 80 window where
  rectangle := ⟨(3189/12800),(6397/25600),(1261/2000),(79/125)⟩
  data := momentData0000
  roots := ![-152083470844616678119,-6780872183566690903,736360691164486749,287770711260717365718,8103246960637413209,69855204666944179,199793697693034]
  phase_lower := by decide +kernel
  phase_upper := by decide +kernel
  accepted := by decide +kernel

def leaf0091 : Leaf 80 window where
  rectangle := ⟨(3189/12800),(6397/25600),(629/1000),(1261/2000)⟩
  data := momentData0000
  roots := ![-145812108409621391743,-6682422808007846872,732922475382249152,287766836835663691124,8103246960637413209,69855204666944179,199793697693034]
  phase_lower := by decide +kernel
  phase_upper := by decide +kernel
  accepted := by decide +kernel

def leaf0092 : Leaf 80 window where
  rectangle := ⟨(3189/12800),(401/1600),(313/500),(629/1000)⟩
  data := momentData0000
  roots := ![-90802227424051143803,-5918875394650199292,742085860365307819,291945491484562664371,8103246960700744490,69855204684250346,199793697693034]
  phase_lower := by decide +kernel
  phase_upper := by decide +kernel
  accepted := by decide +kernel

def leaf0093 : Leaf 80 window where
  rectangle := ⟨(6359/25600),(3189/12800),(1261/2000),(79/125)⟩
  data := momentData0000
  roots := ![-161838546469291357675,-7170308408156726232,774089523717034595,287770652237353490956,8103246974277434469,69855204658291096,199793697693034]
  phase_lower := by decide +kernel
  phase_upper := by decide +kernel
  accepted := by decide +kernel

def leaf0094 : Leaf 80 window where
  rectangle := ⟨(6359/25600),(3189/12800),(629/1000),(1261/2000)⟩
  data := momentData0000
  roots := ![-155492529637470011359,-7066381057481092793,770461112444791943,287766777814324268272,8103246974277434469,69855204658291096,199793697693034]
  phase_lower := by decide +kernel
  phase_upper := by decide +kernel
  accepted := by decide +kernel

def leaf0095 : Leaf 80 window where
  rectangle := ⟨(12699/51200),(6359/25600),(1261/2000),(79/125)⟩
  data := momentData0000
  roots := ![-176031030814472009593,-7631747953729108391,790173263939052842,287770590749441518008,8103246980990699433,69855204632331846,199793697693034]
  phase_lower := by decide +kernel
  phase_upper := by decide +kernel
  accepted := by decide +kernel

end Erdos513.Certificates.ArithmeticA9Part1Data
