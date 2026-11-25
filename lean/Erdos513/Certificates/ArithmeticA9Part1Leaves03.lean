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

def leaf0096 : Leaf 80 window where
  rectangle := ⟨(317/1280),(12699/51200),(1261/2000),(79/125)⟩
  data := momentData0000
  roots := ![-180876560862591398658,-7824223973234987853,808839163053362407,287770561866271209507,8103246987684718843,69855204632331846,199793697693034]
  phase_lower := by decide +kernel
  phase_upper := by decide +kernel
  accepted := by decide +kernel

def leaf0097 : Leaf 80 window where
  rectangle := ⟨(317/1280),(6359/25600),(629/1000),(1261/2000)⟩
  data := momentData0000
  roots := ![-165144235720474707461,-7448061146345350647,807664621238607503,287766719491883729301,8103246987715079068,69855204640984929,199793697693034]
  phase_lower := by decide +kernel
  phase_upper := by decide +kernel
  accepted := by decide +kernel

def leaf0098 : Leaf 80 window where
  rectangle := ⟨(317/1280),(3189/12800),(313/500),(629/1000)⟩
  data := momentData0000
  roots := ![-110027753658057721648,-6664259635374310519,817049255412677670,291945370871270332785,8103246987776620066,69855204666944179,199793697693034]
  phase_lower := by decide +kernel
  phase_upper := by decide +kernel
  accepted := by decide +kernel

def leaf0099 : Leaf 80 window where
  rectangle := ⟨(3189/12800),(401/1600),(31/50),(313/500)⟩
  data := momentData0000
  roots := ![-16253839948129993547,-5460598678762690814,748964215486425730,300307509598615635315,8103246960700744490,69855204684250346,199793697693034]
  phase_lower := by decide +kernel
  phase_upper := by decide +kernel
  accepted := by decide +kernel

def leaf0100 : Leaf 80 window where
  rectangle := ⟨(317/1280),(3189/12800),(31/50),(313/500)⟩
  data := momentData0000
  roots := ![-35039557902452942561,-6152119585417615545,824554018938117075,300307385554559060289,8103246987776620066,69855204666944179,199793697693034]
  phase_lower := by decide +kernel
  phase_upper := by decide +kernel
  accepted := by decide +kernel

def leaf0101 : Leaf 80 window where
  rectangle := ⟨(12661/51200),(317/1280),(1261/2000),(79/125)⟩
  data := momentData0000
  roots := ![-185714856539298501114,-8016125227983292458,827421324582189037,287770533155414194456,8103246994328759499,69855204623678762,199793697693034]
  phase_lower := by decide +kernel
  phase_upper := by decide +kernel
  accepted := by decide +kernel

def leaf0102 : Leaf 80 window where
  rectangle := ⟨(6321/25600),(12661/51200),(101/160),(79/125)⟩
  data := momentData0000
  roots := ![-205339059027473729007,-8289954066967932163,841965049988524964,285679790480073802691,8103247000923045185,69855204615025679,199793697693034]
  phase_lower := by decide +kernel
  phase_upper := by decide +kernel
  accepted := by decide +kernel

def leaf0103 : Leaf 80 window where
  rectangle := ⟨(6321/25600),(12661/51200),(1261/2000),(101/160)⟩
  data := momentData0000
  roots := ![-202145738174412180907,-8231485325465025051,839917947344717652,285678865009504060351,8103247000923045185,69855204615025679,199793697693034]
  phase_lower := by decide +kernel
  phase_upper := by decide +kernel
  accepted := by decide +kernel

def leaf0104 : Leaf 80 window where
  rectangle := ⟨(6321/25600),(317/1280),(629/1000),(1261/2000)⟩
  data := momentData0000
  roots := ![-174767226658635480052,-7827469853265679329,844535002305561077,287766661862116635958,8103247000953032435,69855204623678762,199793697693034]
  phase_lower := by decide +kernel
  phase_upper := by decide +kernel
  accepted := by decide +kernel

def leaf0105 : Leaf 80 window where
  rectangle := ⟨(12623/51200),(6321/25600),(101/160),(79/125)⟩
  data := momentData0000
  roots := ![-210171155916189235696,-8482594201269447377,860293737000547681,285679762317274712410,8103247007468023473,69855204606372596,199793697693034]
  phase_lower := by decide +kernel
  phase_upper := by decide +kernel
  accepted := by decide +kernel

def leaf0106 : Leaf 80 window where
  rectangle := ⟨(12623/51200),(6321/25600),(1261/2000),(101/160)⟩
  data := momentData0000
  roots := ![-206959375918209093891,-8422787094491446264,858200692441178454,285678836846946520715,8103247007468023473,69855204606372596,199793697693034]
  phase_lower := by decide +kernel
  phase_upper := by decide +kernel
  accepted := by decide +kernel

def leaf0107 : Leaf 80 window where
  rectangle := ⟨(3151/12800),(12623/51200),(101/160),(79/125)⟩
  data := momentData0000
  roots := ![-214996006018831791459,-8674656488407505397,878539828520080657,285679734323246171704,8103247013963918149,69855204606372596,199793697693034]
  phase_lower := by decide +kernel
  phase_upper := by decide +kernel
  accepted := by decide +kernel

def leaf0108 : Leaf 80 window where
  rectangle := ⟨(3151/12800),(12623/51200),(1261/2000),(101/160)⟩
  data := momentData0000
  roots := ![-211765794615359572365,-8613515033502020718,876401048662893712,285678808853158300083,8103247013963918149,69855204606372596,199793697693034]
  phase_lower := by decide +kernel
  phase_upper := by decide +kernel
  accepted := by decide +kernel

def leaf0109 : Leaf 80 window where
  rectangle := ⟨(3151/12800),(6321/25600),(629/1000),(1261/2000)⟩
  data := momentData0000
  roots := ![-184361502451952329131,-8204613956907137734,881074250198530668,287766604918834628911,8103247013993383232,69855204615025679,199793697693034]
  phase_lower := by decide +kernel
  phase_upper := by decide +kernel
  accepted := by decide +kernel

def leaf0110 : Leaf 80 window where
  rectangle := ⟨(3151/12800),(317/1280),(313/500),(629/1000)⟩
  data := momentData0000
  roots := ![-129139714150189334854,-7400835845986231066,890675557815530300,291945253096706673904,8103247014053059351,69855204632331846,199793697693034]
  phase_lower := by decide +kernel
  phase_upper := by decide +kernel
  accepted := by decide +kernel

def leaf0111 : Leaf 80 window where
  rectangle := ⟨(2517/10240),(3151/12800),(101/160),(79/125)⟩
  data := momentData0000
  roots := ![-219813609335401396299,-8866141796344400534,896703573056730186,285679706497228501297,8103247020410952998,69855204589066429,199793697693034]
  phase_lower := by decide +kernel
  phase_upper := by decide +kernel
  accepted := by decide +kernel

def leaf0112 : Leaf 80 window where
  rectangle := ⟨(2517/10240),(3151/12800),(1261/2000),(101/160)⟩
  data := momentData0000
  roots := ![-216564994265863616330,-8803670004421175528,894519263899048542,285678781027379723742,8103247020410952998,69855204589066429,199793697693034]
  phase_lower := by decide +kernel
  phase_upper := by decide +kernel
  accepted := by decide +kernel

def leaf0113 : Leaf 80 window where
  rectangle := ⟨(6283/25600),(2517/10240),(101/160),(79/125)⟩
  data := momentData0000
  roots := ![-224623965865898050214,-9057050993042427097,914785218745686812,285679678838464305017,8103247026809650185,69855204580413345,199793697693034]
  phase_lower := by decide +kernel
  phase_upper := by decide +kernel
  accepted := by decide +kernel

def leaf0114 : Leaf 80 window where
  rectangle := ⟨(6283/25600),(2517/10240),(1261/2000),(101/160)⟩
  data := momentData0000
  roots := ![-221356974869721225783,-8993252869173337811,912555585665345197,285678753368853400066,8103247026809650185,69855204580413345,199793697693034]
  phase_lower := by decide +kernel
  phase_upper := by decide +kernel
  accepted := by decide +kernel

def leaf0115 : Leaf 80 window where
  rectangle := ⟨(6283/25600),(3151/12800),(629/1000),(1261/2000)⟩
  data := momentData0000
  roots := ![-193927063100425254698,-8579500235934784756,917284353481407041,287766548655886316999,8103247026838667698,69855204589066429,199793697693034]
  phase_lower := by decide +kernel
  phase_upper := by decide +kernel
  accepted := by decide +kernel

def leaf0116 : Leaf 80 window where
  rectangle := ⟨(12547/51200),(6283/25600),(101/160),(79/125)⟩
  data := momentData0000
  roots := ![-229427075610321753203,-9247384946463879397,932785013347725336,285679651346198466353,8103247033160009712,69855204580413345,199793697693034]
  phase_lower := by decide +kernel
  phase_upper := by decide +kernel
  accepted := by decide +kernel

def leaf0117 : Leaf 80 window where
  rectangle := ⟨(12547/51200),(6283/25600),(1261/2000),(101/160)⟩
  data := momentData0000
  roots := ![-226141736426932400726,-9182264489682934683,930510261104003076,285678725876824217082,8103247033160009712,69855204580413345,199793697693034]
  phase_lower := by decide +kernel
  phase_upper := by decide +kernel
  accepted := by decide +kernel

def leaf0118 : Leaf 80 window where
  rectangle := ⟨(783/3200),(12547/51200),(101/160),(79/125)⟩
  data := momentData0000
  roots := ![-234222938568672505268,-9437144524571051743,950703204249204813,285679624019678145025,8103247039462553744,69855204571760262,199793697693034]
  phase_lower := by decide +kernel
  phase_upper := by decide +kernel
  accepted := by decide +kernel

def leaf0119 : Leaf 80 window where
  rectangle := ⟨(783/3200),(12547/51200),(1261/2000),(101/160)⟩
  data := momentData0000
  roots := ![-230919278937497141159,-9370705727874393263,948383536983758711,285678698550539339037,8103247039462553744,69855204571760262,199793697693034]
  phase_lower := by decide +kernel
  phase_upper := by decide +kernel
  accepted := by decide +kernel

def leaf0120 : Leaf 80 window where
  rectangle := ⟨(783/3200),(6283/25600),(629/1000),(1261/2000)⟩
  data := momentData0000
  roots := ![-203463908604054256753,-8952135469013679290,953167294729093720,287766493067157166485,8103247039491198281,69855204580413345,199793697693034]
  phase_lower := by decide +kernel
  phase_upper := by decide +kernel
  accepted := by decide +kernel

def leaf0121 : Leaf 80 window where
  rectangle := ⟨(783/3200),(3151/12800),(313/500),(629/1000)⟩
  data := momentData0000
  roots := ![-148138108900445983421,-8128656376548004863,962980762272190072,291945138110465640689,8103247039549084115,69855204597719512,199793697693034]
  phase_lower := by decide +kernel
  phase_upper := by decide +kernel
  accepted := by decide +kernel

def leaf0122 : Leaf 80 window where
  rectangle := ⟨(3151/12800),(317/1280),(31/50),(313/500)⟩
  data := momentData0000
  roots := ![-53714325691726965924,-6835470733982066003,898795491111008903,300307264430091539652,8103247014053059351,69855204632331846,199793697693034]
  phase_lower := by decide +kernel
  phase_upper := by decide +kernel
  accepted := by decide +kernel

def leaf0123 : Leaf 80 window where
  rectangle := ⟨(783/3200),(3151/12800),(623/1000),(313/500)⟩
  data := momentData0000
  roots := ![-133555171425823161065,-7873299496538220603,953908900267426721,291922225794094335350,8103247039549084115,69855204597719512,199793697693034]
  phase_lower := by decide +kernel
  phase_upper := by decide +kernel
  accepted := by decide +kernel

def leaf0124 : Leaf 80 window where
  rectangle := ⟨(783/3200),(3151/12800),(31/50),(623/1000)⟩
  data := momentData0000
  roots := ![-118250585582269081668,-7615905539471144849,944532779976555961,291893172461970507129,8103247039549084115,69855204597719512,199793697693034]
  phase_lower := by decide +kernel
  phase_upper := by decide +kernel
  accepted := by decide +kernel

def leaf0125 : Leaf 80 window where
  rectangle := ⟨(12509/51200),(783/3200),(101/160),(79/125)⟩
  data := momentData0000
  roots := ![-239011554740950306408,-9626330595326238446,968540038462068549,285679596858152773546,8103247045717506067,69855204563107179,199793697693034]
  phase_lower := by decide +kernel
  phase_upper := by decide +kernel
  accepted := by decide +kernel

def leaf0126 : Leaf 80 window where
  rectangle := ⟨(12509/51200),(783/3200),(1261/2000),(101/160)⟩
  data := momentData0000
  roots := ![-235689602401415447081,-9558577445672140667,966175659699865774,285678671389248202963,8103247045717506067,69855204563107179,199793697693034]
  phase_lower := by decide +kernel
  phase_upper := by decide +kernel
  accepted := by decide +kernel

def leaf0127 : Leaf 80 window where
  rectangle := ⟨(1249/5120),(12509/51200),(101/160),(79/125)⟩
  data := momentData0000
  roots := ![-243792924127155156625,-9814944026691733816,986295762623844102,285679569860874053787,8103247051925090467,69855204554454095,199793697693034]
  phase_lower := by decide +kernel
  phase_upper := by decide +kernel
  accepted := by decide +kernel

end Erdos513.Certificates.ArithmeticA9Part1Data
