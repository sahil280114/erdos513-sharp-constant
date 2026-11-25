import Erdos513.Certificates.ArithmeticA9Part2Moments

/- Original A9 rows, Howe--Huffman--Kohlmeyer--Kruer, Hexagon 2611.00583v1.
AI-assisted certificate generation. Every proof field is kernel checked;
the external arithmetic only proposes witnesses. -/
set_option maxHeartbeats 0
set_option maxRecDepth 300000
set_option Elab.async false

namespace Erdos513.Certificates.ArithmeticA9Part2Data
open ArithmeticWindowCertificate ArithmeticRows EndpointInterval
open ArithmeticGroupedMoments

def leaf0512 : Leaf 80 window where
  rectangle := ⟨(1509/6400),(3037/12800),(141/200),(71/100)⟩
  data := momentData0000
  roots := ![-87547509707814737220,284450518110730725483,347676243382912355,21981433657197871,1534929258956599,1758557879215404286,41244502962387272]
  phase_lower := by decide +kernel
  phase_upper := by decide +kernel
  accepted := by decide +kernel

def leaf0513 : Leaf 80 window where
  rectangle := ⟨(1211/5120),(3037/12800),(281/400),(141/200)⟩
  data := momentData0000
  roots := ![-400772875429518176899,249835609171280822636,330991722616618600,21603712312657089,1534867036495851,1758557879213685653,41244502962387272]
  phase_lower := by decide +kernel
  phase_upper := by decide +kernel
  accepted := by decide +kernel

def leaf0514 : Leaf 80 window where
  rectangle := ⟨(1211/5120),(3037/12800),(7/10),(281/400)⟩
  data := momentData0000
  roots := ![-452684272495466212312,295833586125922319732,329209483464344561,21601221189782042,1534867036495851,1758557879213685653,41244502962387272]
  phase_lower := by decide +kernel
  phase_upper := by decide +kernel
  accepted := by decide +kernel

def leaf0515 : Leaf 80 window where
  rectangle := ⟨(1509/6400),(1211/5120),(281/400),(141/200)⟩
  data := momentData0000
  roots := ![-415953273363140065142,251244041918295952923,340393140320722475,21623069687422956,1534929258956599,1758557879210248389,41244502962387272]
  phase_lower := by decide +kernel
  phase_upper := by decide +kernel
  accepted := by decide +kernel

def leaf0516 : Leaf 80 window where
  rectangle := ⟨(1509/6400),(1211/5120),(7/10),(281/400)⟩
  data := momentData0000
  roots := ![-468336802699453321213,297211682657572552100,338547863097196431,21620540598921958,1534929258956599,1758557879210248389,41244502962387272]
  phase_lower := by decide +kernel
  phase_upper := by decide +kernel
  accepted := by decide +kernel

def leaf0517 : Leaf 80 window where
  rectangle := ⟨(2999/12800),(1509/6400),(143/200),(18/25)⟩
  data := momentData0000
  roots := ![198329694646863479279,434810131020206786413,373324459295988830,22029305166985771,1535050152349322,1758557879208873483,41244502962387272]
  phase_lower := by decide +kernel
  phase_upper := by decide +kernel
  accepted := by decide +kernel

def leaf0518 : Leaf 80 window where
  rectangle := ⟨(2999/12800),(1509/6400),(71/100),(143/200)⟩
  data := momentData0000
  roots := ![-1388107683196542446,345855245291615081609,370113832071708644,22023248352881437,1535050152349322,1758557879208873483,41244502962387272]
  phase_lower := by decide +kernel
  phase_upper := by decide +kernel
  accepted := by decide +kernel

def leaf0519 : Leaf 80 window where
  rectangle := ⟨(149/640),(2999/12800),(143/200),(18/25)⟩
  data := momentData0000
  roots := ![156767116463983864633,441062030852008966607,392349006591897029,22065241652761816,1535167886274247,1758557879201998953,41244502962387272]
  phase_lower := by decide +kernel
  phase_upper := by decide +kernel
  accepted := by decide +kernel

def leaf0520 : Leaf 80 window where
  rectangle := ⟨(149/640),(2999/12800),(71/100),(143/200)⟩
  data := momentData0000
  roots := ![-28726723534291561295,352074340172150803058,388932837206508969,22058875669648298,1535167886274247,1758557879201998953,41244502962387272]
  phase_lower := by decide +kernel
  phase_upper := by decide +kernel
  accepted := by decide +kernel

def leaf0521 : Leaf 80 window where
  rectangle := ⟨(2999/12800),(1509/6400),(141/200),(71/100)⟩
  data := momentData0000
  roots := ![-116936257733764703905,289233261734937353262,366632654769243010,22015708969544507,1535050152349322,1758557879208873483,41244502962387272]
  phase_lower := by decide +kernel
  phase_upper := by decide +kernel
  accepted := by decide +kernel

def leaf0522 : Leaf 80 window where
  rectangle := ⟨(6017/25600),(1509/6400),(281/400),(141/200)⟩
  data := momentData0000
  roots := ![-431086504161988991048,252643612006505983014,349706192309540179,21642683498185916,1534990297527347,1758557879207154850,41244502962387272]
  phase_lower := by decide +kernel
  phase_upper := by decide +kernel
  accepted := by decide +kernel

def leaf0523 : Leaf 80 window where
  rectangle := ⟨(6017/25600),(1509/6400),(7/10),(281/400)⟩
  data := momentData0000
  roots := ![-483940684393223475278,298581106773196960096,347798469708820369,21640117254920237,1534990297527347,1758557879207154850,41244502962387272]
  phase_lower := by decide +kernel
  phase_upper := by decide +kernel
  accepted := by decide +kernel

def leaf0524 : Leaf 80 window where
  rectangle := ⟨(2999/12800),(6017/25600),(281/400),(141/200)⟩
  data := momentData0000
  roots := ![-446172567826064954617,254034347408020099187,358931434036353865,21662536049662510,1535050152349322,1758557879203717585,41244502962387272]
  phase_lower := by decide +kernel
  phase_upper := by decide +kernel
  accepted := by decide +kernel

def leaf0525 : Leaf 80 window where
  rectangle := ⟨(2999/12800),(6017/25600),(7/10),(281/400)⟩
  data := momentData0000
  roots := ![-499495917576776674505,299941885846505431390,356961855025738140,21659933447364331,1535050152349322,1758557879203717585,41244502962387272]
  phase_lower := by decide +kernel
  phase_upper := by decide +kernel
  accepted := by decide +kernel

def leaf0526 : Leaf 80 window where
  rectangle := ⟨(149/640),(2999/12800),(141/200),(71/100)⟩
  data := momentData0000
  roots := ![-146143732853526514742,294021998935247975386,385232153316133718,22051034851890944,1535167886274247,1758557879201998953,41244502962387272]
  phase_lower := by decide +kernel
  phase_upper := by decide +kernel
  accepted := by decide +kernel

def leaf0527 : Leaf 80 window where
  rectangle := ⟨(5979/25600),(2999/12800),(281/400),(141/200)⟩
  data := momentData0000
  roots := ![-461211464355367955851,255416276094947487714,368069419203187660,21682610169818612,1535109611078778,1758557879200280321,41244502962387272]
  phase_lower := by decide +kernel
  phase_upper := by decide +kernel
  accepted := by decide +kernel

def leaf0528 : Leaf 80 window where
  rectangle := ⟨(5979/25600),(2999/12800),(7/10),(281/400)⟩
  data := momentData0000
  roots := ![-515002502250112918897,301294047251207853646,366038569034967094,21679971989240071,1535109611078778,1758557879200280321,41244502962387272]
  phase_lower := by decide +kernel
  phase_upper := by decide +kernel
  accepted := by decide +kernel

def leaf0529 : Leaf 80 window where
  rectangle := ⟨(149/640),(5979/25600),(281/400),(141/200)⟩
  data := momentData0000
  roots := ![-476203193749897994748,256789426039397334866,377120699760807663,21702889199948321,1535167886274247,1758557879197186782,41244502962387272]
  phase_lower := by decide +kernel
  phase_upper := by decide +kernel
  accepted := by decide +kernel

def leaf0530 : Leaf 80 window where
  rectangle := ⟨(149/640),(5979/25600),(7/10),(281/400)⟩
  data := momentData0000
  roots := ![-530460438413232208452,302637618361014114528,375029159984020155,21700216207017614,1535167886274247,1758557879197186782,41244502962387272]
  phase_lower := by decide +kernel
  phase_upper := by decide +kernel
  accepted := by decide +kernel

def leaf0531 : Leaf 80 window where
  rectangle := ⟨(2961/12800),(149/640),(143/200),(18/25)⟩
  data := momentData0000
  roots := ![115461716302481691261,447234644833692535246,411013090130296847,22102069774270630,1535281280314389,1758557879195811876,41244502962387272]
  phase_lower := by decide +kernel
  phase_upper := by decide +kernel
  accepted := by decide +kernel

def leaf0532 : Leaf 80 window where
  rectangle := ⟨(2961/12800),(149/640),(71/100),(143/200)⟩
  data := momentData0000
  roots := ![-55895903566563499243,358214563940507938602,407395275920392910,22095406659767870,1535281280314389,1758557879195811876,41244502962387272]
  phase_lower := by decide +kernel
  phase_upper := by decide +kernel
  accepted := by decide +kernel

def leaf0533 : Leaf 80 window where
  rectangle := ⟨(1471/6400),(2961/12800),(143/200),(18/25)⟩
  data := momentData0000
  roots := ![74413494162356959163,453328478923983819016,429321292134952596,22139663354700282,1535391516491244,1758557879189624800,41244502962387272]
  phase_lower := by decide +kernel
  phase_upper := by decide +kernel
  accepted := by decide +kernel

def leaf0534 : Leaf 80 window where
  rectangle := ⟨(1471/6400),(2961/12800),(71/100),(143/200)⟩
  data := momentData0000
  roots := ![-82895647780012356288,364276419917004509331,425505680857635783,22132714734315235,1535391516491244,1758557879189624800,41244502962387272]
  phase_lower := by decide +kernel
  phase_upper := by decide +kernel
  accepted := by decide +kernel

def leaf0535 : Leaf 80 window where
  rectangle := ⟨(2961/12800),(149/640),(141/200),(71/100)⟩
  data := momentData0000
  roots := ![-175169935067100169730,298811499951133067699,403479247379761964,22087276467923493,1535281280314389,1758557879195811876,41244502962387272]
  phase_lower := by decide +kernel
  phase_upper := by decide +kernel
  accepted := by decide +kernel

def leaf0536 : Leaf 80 window where
  rectangle := ⟨(5941/25600),(149/640),(281/400),(141/200)⟩
  data := momentData0000
  roots := ![-491147756009655071309,258153825213478826915,386085825908721950,21723356984745498,1535224978070506,1758557879194093244,41244502962387272]
  phase_lower := by decide +kernel
  phase_upper := by decide +kernel
  accepted := by decide +kernel

def leaf0537 : Leaf 80 window where
  rectangle := ⟨(5941/25600),(149/640),(7/10),(281/400)⟩
  data := momentData0000
  roots := ![-545869726066134543172,303972626549634101704,383934174380905832,21720649930729408,1535224978070506,1758557879194093244,41244502962387272]
  phase_lower := by decide +kernel
  phase_upper := by decide +kernel
  accepted := by decide +kernel

def leaf0538 : Leaf 80 window where
  rectangle := ⟨(2961/12800),(5941/25600),(281/400),(141/200)⟩
  data := momentData0000
  roots := ![-506045151134639185534,259509501589301150137,394965346095180560,21743997862381796,1535281280314389,1758557879190999706,41244502962387272]
  phase_lower := by decide +kernel
  phase_upper := by decide +kernel
  accepted := by decide +kernel

def leaf0539 : Leaf 80 window where
  rectangle := ⟨(2961/12800),(5941/25600),(7/10),(281/400)⟩
  data := momentData0000
  roots := ![-561230365208819923054,305299099190777702840,392754156994128209,21741257484054050,1535281280314389,1758557879190999706,41244502962387272]
  phase_lower := by decide +kernel
  phase_upper := by decide +kernel
  accepted := by decide +kernel

def leaf0540 : Leaf 80 window where
  rectangle := ⟨(1471/6400),(2961/12800),(141/200),(71/100)⟩
  data := momentData0000
  roots := ![-204014864374485668869,303596975180489214448,421378416661135018,22124306802436459,1535391516491244,1758557879189624800,41244502962387272]
  phase_lower := by decide +kernel
  phase_upper := by decide +kernel
  accepted := by decide +kernel

def leaf0541 : Leaf 80 window where
  rectangle := ⟨(5903/25600),(2961/12800),(281/400),(141/200)⟩
  data := momentData0000
  roots := ![-520895379124850337423,260856483138973490803,403759807017175512,21764796654604143,1535336793092758,1758557879188249894,41244502962387272]
  phase_lower := by decide +kernel
  phase_upper := by decide +kernel
  accepted := by decide +kernel

def leaf0542 : Leaf 80 window where
  rectangle := ⟨(5903/25600),(2961/12800),(7/10),(281/400)⟩
  data := momentData0000
  roots := ![-576542355841288348101,306617063658154805601,401489650852686954,21762023674419040,1535336793092758,1758557879188249894,41244502962387272]
  phase_lower := by decide +kernel
  phase_upper := by decide +kernel
  accepted := by decide +kernel

def leaf0543 : Leaf 80 window where
  rectangle := ⟨(1471/6400),(5903/25600),(281/400),(141/200)⟩
  data := momentData0000
  roots := ![-535698439980288526976,262194797834605035187,412469753620440796,21785738656863752,1535391516491244,1758557879185156356,41244502962387272]
  phase_lower := by decide +kernel
  phase_upper := by decide +kernel
  accepted := by decide +kernel

end Erdos513.Certificates.ArithmeticA9Part2Data
