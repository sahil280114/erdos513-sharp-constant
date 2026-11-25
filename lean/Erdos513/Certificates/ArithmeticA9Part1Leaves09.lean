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

def leaf0288 : Leaf 80 window where
  rectangle := ⟨(2809/12800),(5637/25600),(629/1000),(1261/2000)⟩
  data := momentData0001
  roots := ![-392571668719231227954,-14754384916451671677,1041818770574339486,295395710745284029972,8313518227591102179,71333674482647908,204142329892053]
  phase_lower := by decide +kernel
  phase_upper := by decide +kernel
  accepted := by decide +kernel

def leaf0289 : Leaf 80 window where
  rectangle := ⟨(5637/25600),(707/3200),(313/500),(629/1000)⟩
  data := momentData0001
  roots := ![-339125143197123046066,-14000521232566927435,1021899557676613579,298917771099681988923,8313518202724307996,71333674482647908,204142329892053]
  phase_lower := by decide +kernel
  phase_upper := by decide +kernel
  accepted := by decide +kernel

def leaf0290 : Leaf 80 window where
  rectangle := ⟨(2809/12800),(5637/25600),(313/500),(629/1000)⟩
  data := momentData0001
  roots := ![-352730864194481476538,-14433658790827924712,1050004028723673698,298917748339455781342,8313518227591102179,71333674482647908,204142329892053]
  phase_lower := by decide +kernel
  phase_upper := by decide +kernel
  accepted := by decide +kernel

def leaf0291 : Leaf 80 window where
  rectangle := ⟨(11217/51200),(2809/12800),(101/160),(79/125)⟩
  data := momentData0001
  roots := ![-434266767278337334462,-15426948519549971727,1051139694563772411,293631772931055511165,8313518239867776209,71333674482647908,204142329892053]
  phase_lower := by decide +kernel
  phase_upper := by decide +kernel
  accepted := by decide +kernel

def leaf0292 : Leaf 80 window where
  rectangle := ⟨(11217/51200),(2809/12800),(1261/2000),(101/160)⟩
  data := momentData0001
  roots := ![-430234524520485831507,-15358623294346435422,1049929000273702261,293626770842977465843,8313518239867776209,71333674482647908,204142329892053]
  phase_lower := by decide +kernel
  phase_upper := by decide +kernel
  accepted := by decide +kernel

def leaf0293 : Leaf 80 window where
  rectangle := ⟨(5599/25600),(11217/51200),(101/160),(79/125)⟩
  data := momentData0001
  roots := ![-441133038569538620069,-15649066852999773560,1064880917986294844,293631762154713696026,8313518252040913408,71333674474174169,204142329892053]
  phase_lower := by decide +kernel
  phase_upper := by decide +kernel
  accepted := by decide +kernel

def leaf0294 : Leaf 80 window where
  rectangle := ⟨(5599/25600),(11217/51200),(1261/2000),(101/160)⟩
  data := momentData0001
  roots := ![-437081960244542261633,-15579758650414479420,1063653308324613566,293626760066570925973,8313518252040913408,71333674474174169,204142329892053]
  phase_lower := by decide +kernel
  phase_upper := by decide +kernel
  accepted := by decide +kernel

def leaf0295 : Leaf 80 window where
  rectangle := ⟨(5599/25600),(2809/12800),(629/1000),(1261/2000)⟩
  data := momentData0001
  roots := ![-406254634279345759525,-15194166395121760829,1069427925661714465,295395688744764753254,8313518252040913408,71333674482647908,204142329892053]
  phase_lower := by decide +kernel
  phase_upper := by decide +kernel
  accepted := by decide +kernel

def leaf0296 : Leaf 80 window where
  rectangle := ⟨(11179/51200),(5599/25600),(101/160),(79/125)⟩
  data := momentData0001
  roots := ![-447987701420549647383,-15870433989100604069,1078552360609885075,293631751451138407034,8313518264111240860,71333674482647908,204142329892053]
  phase_lower := by decide +kernel
  phase_upper := by decide +kernel
  accepted := by decide +kernel

def leaf0297 : Leaf 80 window where
  rectangle := ⟨(11179/51200),(5599/25600),(1261/2000),(101/160)⟩
  data := momentData0001
  roots := ![-443917819427449850670,-15800146133505456680,1077307921188895503,293626749362931465494,8313518264111240860,71333674482647908,204142329892053]
  phase_lower := by decide +kernel
  phase_upper := by decide +kernel
  accepted := by decide +kernel

def leaf0298 : Leaf 80 window where
  rectangle := ⟨(279/1280),(11179/51200),(101/160),(79/125)⟩
  data := momentData0001
  roots := ![-454830755831370416405,-16091051200268430668,1092154259076283864,293631740819960505315,8313518276079412943,71333674482647908,204142329892053]
  phase_lower := by decide +kernel
  phase_upper := by decide +kernel
  accepted := by decide +kernel

def leaf0299 : Leaf 80 window where
  rectangle := ⟨(279/1280),(11179/51200),(1261/2000),(101/160)⟩
  data := momentData0001
  roots := ![-450742102069208598621,-16019787010404392110,1090893075218933597,293626738731689942131,8313518276079412943,71333674482647908,204142329892053]
  phase_lower := by decide +kernel
  phase_upper := by decide +kernel
  accepted := by decide +kernel

def leaf0300 : Leaf 80 window where
  rectangle := ⟨(279/1280),(5599/25600),(629/1000),(1261/2000)⟩
  data := momentData0001
  roots := ![-419891500022941884110,-15630983265757410956,1096757326667977675,295395667039855369486,8313518276079412943,71333674482647908,204142329892053]
  phase_lower := by decide +kernel
  phase_upper := by decide +kernel
  accepted := by decide +kernel

def leaf0301 : Leaf 80 window where
  rectangle := ⟨(5599/25600),(2809/12800),(313/500),(629/1000)⟩
  data := momentData0001
  roots := ![-366290900653136297907,-14863886336546339665,1077824682718045679,298917725884024433765,8313518252040913408,71333674482647908,204142329892053]
  phase_lower := by decide +kernel
  phase_upper := by decide +kernel
  accepted := by decide +kernel

def leaf0302 : Leaf 80 window where
  rectangle := ⟨(279/1280),(5599/25600),(313/500),(629/1000)⟩
  data := momentData0001
  roots := ![-379805252573087510174,-15291213678092689254,1105363436898082132,298917703730316372365,8313518276079412943,71333674482647908,204142329892053]
  phase_lower := by decide +kernel
  phase_upper := by decide +kernel
  accepted := by decide +kernel

def leaf0303 : Leaf 80 window where
  rectangle := ⟨(2809/12800),(707/3200),(623/1000),(313/500)⟩
  data := momentData0001
  roots := ![-313051200011396677431,-13735538585129348788,1048472797630242529,298909257132584606236,8313518227591102179,71333674491121646,204142329892053]
  phase_lower := by decide +kernel
  phase_upper := by decide +kernel
  accepted := by decide +kernel

def leaf0304 : Leaf 80 window where
  rectangle := ⟨(2809/12800),(707/3200),(31/50),(623/1000)⟩
  data := momentData0001
  roots := ![-294806043146737431415,-13468559958298597272,1043307514083380517,299112251902570009231,8313518227591102179,71333674491121646,204142329892053]
  phase_lower := by decide +kernel
  phase_upper := by decide +kernel
  accepted := by decide +kernel

def leaf0305 : Leaf 80 window where
  rectangle := ⟨(279/1280),(2809/12800),(623/1000),(313/500)⟩
  data := momentData0001
  roots := ![-339967663652167189946,-14582649710960012689,1103464130793687525,298909213285443703681,8313518276079412943,71333674491121646,204142329892053]
  phase_lower := by decide +kernel
  phase_upper := by decide +kernel
  accepted := by decide +kernel

def leaf0306 : Leaf 80 window where
  rectangle := ⟨(279/1280),(2809/12800),(31/50),(623/1000)⟩
  data := momentData0001
  roots := ![-321412378954137085194,-14299215340709784758,1097980268317264289,299112207993106976238,8313518276079412943,71333674491121646,204142329892053]
  phase_lower := by decide +kernel
  phase_upper := by decide +kernel
  accepted := by decide +kernel

def leaf0307 : Leaf 80 window where
  rectangle := ⟨(11141/51200),(279/1280),(101/160),(79/125)⟩
  data := momentData0001
  roots := ![-461662201802000927134,-16310919758919220773,1105686849625298513,293631730260812102550,8313518287946084032,71333674491121646,204142329892053]
  phase_lower := by decide +kernel
  phase_upper := by decide +kernel
  accepted := by decide +kernel

def leaf0308 : Leaf 80 window where
  rectangle := ⟨(11141/51200),(279/1280),(1261/2000),(101/160)⟩
  data := momentData0001
  roots := ![-457554808169818505484,-16238682547896310620,1104409006365669732,293626728172478464183,8313518287946084032,71333674491121646,204142329892053]
  phase_lower := by decide +kernel
  phase_upper := by decide +kernel
  accepted := by decide +kernel

def leaf0309 : Leaf 80 window where
  rectangle := ⟨(5561/25600),(11141/51200),(101/160),(79/125)⟩
  data := momentData0001
  roots := ![-468482039332441179571,-16530040937468941798,1119150368094802872,293631719773326558848,8313518299712126629,71333674482647908,204142329892053]
  phase_lower := by decide +kernel
  phase_upper := by decide +kernel
  accepted := by decide +kernel

def leaf0310 : Leaf 80 window where
  rectangle := ⟨(5561/25600),(11141/51200),(1261/2000),(101/160)⟩
  data := momentData0001
  roots := ![-464355937729279571261,-16456834012766237120,1117855950178602149,293626717684930388383,8313518299712126629,71333674482647908,204142329892053]
  phase_lower := by decide +kernel
  phase_upper := by decide +kernel
  accepted := by decide +kernel

def leaf0311 : Leaf 80 window where
  rectangle := ⟨(5561/25600),(279/1280),(629/1000),(1261/2000)⟩
  data := momentData0001
  roots := ![-433482265950019601706,-16064845554540015897,1123808869771834444,295395645627566835486,8313518299712126629,71333674491121646,204142329892053]
  phase_lower := by decide +kernel
  phase_upper := by decide +kernel
  accepted := by decide +kernel

def leaf0312 : Leaf 80 window where
  rectangle := ⟨(11103/51200),(5561/25600),(101/160),(79/125)⟩
  data := momentData0001
  roots := ![-475290268422691173714,-16748416008333561159,1132545049920737325,293631709357138480631,8313518311377976986,71333674491121646,204142329892053]
  phase_lower := by decide +kernel
  phase_upper := by decide +kernel
  accepted := by decide +kernel

def leaf0313 : Leaf 80 window where
  rectangle := ⟨(11103/51200),(5561/25600),(1261/2000),(101/160)⟩
  data := momentData0001
  roots := ![-471145490747591795950,-16674242671799196518,1131234141805785443,293626707268680317800,8313518311377976986,71333674491121646,204142329892053]
  phase_lower := by decide +kernel
  phase_upper := by decide +kernel
  accepted := by decide +kernel

def leaf0314 : Leaf 80 window where
  rectangle := ⟨(2771/12800),(11103/51200),(101/160),(79/125)⟩
  data := momentData0001
  roots := ![-482086889072750909565,-16966046243929046271,1145871130137108810,293631699011883718502,8313518322944434895,71333674491121646,204142329892053]
  phase_lower := by decide +kernel
  phase_upper := by decide +kernel
  accepted := by decide +kernel

def leaf0315 : Leaf 80 window where
  rectangle := ⟨(2771/12800),(11103/51200),(1261/2000),(101/160)⟩
  data := momentData0001
  roots := ![-477923467224755179552,-16890909791780213724,1144543815993830566,293626696923364099693,8313518322944434895,71333674491121646,204142329892053]
  phase_lower := by decide +kernel
  phase_upper := by decide +kernel
  accepted := by decide +kernel

def leaf0316 : Leaf 80 window where
  rectangle := ⟨(2771/12800),(5561/25600),(629/1000),(1261/2000)⟩
  data := momentData0001
  roots := ![-447026932060578912313,-16495763287650969489,1150584444703947651,295395624504930325808,8313518322944434895,71333674491121646,204142329892053]
  phase_lower := by decide +kernel
  phase_upper := by decide +kernel
  accepted := by decide +kernel

def leaf0317 : Leaf 80 window where
  rectangle := ⟨(5561/25600),(279/1280),(313/500),(629/1000)⟩
  data := momentData0001
  roots := ![-393273919954335113339,-15715650623837490439,1132622202004512546,298917681875280729326,8313518299712126629,71333674491121646,204142329892053]
  phase_lower := by decide +kernel
  phase_upper := by decide +kernel
  accepted := by decide +kernel

def leaf0318 : Leaf 80 window where
  rectangle := ⟨(2771/12800),(5561/25600),(251/400),(629/1000)⟩
  data := momentData0001
  roots := ![-438396121229692734369,-16345863100975995175,1147878766813089739,295374734104991719696,8313518322944434895,71333674491121646,204142329892053]
  phase_lower := by decide +kernel
  phase_upper := by decide +kernel
  accepted := by decide +kernel

def leaf0319 : Leaf 80 window where
  rectangle := ⟨(2771/12800),(5561/25600),(313/500),(251/400)⟩
  data := momentData0001
  roots := ![-429574818581916750742,-16195075574747726909,1145085119162844020,295353046059763370106,8313518322944434895,71333674491121646,204142329892053]
  phase_lower := by decide +kernel
  phase_upper := by decide +kernel
  accepted := by decide +kernel

end Erdos513.Certificates.ArithmeticA9Part1Data
