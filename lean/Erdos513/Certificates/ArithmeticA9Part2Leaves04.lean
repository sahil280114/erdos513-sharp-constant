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

def leaf0128 : Leaf 80 window where
  rectangle := ⟨(3607/12800),(7233/25600),(283/400),(71/100)⟩
  data := momentData0002
  roots := ![572067427904882484037,139748493688236956154,306913712074315010,3659941795151151,21206612291846,981152091639673950,19136026499883050]
  phase_lower := by decide +kernel
  phase_upper := by decide +kernel
  accepted := by decide +kernel

def leaf0129 : Leaf 80 window where
  rectangle := ⟨(3607/12800),(7233/25600),(141/200),(283/400)⟩
  data := momentData0002
  roots := ![500876721214573323448,119295304333735967554,306177049973785450,3661713321841015,21206612291846,981152091639673950,19136026499883050]
  phase_lower := by decide +kernel
  phase_upper := by decide +kernel
  accepted := by decide +kernel

def leaf0130 : Leaf 80 window where
  rectangle := ⟨(7233/25600),(1813/6400),(281/400),(141/200)⟩
  data := momentData0002
  roots := ![430795993529145720452,95705661782637995882,273703749576090220,3506095824863199,21178089599325,981152091692656368,19136026499883050]
  phase_lower := by decide +kernel
  phase_upper := by decide +kernel
  accepted := by decide +kernel

def leaf0131 : Leaf 80 window where
  rectangle := ⟨(2897/10240),(1813/6400),(7/10),(281/400)⟩
  data := momentData0002
  roots := ![325833954460174689516,74618271058064370443,256504958388912836,3421959941469078,21120928659456,981152091692656368,19136026499883050]
  phase_lower := by decide +kernel
  phase_upper := by decide +kernel
  accepted := by decide +kernel

def leaf0132 : Leaf 80 window where
  rectangle := ⟨(7233/25600),(2897/10240),(7/10),(561/800)⟩
  data := momentData0002
  roots := ![178903986524437607610,52800187039373547800,270251040211897904,3462899301069246,21178089599325,981152091666165159,19136026499883050]
  phase_lower := by decide +kernel
  phase_upper := by decide +kernel
  accepted := by decide +kernel

def leaf0133 : Leaf 80 window where
  rectangle := ⟨(7233/25600),(2897/10240),(561/800),(281/400)⟩
  data := momentData0002
  roots := ![211285566672192414067,61383996588064325713,270617349087646175,3462503176852759,21178089599325,981152091666165159,19136026499883050]
  phase_lower := by decide +kernel
  phase_upper := by decide +kernel
  accepted := by decide +kernel

def leaf0134 : Leaf 80 window where
  rectangle := ⟨(3607/12800),(7233/25600),(281/400),(141/200)⟩
  data := momentData0002
  roots := ![432236009343359189333,99230564291760703192,305384720496712395,3663408907466897,21206612291846,981152091639673950,19136026499883050]
  phase_lower := by decide +kernel
  phase_upper := by decide +kernel
  accepted := by decide +kernel

def leaf0135 : Leaf 80 window where
  rectangle := ⟨(14447/51200),(7233/25600),(561/800),(281/400)⟩
  data := momentData0002
  roots := ![211814467992174711823,63156230713104373022,286338864350054044,3540494445212453,21206612291846,981152091639673950,19136026499883050]
  phase_lower := by decide +kernel
  phase_upper := by decide +kernel
  accepted := by decide +kernel

def leaf0136 : Leaf 80 window where
  rectangle := ⟨(14447/51200),(7233/25600),(7/10),(561/800)⟩
  data := momentData0002
  roots := ![179209244892439486577,54576419045443737516,285944090685350301,3540887379763255,21206612291846,981152091639673950,19136026499883050]
  phase_lower := by decide +kernel
  phase_upper := by decide +kernel
  accepted := by decide +kernel

def leaf0137 : Leaf 80 window where
  rectangle := ⟨(3607/12800),(14447/51200),(561/800),(281/400)⟩
  data := momentData0002
  roots := ![212342606355592915312,64923809364306190059,301998470187691476,3618174819683725,21206612291846,981152091612566667,19136026499883050]
  phase_lower := by decide +kernel
  phase_upper := by decide +kernel
  accepted := by decide +kernel

def leaf0138 : Leaf 80 window where
  rectangle := ⟨(3607/12800),(14447/51200),(7/10),(561/800)⟩
  data := momentData0002
  roots := ![179514034041986946196,56348530488978807568,301575343933936390,3618564693247592,21206612291846,981152091612566667,19136026499883050]
  phase_lower := by decide +kernel
  phase_upper := by decide +kernel
  accepted := by decide +kernel

def leaf0139 : Leaf 80 window where
  rectangle := ⟨(1439/5120),(3607/12800),(283/400),(71/100)⟩
  data := momentData0002
  roots := ![575281191279614628124,143245338893313133563,338543971609344721,3816012346660224,21263542897078,981152091586691532,19136026499883050]
  phase_lower := by decide +kernel
  phase_upper := by decide +kernel
  accepted := by decide +kernel

def leaf0140 : Leaf 80 window where
  rectangle := ⟨(1439/5120),(3607/12800),(141/200),(283/400)⟩
  data := momentData0002
  roots := ![503202552501962081796,122797089345633222487,337710876226187236,3817764051769745,21263542897078,981152091586691532,19136026499883050]
  phase_lower := by decide +kernel
  phase_upper := by decide +kernel
  accepted := by decide +kernel

def leaf0141 : Leaf 80 window where
  rectangle := ⟨(897/3200),(1439/5120),(283/400),(71/100)⟩
  data := momentData0002
  roots := ![578485942866841407202,146723763720406238686,369924611874478302,3970755783808491,21348654149495,981152091534325189,19136026499883050]
  phase_lower := by decide +kernel
  phase_upper := by decide +kernel
  accepted := by decide +kernel

def leaf0142 : Leaf 80 window where
  rectangle := ⟨(897/3200),(1439/5120),(141/200),(283/400)⟩
  data := momentData0002
  roots := ![505521710550957868243,126280427954875460169,368995845960591841,3972489197025773,21348654149495,981152091534325189,19136026499883050]
  phase_lower := by decide +kernel
  phase_upper := by decide +kernel
  accepted := by decide +kernel

def leaf0143 : Leaf 80 window where
  rectangle := ⟨(1439/5120),(3607/12800),(281/400),(141/200)⟩
  data := momentData0002
  roots := ![433671696319049280398,102736947396020273849,336816331370128899,3819438625874317,21263542897078,981152091586691532,19136026499883050]
  phase_lower := by decide +kernel
  phase_upper := by decide +kernel
  accepted := by decide +kernel

def leaf0144 : Leaf 80 window where
  rectangle := ⟨(14409/51200),(3607/12800),(561/800),(281/400)⟩
  data := momentData0002
  roots := ![212869981762447024538,66686738664436713446,317596329342165686,3695538229277887,21235096673109,981152091586691532,19136026499883050]
  phase_lower := by decide +kernel
  phase_upper := by decide +kernel
  accepted := by decide +kernel

def leaf0145 : Leaf 80 window where
  rectangle := ⟨(14409/51200),(3607/12800),(7/10),(561/800)⟩
  data := momentData0002
  roots := ![179818353973079986467,58116473574051820507,317144962404036424,3695925162517123,21235096673109,981152091586691532,19136026499883050]
  phase_lower := by decide +kernel
  phase_upper := by decide +kernel
  accepted := by decide +kernel

def leaf0146 : Leaf 80 window where
  rectangle := ⟨(1439/5120),(14409/51200),(561/800),(281/400)⟩
  data := momentData0002
  roots := ![213396594212737039500,68445024736262879803,333132604340902411,3772579297877155,21263542897078,981152091560200323,19136026499883050]
  phase_lower := by decide +kernel
  phase_upper := by decide +kernel
  accepted := by decide +kernel

def leaf0147 : Leaf 80 window where
  rectangle := ⟨(1439/5120),(14409/51200),(7/10),(561/800)⟩
  data := momentData0002
  roots := ![180122204685718607388,59880207116370395543,332653108328238099,3772963404066471,21263542897078,981152091560200323,19136026499883050]
  phase_lower := by decide +kernel
  phase_upper := by decide +kernel
  accepted := by decide +kernel

def leaf0148 : Leaf 80 window where
  rectangle := ⟨(897/3200),(1439/5120),(281/400),(141/200)⟩
  data := momentData0002
  roots := ![435103054456215993647,106224859872999519743,367999894112460979,3974144350641544,21348654149495,981152091534325189,19136026499883050]
  phase_lower := by decide +kernel
  phase_upper := by decide +kernel
  accepted := by decide +kernel

def leaf0149 : Leaf 80 window where
  rectangle := ⟨(14371/51200),(1439/5120),(561/800),(281/400)⟩
  data := momentData0002
  roots := ![213922443706462960198,70198673702551625749,348607457497145906,3849293267702424,21320321483860,981152091534325189,19136026499883050]
  phase_lower := by decide +kernel
  phase_upper := by decide +kernel
  accepted := by decide +kernel

def leaf0150 : Leaf 80 window where
  rectangle := ⟨(14371/51200),(1439/5120),(7/10),(561/800)⟩
  data := momentData0002
  roots := ![180425586179902808961,61639695562458082441,348099943725336552,3849674653300360,21320321483860,981152091534325189,19136026499883050]
  phase_lower := by decide +kernel
  phase_upper := by decide +kernel
  accepted := by decide +kernel

def leaf0151 : Leaf 80 window where
  rectangle := ⟨(897/3200),(14371/51200),(561/800),(281/400)⟩
  data := momentData0002
  roots := ![214447530243624786631,71947691686069887906,364021050909958955,3925675932520798,21348654149495,981152091509066129,19136026499883050]
  phase_lower := by decide +kernel
  phase_upper := by decide +kernel
  accepted := by decide +kernel

def leaf0152 : Leaf 80 window where
  rectangle := ⟨(897/3200),(14371/51200),(7/10),(561/800)⟩
  data := momentData0002
  roots := ![180728498455632591184,63394908178131174378,363485630400334362,3926054697689449,21348654149495,981152091509066129,19136026499883050]
  phase_lower := by decide +kernel
  phase_upper := by decide +kernel
  accepted := by decide +kernel

def leaf0153 : Leaf 80 window where
  rectangle := ⟨(3569/12800),(897/3200),(143/200),(18/25)⟩
  data := momentData0000
  roots := ![1939831704619958793732,207875660478406654115,257054003032085496,22368111641596858,1529274829830903,1758557879566005295,41244502962387272]
  phase_lower := by decide +kernel
  phase_upper := by decide +kernel
  accepted := by decide +kernel

def leaf0154 : Leaf 80 window where
  rectangle := ⟨(3569/12800),(897/3200),(71/100),(143/200)⟩
  data := momentData0000
  roots := ![2106211633307798719697,120110862935116400391,266866265237683861,22378815294648707,1529274829830903,1758557879566005295,41244502962387272]
  phase_lower := by decide +kernel
  phase_upper := by decide +kernel
  accepted := by decide +kernel

def leaf0155 : Leaf 80 window where
  rectangle := ⟨(71/256),(3569/12800),(143/200),(18/25)⟩
  data := momentData0000
  roots := ![1817793590665559029769,216741406621509089107,240212945317904967,22272126586254659,1529555439494190,1758557879547444066,41244502962387272]
  phase_lower := by decide +kernel
  phase_upper := by decide +kernel
  accepted := by decide +kernel

def leaf0156 : Leaf 80 window where
  rectangle := ⟨(71/256),(3569/12800),(71/100),(143/200)⟩
  data := momentData0000
  roots := ![1980869959447887244700,128930135128889504516,249221911597084924,22282005695326206,1529555439494190,1758557879547444066,41244502962387272]
  phase_lower := by decide +kernel
  phase_upper := by decide +kernel
  accepted := by decide +kernel

def leaf0157 : Leaf 80 window where
  rectangle := ⟨(7157/25600),(897/3200),(283/400),(71/100)⟩
  data := momentData0002
  roots := ![581681682666562821272,150183816814382987709,401056949631702235,4124140723712898,21405206974799,981152091483190995,19136026499883050]
  phase_lower := by decide +kernel
  phase_upper := by decide +kernel
  accepted := by decide +kernel

def leaf0158 : Leaf 80 window where
  rectangle := ⟨(7157/25600),(897/3200),(141/200),(283/400)⟩
  data := momentData0002
  roots := ![507834195361560682790,129745368875064233008,400033271906331113,4125857201210846,21405206974799,981152091483190995,19136026499883050]
  phase_lower := by decide +kernel
  phase_upper := by decide +kernel
  accepted := by decide +kernel

def leaf0159 : Leaf 80 window where
  rectangle := ⟨(3569/12800),(7157/25600),(283/400),(71/100)⟩
  data := momentData0002
  roots := ![584868410678778870332,153625546820110096811,431942298160796157,4276142854920875,21489757166911,981152091432672875,19136026499883050]
  phase_lower := by decide +kernel
  phase_upper := by decide +kernel
  accepted := by decide +kernel

end Erdos513.Certificates.ArithmeticA9Part2Data
