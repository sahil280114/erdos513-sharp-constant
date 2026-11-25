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

def leaf0544 : Leaf 80 window where
  rectangle := ⟨(1471/6400),(5903/25600),(7/10),(281/400)⟩
  data := momentData0000
  roots := ![-591805697963539818311,307926547325475297653,410141197246077313,21782933783134503,1535391516491244,1758557879185156356,41244502962387272]
  phase_lower := by decide +kernel
  phase_upper := by decide +kernel
  accepted := by decide +kernel

def leaf0545 : Leaf 80 window where
  rectangle := ⟨(2923/12800),(1471/6400),(143/200),(18/25)⟩
  data := momentData0000
  roots := ![33622450043609668338,459344039081609144601,447278165518176038,22177903725242386,1535498201825843,1758557879184125176,41244502962387272]
  phase_lower := by decide +kernel
  phase_upper := by decide +kernel
  accepted := by decide +kernel

def leaf0546 : Leaf 80 window where
  rectangle := ⟨(2923/12800),(1471/6400),(71/100),(143/200)⟩
  data := momentData0000
  roots := ![-109725956174638132435,370260411421958536334,443268555668442333,22170680819767643,1535498201825843,1758557879184125176,41244502962387272]
  phase_lower := by decide +kernel
  phase_upper := by decide +kernel
  accepted := by decide +kernel

def leaf0547 : Leaf 80 window where
  rectangle := ⟨(363/1600),(2923/12800),(143/200),(18/25)⟩
  data := momentData0000
  roots := ![-4236029194240111065,465281831265294838684,464888233880826390,22216679427453127,1535601730690922,1758557879178281826,41244502962387272]
  phase_lower := by decide +kernel
  phase_upper := by decide +kernel
  accepted := by decide +kernel

def leaf0548 : Leaf 80 window where
  rectangle := ⟨(363/1600),(2923/12800),(71/100),(143/200)⟩
  data := momentData0000
  roots := ![-136386828750440827678,376167041775688040694,460688375008946729,22209193061071191,1535601730690922,1758557879178281826,41244502962387272]
  phase_lower := by decide +kernel
  phase_upper := by decide +kernel
  accepted := by decide +kernel

def leaf0549 : Leaf 80 window where
  rectangle := ⟨(2923/12800),(1471/6400),(141/200),(71/100)⟩
  data := momentData0000
  roots := ![-232678520775683012160,308374039398867398977,438934112206089942,22162006364031063,1535498201825843,1758557879184125176,41244502962387272]
  phase_lower := by decide +kernel
  phase_upper := by decide +kernel
  accepted := by decide +kernel

def leaf0550 : Leaf 80 window where
  rectangle := ⟨(1173/5120),(1471/6400),(281/400),(141/200)⟩
  data := momentData0000
  roots := ![-550454333700953754192,263524473648304969561,421095729099452371,21806809628487886,1535445056921526,1758557879182406544,41244502962387272]
  phase_lower := by decide +kernel
  phase_upper := by decide +kernel
  accepted := by decide +kernel

def leaf0551 : Leaf 80 window where
  rectangle := ⟨(1173/5120),(1471/6400),(7/10),(281/400)⟩
  data := momentData0000
  roots := ![-607020391575574333684,309227577566449066664,418709335724290110,21803973555569161,1535445056921526,1758557879182406544,41244502962387272]
  phase_lower := by decide +kernel
  phase_upper := by decide +kernel
  accepted := by decide +kernel

def leaf0552 : Leaf 80 window where
  rectangle := ⟨(2923/12800),(1173/5120),(281/400),(141/200)⟩
  data := momentData0000
  roots := ![-565163060286846019072,264845538552182480197,429638274897428176,21827995782904778,1535498201825843,1758557879179656732,41244502962387272]
  phase_lower := by decide +kernel
  phase_upper := by decide +kernel
  accepted := by decide +kernel

def leaf0553 : Leaf 80 window where
  rectangle := ⟨(2923/12800),(1173/5120),(7/10),(281/400)⟩
  data := momentData0000
  roots := ![-622186436677391894221,310520181754786000297,427194604097811757,21825129191378965,1535498201825843,1758557879179656732,41244502962387272]
  phase_lower := by decide +kernel
  phase_upper := by decide +kernel
  accepted := by decide +kernel

def leaf0554 : Leaf 80 window where
  rectangle := ⟨(363/1600),(2923/12800),(141/200),(71/100)⟩
  data := momentData0000
  roots := ![-261160904270692199601,313138678667469929386,456150756405293584,22200262888844677,1535601730690922,1758557879178281826,41244502962387272]
  phase_lower := by decide +kernel
  phase_upper := by decide +kernel
  accepted := by decide +kernel

def leaf0555 : Leaf 80 window where
  rectangle := ⟨(5827/25600),(2923/12800),(281/400),(141/200)⟩
  data := momentData0000
  roots := ![-579824619737965321616,266158020518346753371,438097930706328113,21849283777931346,1535550163953814,1758557879176906920,41244502962387272]
  phase_lower := by decide +kernel
  phase_upper := by decide +kernel
  accepted := by decide +kernel

def leaf0556 : Leaf 80 window where
  rectangle := ⟨(5827/25600),(2923/12800),(7/10),(281/400)⟩
  data := momentData0000
  roots := ![-637303833268992499922,311804387264195986221,435597538437624232,21846387334798054,1535550163953814,1758557879176906920,41244502962387272]
  phase_lower := by decide +kernel
  phase_upper := by decide +kernel
  accepted := by decide +kernel

def leaf0557 : Leaf 80 window where
  rectangle := ⟨(363/1600),(5827/25600),(281/400),(141/200)⟩
  data := momentData0000
  roots := ![-594439012054311661824,267461947518906975354,446475234466854067,21870660706132587,1535601730690922,1758557879173813382,41244502962387272]
  phase_lower := by decide +kernel
  phase_upper := by decide +kernel
  accepted := by decide +kernel

def leaf0558 : Leaf 80 window where
  rectangle := ⟨(363/1600),(5827/25600),(7/10),(561/800)⟩
  data := momentData0000
  roots := ![-762877775161700026684,283700618185680986846,440257231212836031,21719719698286836,1535601730690922,1758557879173813382,41244502962387272]
  phase_lower := by decide +kernel
  phase_upper := by decide +kernel
  accepted := by decide +kernel

def leaf0559 : Leaf 80 window where
  rectangle := ⟨(363/1600),(5827/25600),(561/800),(281/400)⟩
  data := momentData0000
  roots := ![-734149035507797634627,260765857380061950190,441566620669798102,21720510630262979,1535601730690922,1758557879173813382,41244502962387272]
  phase_lower := by decide +kernel
  phase_upper := by decide +kernel
  accepted := by decide +kernel

def leaf0560 : Leaf 80 window where
  rectangle := ⟨(577/2560),(363/1600),(143/200),(18/25)⟩
  data := momentData0000
  roots := ![-28921741240816103234,471142361433767227951,482155991512310315,22255885918236958,1535701316510902,1758557879172782202,41244502962387272]
  phase_lower := by decide +kernel
  phase_upper := by decide +kernel
  accepted := by decide +kernel

def leaf0561 : Leaf 80 window where
  rectangle := ⟨(577/2560),(363/1600),(71/100),(143/200)⟩
  data := momentData0000
  roots := ![-162878265507420442022,381996814298511043499,477769584541212565,22248146527211923,1535701316510902,1758557879172782202,41244502962387272]
  phase_lower := by decide +kernel
  phase_upper := by decide +kernel
  accepted := by decide +kernel

def leaf0562 : Leaf 80 window where
  rectangle := ⟨(1433/6400),(577/2560),(143/200),(18/25)⟩
  data := momentData0000
  roots := ![-53449828048483341074,476926135545752639085,499085903390581934,22295425278603210,1535797747217753,1758557879167626305,41244502962387272]
  phase_lower := by decide +kernel
  phase_upper := by decide +kernel
  accepted := by decide +kernel

def leaf0563 : Leaf 80 window where
  rectangle := ⟨(1433/6400),(577/2560),(71/100),(143/200)⟩
  data := momentData0000
  roots := ![-189200266445576975463,387750232310745565841,494516600933232867,22287442920452005,1535797747217753,1758557879167626305,41244502962387272]
  phase_lower := by decide +kernel
  phase_upper := by decide +kernel
  accepted := by decide +kernel

def leaf0564 : Leaf 80 window where
  rectangle := ⟨(577/2560),(363/1600),(141/200),(71/100)⟩
  data := momentData0000
  roots := ![-289462014859513231193,317887219821890094097,473032742994242576,22238971046665824,1535701316510902,1758557879172782202,41244502962387272]
  phase_lower := by decide +kernel
  phase_upper := by decide +kernel
  accepted := by decide +kernel

def leaf0565 : Leaf 80 window where
  rectangle := ⟨(5789/25600),(363/1600),(281/400),(141/200)⟩
  data := momentData0000
  roots := ![-609006237235885039695,268757347525972332417,454770722368449883,21892114085260814,1535652114837819,1758557879171407296,41244502962387272]
  phase_lower := by decide +kernel
  phase_upper := by decide +kernel
  accepted := by decide +kernel

def leaf0566 : Leaf 80 window where
  rectangle := ⟨(5789/25600),(363/1600),(7/10),(561/800)⟩
  data := momentData0000
  roots := ![-777953684206403333623,284964983521341006696,448428153831043068,21741974954954980,1535652114837819,1758557879171407296,41244502962387272]
  phase_lower := by decide +kernel
  phase_upper := by decide +kernel
  accepted := by decide +kernel

def leaf0567 : Leaf 80 window where
  rectangle := ⟨(5789/25600),(363/1600),(561/800),(281/400)⟩
  data := momentData0000
  roots := ![-748998611102621522131,262044205750240412863,449765932210309828,21742773299053993,1535652114837819,1758557879171407296,41244502962387272]
  phase_lower := by decide +kernel
  phase_upper := by decide +kernel
  accepted := by decide +kernel

def leaf0568 : Leaf 80 window where
  rectangle := ⟨(577/2560),(5789/25600),(281/400),(141/200)⟩
  data := momentData0000
  roots := ![-623526295282685455231,270044248511652010834,462984928849301391,21913631848782224,1535701316510902,1758557879169001211,41244502962387272]
  phase_lower := by decide +kernel
  phase_upper := by decide +kernel
  accepted := by decide +kernel

def leaf0569 : Leaf 80 window where
  rectangle := ⟨(577/2560),(5789/25600),(7/10),(561/800)⟩
  data := momentData0000
  roots := ![-792980762466717413166,286221052634207462424,456519015699851411,21764284077720275,1535701316510902,1758557879169001211,41244502962387272]
  phase_lower := by decide +kernel
  phase_upper := by decide +kernel
  accepted := by decide +kernel

def leaf0570 : Leaf 80 window where
  rectangle := ⟨(577/2560),(5789/25600),(561/800),(281/400)⟩
  data := momentData0000
  roots := ![-763800096264911599612,263314166481157279976,457884904749550626,21765089652199987,1535701316510902,1758557879169001211,41244502962387272]
  phase_lower := by decide +kernel
  phase_upper := by decide +kernel
  accepted := by decide +kernel

def leaf0571 : Leaf 80 window where
  rectangle := ⟨(1433/6400),(577/2560),(141/200),(71/100)⟩
  data := momentData0000
  roots := ![-317581852542146106937,322616302409840006192,489584437053263344,22278032150606384,1535797747217753,1758557879167626305,41244502962387272]
  phase_lower := by decide +kernel
  phase_upper := by decide +kernel
  accepted := by decide +kernel

def leaf0572 : Leaf 80 window where
  rectangle := ⟨(5751/25600),(577/2560),(281/400),(141/200)⟩
  data := momentData0000
  roots := ![-637999186194712908429,271322678448055196880,471118386596336385,21935202336497640,1535750123013165,1758557879166251399,41244502962387272]
  phase_lower := by decide +kernel
  phase_upper := by decide +kernel
  accepted := by decide +kernel

def leaf0573 : Leaf 80 window where
  rectangle := ⟨(5751/25600),(577/2560),(7/10),(561/800)⟩
  data := momentData0000
  roots := ![-807959009942642265317,287468852831611497714,464530341505417279,21786635469746460,1535750123013165,1758557879166251399,41244502962387272]
  phase_lower := by decide +kernel
  phase_upper := by decide +kernel
  accepted := by decide +kernel

def leaf0574 : Leaf 80 window where
  rectangle := ⟨(5751/25600),(577/2560),(561/800),(281/400)⟩
  data := momentData0000
  roots := ![-778553490994667867070,264575767179950720785,465924064797818676,21787448096887437,1535750123013165,1758557879166251399,41244502962387272]
  phase_lower := by decide +kernel
  phase_upper := by decide +kernel
  accepted := by decide +kernel

def leaf0575 : Leaf 80 window where
  rectangle := ⟨(1433/6400),(5751/25600),(281/400),(141/200)⟩
  data := momentData0000
  roots := ![-652424909971967399292,272592665307291076827,479171626545224634,21956814285263656,1535797747217753,1758557879163845314,41244502962387272]
  phase_lower := by decide +kernel
  phase_upper := by decide +kernel
  accepted := by decide +kernel

end Erdos513.Certificates.ArithmeticA9Part2Data
