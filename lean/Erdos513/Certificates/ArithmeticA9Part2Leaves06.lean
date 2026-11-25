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

def leaf0192 : Leaf 80 window where
  rectangle := ⟨(14219/51200),(7119/25600),(561/800),(281/400)⟩
  data := momentData0003
  roots := ![198363503486954051745,47296919149851575291,39597148113237603,789332184158973,155206494328173,1555916603029172192,28486759853921654]
  phase_lower := by decide +kernel
  phase_upper := by decide +kernel
  accepted := by decide +kernel

def leaf0193 : Leaf 80 window where
  rectangle := ⟨(71/256),(14219/51200),(7/10),(561/800)⟩
  data := momentData0003
  roots := ![163934316365045687745,36559064469456320878,51481657893055474,824614062278481,155210388851587,1555916603005862604,28486759853921654]
  phase_lower := by decide +kernel
  phase_upper := by decide +kernel
  accepted := by decide +kernel

def leaf0194 : Leaf 80 window where
  rectangle := ⟨(71/256),(14219/51200),(561/800),(281/400)⟩
  data := momentData0003
  roots := ![194017476790955423233,49045331503705933285,51486736767431297,824006498050124,155210388851587,1555916603005862604,28486759853921654]
  phase_lower := by decide +kernel
  phase_upper := by decide +kernel
  accepted := by decide +kernel

def leaf0195 : Leaf 80 window where
  rectangle := ⟨(3531/12800),(71/256),(143/200),(18/25)⟩
  data := momentData0000
  roots := ![1696400059285151718862,225512688152703112017,223638061655712475,22185230160532373,1529828885579507,1758557879529226562,41244502962387272]
  phase_lower := by decide +kernel
  phase_upper := by decide +kernel
  accepted := by decide +kernel

def leaf0196 : Leaf 80 window where
  rectangle := ⟨(3531/12800),(71/256),(71/100),(143/200)⟩
  data := momentData0000
  roots := ![1856190443344565973256,137655436600943390119,231856512638344075,22194302505234147,1529828885579507,1758557879529226562,41244502962387272]
  phase_lower := by decide +kernel
  phase_upper := by decide +kernel
  accepted := by decide +kernel

def leaf0197 : Leaf 80 window where
  rectangle := ⟨(439/1600),(3531/12800),(143/200),(18/25)⟩
  data := momentData0000
  roots := ![1575651110478736861012,234190011030715049529,207326532614043335,22107023770064227,1530095566976676,1758557879512040238,41244502962387272]
  phase_lower := by decide +kernel
  phase_upper := by decide +kernel
  accepted := by decide +kernel

def leaf0198 : Leaf 80 window where
  rectangle := ⟨(439/1600),(3531/12800),(71/100),(143/200)⟩
  data := momentData0000
  roots := ![1732173084997834905366,146287270671596078288,214767112643050874,22115307569095000,1530095566976676,1758557879512040238,41244502962387272]
  phase_lower := by decide +kernel
  phase_upper := by decide +kernel
  accepted := by decide +kernel

def leaf0199 : Leaf 80 window where
  rectangle := ⟨(7081/25600),(71/256),(283/400),(71/100)⟩
  data := momentData0003
  roots := ![540835943541946502192,161432968279014924710,79945193699769854,922364836736487,155229860003026,1555916602982941510,28486759853921654]
  phase_lower := by decide +kernel
  phase_upper := by decide +kernel
  accepted := by decide +kernel

def leaf0200 : Leaf 80 window where
  rectangle := ⟨(7081/25600),(71/256),(141/200),(283/400)⟩
  data := momentData0003
  roots := ![474056154756932692469,131695790277129424607,79915392696595537,924715259452086,155229860003026,1555916602982941510,28486759853921654]
  phase_lower := by decide +kernel
  phase_upper := by decide +kernel
  accepted := by decide +kernel

def leaf0201 : Leaf 80 window where
  rectangle := ⟨(3531/12800),(7081/25600),(283/400),(71/100)⟩
  data := momentData0003
  roots := ![534267422791365895645,164885047008210956165,108761425984599612,1028260384336015,155241541521649,1555916602937099320,28486759853921654]
  phase_lower := by decide +kernel
  phase_upper := by decide +kernel
  accepted := by decide +kernel

def leaf0202 : Leaf 80 window where
  rectangle := ⟨(3531/12800),(7081/25600),(141/200),(283/400)⟩
  data := momentData0003
  roots := ![466634846634932005768,135148818092106631386,108587466968644759,1030462309786282,155241541521649,1555916602937099320,28486759853921654]
  phase_lower := by decide +kernel
  phase_upper := by decide +kernel
  accepted := by decide +kernel

def leaf0203 : Leaf 80 window where
  rectangle := ⟨(7081/25600),(71/256),(281/400),(141/200)⟩
  data := momentData0003
  roots := ![409924783653321281270,102526095878283119314,79872690130788783,927034315143168,155229860003026,1555916602982941510,28486759853921654]
  phase_lower := by decide +kernel
  phase_upper := by decide +kernel
  accepted := by decide +kernel

def leaf0204 : Leaf 80 window where
  rectangle := ⟨(14181/51200),(71/256),(561/800),(281/400)⟩
  data := momentData0003
  roots := ![189677186408395232107,50789070960815631818,64881209271749658,865044040282260,155218177605267,1555916602982941510,28486759853921654]
  phase_lower := by decide +kernel
  phase_upper := by decide +kernel
  accepted := by decide +kernel

def leaf0205 : Leaf 80 window where
  rectangle := ⟨(14181/51200),(71/256),(7/10),(561/800)⟩
  data := momentData0003
  roots := ![159379469185295404342,38223940339725521001,64874428973091250,865631015875899,155218177605267,1555916602982941510,28486759853921654]
  phase_lower := by decide +kernel
  phase_upper := by decide +kernel
  accepted := by decide +kernel

def leaf0206 : Leaf 80 window where
  rectangle := ⟨(7081/25600),(14181/51200),(561/800),(281/400)⟩
  data := momentData0003
  roots := ![185342632339273478372,52528143774051744079,78954836187765446,911315343495664,155225965968131,1555916602960020415,28486759853921654]
  phase_lower := by decide +kernel
  phase_upper := by decide +kernel
  accepted := by decide +kernel

def leaf0207 : Leaf 80 window where
  rectangle := ⟨(7081/25600),(14181/51200),(7/10),(561/800)⟩
  data := momentData0003
  roots := ![154830645398599858999,39891075598355457880,78931758469616182,911880865472542,155225965968131,1555916602960020415,28486759853921654]
  phase_lower := by decide +kernel
  phase_upper := by decide +kernel
  accepted := by decide +kernel

def leaf0208 : Leaf 80 window where
  rectangle := ⟨(3531/12800),(7081/25600),(281/400),(141/200)⟩
  data := momentData0003
  roots := ![401648995622138248391,105979726805060073360,108393974162434931,1032623778729658,155241541521649,1555916602937099320,28486759853921654]
  phase_lower := by decide +kernel
  phase_upper := by decide +kernel
  accepted := by decide +kernel

def leaf0209 : Leaf 80 window where
  rectangle := ⟨(14143/51200),(7081/25600),(561/800),(281/400)⟩
  data := momentData0003
  roots := ![181013814583590162022,54262556196285343259,93090364478140402,961677263531922,155229860003026,1555916602937099320,28486759853921654]
  phase_lower := by decide +kernel
  phase_upper := by decide +kernel
  accepted := by decide +kernel

def leaf0210 : Leaf 80 window where
  rectangle := ⟨(14143/51200),(7081/25600),(7/10),(561/800)⟩
  data := momentData0003
  roots := ![150287845004959051717,41559618524925465025,93027119745959897,962220792336554,155229860003026,1555916602937099320,28486759853921654]
  phase_lower := by decide +kernel
  phase_upper := by decide +kernel
  accepted := by decide +kernel

def leaf0211 : Leaf 80 window where
  rectangle := ⟨(3531/12800),(14143/51200),(561/800),(281/400)⟩
  data := momentData0003
  roots := ![176690733141345283061,55992314480387502550,107169035962001141,1015422926859905,155233753940239,1555916602914566719,28486759853921654]
  phase_lower := by decide +kernel
  phase_upper := by decide +kernel
  accepted := by decide +kernel

def leaf0212 : Leaf 80 window where
  rectangle := ⟨(3531/12800),(14143/51200),(7/10),(561/800)⟩
  data := momentData0003
  roots := ![145751068004372982495,43228851200163349860,107065785831946391,1015944635074554,155233753940239,1555916602914566719,28486759853921654]
  phase_lower := by decide +kernel
  phase_upper := by decide +kernel
  accepted := by decide +kernel

def leaf0213 : Leaf 80 window where
  rectangle := ⟨(7043/25600),(3531/12800),(283/400),(71/100)⟩
  data := momentData0003
  roots := ![527715956926441705063,168318597926831184564,137347219549501819,1145283534866801,155245435165861,1555916602892034117,28486759853921654]
  phase_lower := by decide +kernel
  phase_upper := by decide +kernel
  accepted := by decide +kernel

def leaf0214 : Leaf 80 window where
  rectangle := ⟨(7043/25600),(3531/12800),(141/200),(283/400)⟩
  data := momentData0003
  roots := ![459232881515161397405,138583312988601119182,137029036013261148,1147340640291906,155245435165861,1555916602892034117,28486759853921654]
  phase_lower := by decide +kernel
  phase_upper := by decide +kernel
  accepted := by decide +kernel

def leaf0215 : Leaf 80 window where
  rectangle := ⟨(439/1600),(7043/25600),(283/400),(71/100)⟩
  data := momentData0000
  roots := ![1429817967230768512641,73260426137115321830,204588044313331513,21562754111737945,1530095566976676,1758557879498978632,41244502962387272]
  phase_lower := by decide +kernel
  phase_upper := by decide +kernel
  accepted := by decide +kernel

def leaf0216 : Leaf 80 window where
  rectangle := ⟨(439/1600),(7043/25600),(141/200),(283/400)⟩
  data := momentData0000
  roots := ![1515861044643170668295,118882724925494758601,208163454146312046,21564058415403434,1530095566976676,1758557879498978632,41244502962387272]
  phase_lower := by decide +kernel
  phase_upper := by decide +kernel
  accepted := by decide +kernel

def leaf0217 : Leaf 80 window where
  rectangle := ⟨(7043/25600),(3531/12800),(281/400),(141/200)⟩
  data := momentData0003
  roots := ![393394843276390382533,109414821562308876062,136685966079482004,1149350286258515,155245435165861,1555916602892034117,28486759853921654]
  phase_lower := by decide +kernel
  phase_upper := by decide +kernel
  accepted := by decide +kernel

def leaf0218 : Leaf 80 window where
  rectangle := ⟨(2821/10240),(3531/12800),(561/800),(281/400)⟩
  data := momentData0003
  roots := ![172373388012538841488,57717424879229295145,121191003306148595,1071951263470442,155237647779777,1555916602892034117,28486759853921654]
  phase_lower := by decide +kernel
  phase_upper := by decide +kernel
  accepted := by decide +kernel

def leaf0219 : Leaf 80 window where
  rectangle := ⟨(2821/10240),(3531/12800),(7/10),(561/800)⟩
  data := momentData0003
  roots := ![141220314396841651334,44898164815703550054,121047908960274711,1072451788087047,155237647779777,1555916602892034117,28486759853921654]
  phase_lower := by decide +kernel
  phase_upper := by decide +kernel
  accepted := by decide +kernel

def leaf0220 : Leaf 80 window where
  rectangle := ⟨(7043/25600),(2821/10240),(561/800),(281/400)⟩
  data := momentData0003
  roots := ![168061779197170837302,59437893645681794232,135156418972144403,1130758524792826,155241541521649,1555916602869890009,28486759853921654]
  phase_lower := by decide +kernel
  phase_upper := by decide +kernel
  accepted := by decide +kernel

def leaf0221 : Leaf 80 window where
  rectangle := ⟨(7043/25600),(2821/10240),(7/10),(561/800)⟩
  data := momentData0003
  roots := ![136695584182365058232,46567040169520276181,134973641158988398,1131238780731210,155241541521649,1555916602869890009,28486759853921654]
  phase_lower := by decide +kernel
  phase_upper := by decide +kernel
  accepted := by decide +kernel

def leaf0222 : Leaf 80 window where
  rectangle := ⟨(439/1600),(7043/25600),(281/400),(141/200)⟩
  data := momentData0003
  roots := ![385162326616077683695,112831430027220259602,164749898091337263,1273534368697260,155257115512611,1555916602847745901,28486759853921654]
  phase_lower := by decide +kernel
  phase_upper := by decide +kernel
  accepted := by decide +kernel

def leaf0223 : Leaf 80 window where
  rectangle := ⟨(14067/51200),(7043/25600),(561/800),(281/400)⟩
  data := momentData0003
  roots := ![163755906695241270504,61153727032616073008,149065435216310908,1191426094934466,155249328712420,1555916602847745901,28486759853921654]
  phase_lower := by decide +kernel
  phase_upper := by decide +kernel
  accepted := by decide +kernel

end Erdos513.Certificates.ArithmeticA9Part2Data
