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

def leaf0096 : Leaf 80 window where
  rectangle := ⟨(1477/5120),(14789/51200),(281/400),(563/800)⟩
  data := momentData0001
  roots := ![784278876033733496790,110212957617961380094,975293992865527724,11549134030712888858,17222228031109851809,173024789609447818,2674546157705694]
  phase_lower := by decide +kernel
  phase_upper := by decide +kernel
  accepted := by decide +kernel

def leaf0097 : Leaf 80 window where
  rectangle := ⟨(14789/51200),(1851/6400),(561/800),(281/400)⟩
  data := momentData0001
  roots := ![734178835623201831794,108163801999803392947,959055128079541248,11549536243139094040,17222228080447369118,173024789581499781,2674546157705694]
  phase_lower := by decide +kernel
  phase_upper := by decide +kernel
  accepted := by decide +kernel

def leaf0098 : Leaf 80 window where
  rectangle := ⟨(14789/51200),(1851/6400),(7/10),(561/800)⟩
  data := momentData0002
  roots := ![173642803844879504790,22109083262359207241,36418333964015458,2101764904847206,20569979019560,981152092154096265,19136026499883050]
  phase_lower := by decide +kernel
  phase_upper := by decide +kernel
  accepted := by decide +kernel

def leaf0099 : Leaf 80 window where
  rectangle := ⟨(1477/5120),(14789/51200),(7/10),(281/400)⟩
  data := momentData0002
  roots := ![320897425419522850151,47303014526973737721,30437786295590118,2205723026594178,20599343744031,981152092123908608,19136026499883050]
  phase_lower := by decide +kernel
  phase_upper := by decide +kernel
  accepted := by decide +kernel

def leaf0100 : Leaf 80 window where
  rectangle := ⟨(3683/12800),(1477/5120),(281/400),(141/200)⟩
  data := momentData0002
  roots := ![420594675350996859441,70508703565655019838,45807349009052408,2375784903504384,20687187825889,981152092093104876,19136026499883050]
  phase_lower := by decide +kernel
  phase_upper := by decide +kernel
  accepted := by decide +kernel

def leaf0101 : Leaf 80 window where
  rectangle := ⟨(3683/12800),(1477/5120),(7/10),(281/400)⟩
  data := momentData0002
  roots := ![361749217903645960577,51038198619028931899,45756219281542726,2377676211832580,20687187825889,981152092093104876,19136026499883050]
  phase_lower := by decide +kernel
  phase_upper := by decide +kernel
  accepted := by decide +kernel

def leaf0102 : Leaf 80 window where
  rectangle := ⟨(229/800),(3683/12800),(141/200),(71/100)⟩
  data := momentData0002
  roots := ![859628824918362902099,146751445630492583150,114691743018400935,2767085446170834,20832771520892,981152092033345638,19136026499883050]
  phase_lower := by decide +kernel
  phase_upper := by decide +kernel
  accepted := by decide +kernel

def leaf0103 : Leaf 80 window where
  rectangle := ⟨(7347/25600),(3683/12800),(281/400),(141/200)⟩
  data := momentData0002
  roots := ![422064993034873973033,74164607681138416586,78310780097010417,2539443202741692,20745543901832,981152092033345638,19136026499883050]
  phase_lower := by decide +kernel
  phase_upper := by decide +kernel
  accepted := by decide +kernel

def leaf0104 : Leaf 80 window where
  rectangle := ⟨(7347/25600),(3683/12800),(7/10),(281/400)⟩
  data := momentData0002
  roots := ![362308414447289109441,54722583707868758953,78239651768626089,2541286674637675,20745543901832,981152092033345638,19136026499883050]
  phase_lower := by decide +kernel
  phase_upper := by decide +kernel
  accepted := by decide +kernel

def leaf0105 : Leaf 80 window where
  rectangle := ⟨(229/800),(7347/25600),(281/400),(141/200)⟩
  data := momentData0002
  roots := ![423530981880227708809,77801650948678993464,111512334987124106,2702690203292218,20832771520892,981152091974818548,19136026499883050]
  phase_lower := by decide +kernel
  phase_upper := by decide +kernel
  accepted := by decide +kernel

def leaf0106 : Leaf 80 window where
  rectangle := ⟨(229/800),(7347/25600),(7/10),(281/400)⟩
  data := momentData0002
  roots := ![362865632306733374679,58388044991963967474,111330401633876661,2704490924523836,20832771520892,981152091974818548,19136026499883050]
  phase_lower := by decide +kernel
  phase_upper := by decide +kernel
  accepted := by decide +kernel

def leaf0107 : Leaf 80 window where
  rectangle := ⟨(729/2560),(229/800),(143/200),(18/25)⟩
  data := momentData0002
  roots := ![1147592836311411405369,237979604611517226498,182951253214836043,3082388897350459,20948510031029,981152091916291458,19136026499883050]
  phase_lower := by decide +kernel
  phase_upper := by decide +kernel
  accepted := by decide +kernel

def leaf0108 : Leaf 80 window where
  rectangle := ⟨(729/2560),(229/800),(71/100),(143/200)⟩
  data := momentData0002
  roots := ![1000842976547108885366,195188673268201530107,182308666868131834,3090719201059464,20948510031029,981152091916291458,19136026499883050]
  phase_lower := by decide +kernel
  phase_upper := by decide +kernel
  accepted := by decide +kernel

def leaf0109 : Leaf 80 window where
  rectangle := ⟨(1813/6400),(729/2560),(143/200),(18/25)⟩
  data := momentData0002
  roots := ![1159205258909476941624,245016555483422872850,249428254452201785,3410200724574331,21092290098949,981152091802933727,19136026499883050]
  phase_lower := by decide +kernel
  phase_upper := by decide +kernel
  accepted := by decide +kernel

def leaf0110 : Leaf 80 window where
  rectangle := ⟨(1813/6400),(729/2560),(71/100),(143/200)⟩
  data := momentData0002
  roots := ![1008884372354626941126,202249388740042808755,248474804203396759,3418357012849078,21092290098949,981152091802933727,19136026499883050]
  phase_lower := by decide +kernel
  phase_upper := by decide +kernel
  accepted := by decide +kernel

def leaf0111 : Leaf 80 window where
  rectangle := ⟨(729/2560),(229/800),(141/200),(71/100)⟩
  data := momentData0002
  roots := ![864108171586487696480,153907421047165179831,181537357712303957,3098554779316820,20948510031029,981152091916291458,19136026499883050]
  phase_lower := by decide +kernel
  phase_upper := by decide +kernel
  accepted := by decide +kernel

def leaf0112 : Leaf 80 window where
  rectangle := ⟨(7309/25600),(229/800),(281/400),(141/200)⟩
  data := momentData0002
  roots := ![424992641887058066769,81419882145859562359,144459905992356609,2865286546914001,20890720927744,981152091916291458,19136026499883050]
  phase_lower := by decide +kernel
  phase_upper := by decide +kernel
  accepted := by decide +kernel

def leaf0113 : Leaf 80 window where
  rectangle := ⟨(7309/25600),(229/800),(7/10),(281/400)⟩
  data := momentData0002
  roots := ![363420871481978756297,62034615559539935462,144164733419701458,2867048872129535,20890720927744,981152091916291458,19136026499883050]
  phase_lower := by decide +kernel
  phase_upper := by decide +kernel
  accepted := by decide +kernel

def leaf0114 : Leaf 80 window where
  rectangle := ⟨(729/2560),(7309/25600),(281/400),(141/200)⟩
  data := momentData0002
  roots := ![426449973055365046914,85019350050262935159,177151505466878663,3027050167211011,20948510031029,981152091859612592,19136026499883050]
  phase_lower := by decide +kernel
  phase_upper := by decide +kernel
  accepted := by decide +kernel

def leaf0115 : Leaf 80 window where
  rectangle := ⟨(729/2560),(7309/25600),(7/10),(281/400)⟩
  data := momentData0002
  roots := ![363974131973025254289,65662332205378270590,176743975204602357,3028777837172835,20948510031029,981152091859612592,19136026499883050]
  phase_lower := by decide +kernel
  phase_upper := by decide +kernel
  accepted := by decide +kernel

def leaf0116 : Leaf 80 window where
  rectangle := ⟨(7271/25600),(729/2560),(141/200),(71/100)⟩
  data := momentData0002
  roots := ![787831751104332184718,157408639650498687466,213216556656956144,3253220328507052,21034896005899,981152091802933727,19136026499883050]
  phase_lower := by decide +kernel
  phase_upper := by decide +kernel
  accepted := by decide +kernel

def leaf0117 : Leaf 80 window where
  rectangle := ⟨(1813/6400),(7271/25600),(141/200),(71/100)⟩
  data := momentData0002
  roots := ![790258557243466338420,160940518003450472233,246002203451639578,3416598042567223,21092290098949,981152091747487010,19136026499883050]
  phase_lower := by decide +kernel
  phase_upper := by decide +kernel
  accepted := by decide +kernel

def leaf0118 : Leaf 80 window where
  rectangle := ⟨(7271/25600),(729/2560),(281/400),(141/200)⟩
  data := momentData0002
  roots := ![427902975385148649243,88600103439471923754,209588462627777692,3187841175973240,21034896005899,981152091802933727,19136026499883050]
  phase_lower := by decide +kernel
  phase_upper := by decide +kernel
  accepted := by decide +kernel

def leaf0119 : Leaf 80 window where
  rectangle := ⟨(7271/25600),(729/2560),(7/10),(281/400)⟩
  data := momentData0002
  roots := ![364525413779872868657,69271234421033275768,209069451618852196,3189537417381233,21034896005899,981152091802933727,19136026499883050]
  phase_lower := by decide +kernel
  phase_upper := by decide +kernel
  accepted := by decide +kernel

def leaf0120 : Leaf 80 window where
  rectangle := ⟨(1813/6400),(7271/25600),(281/400),(141/200)⟩
  data := momentData0002
  roots := ![429351648876408873755,92162191091069340033,241772103231947893,3347551214108842,21092290098949,981152091747487010,19136026499883050]
  phase_lower := by decide +kernel
  phase_upper := by decide +kernel
  accepted := by decide +kernel

def leaf0121 : Leaf 80 window where
  rectangle := ⟨(1813/6400),(7271/25600),(7/10),(281/400)⟩
  data := momentData0002
  roots := ![365074716902521599403,72861363698093826221,241142483844494777,3349218822933661,21092290098949,981152091747487010,19136026499883050]
  phase_lower := by decide +kernel
  phase_upper := by decide +kernel
  accepted := by decide +kernel

def leaf0122 : Leaf 80 window where
  rectangle := ⟨(3607/12800),(1813/6400),(143/200),(18/25)⟩
  data := momentData0002
  roots := ![1170752821012938323309,251980139954147704229,314868146145014895,3733145298149619,21206612291846,981152091692656368,19136026499883050]
  phase_lower := by decide +kernel
  phase_upper := by decide +kernel
  accepted := by decide +kernel

def leaf0123 : Leaf 80 window where
  rectangle := ⟨(3607/12800),(1813/6400),(71/100),(143/200)⟩
  data := momentData0002
  roots := ![1016879520147326304966,209236489992850269671,313608709394593000,3741158118095722,21206612291846,981152091692656368,19136026499883050]
  phase_lower := by decide +kernel
  phase_upper := by decide +kernel
  accepted := by decide +kernel

def leaf0124 : Leaf 80 window where
  rectangle := ⟨(897/3200),(3607/12800),(143/200),(18/25)⟩
  data := momentData0000
  roots := ![2062514401148351010753,198914943764669480357,274239545223780956,22473587073512916,1528986261974259,1758557879584910252,41244502962387272]
  phase_lower := by decide +kernel
  phase_upper := by decide +kernel
  accepted := by decide +kernel

def leaf0125 : Leaf 80 window where
  rectangle := ⟨(897/3200),(3607/12800),(71/100),(143/200)⟩
  data := momentData0000
  roots := ![2232215464924300398247,111197116699306056656,284869088466300571,22485132544194206,1528986261974259,1758557879584910252,41244502962387272]
  phase_lower := by decide +kernel
  phase_upper := by decide +kernel
  accepted := by decide +kernel

def leaf0126 : Leaf 80 window where
  rectangle := ⟨(7233/25600),(1813/6400),(283/400),(71/100)⟩
  data := momentData0002
  roots := ![568844652742644974937,136233179460310990275,275032513025195844,3502584344936136,21178089599325,981152091692656368,19136026499883050]
  phase_lower := by decide +kernel
  phase_upper := by decide +kernel
  accepted := by decide +kernel

def leaf0127 : Leaf 80 window where
  rectangle := ⟨(7233/25600),(1813/6400),(141/200),(283/400)⟩
  data := momentData0002
  roots := ![498544216688791593195,115775024205582142957,274393051002536238,3504377425526045,21178089599325,981152091692656368,19136026499883050]
  phase_lower := by decide +kernel
  phase_upper := by decide +kernel
  accepted := by decide +kernel

end Erdos513.Certificates.ArithmeticA9Part2Data
