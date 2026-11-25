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

def leaf0608 : Leaf 80 window where
  rectangle := ⟨(5599/25600),(2809/12800),(281/400),(141/200)⟩
  data := momentData0000
  roots := ![-752084296639105889918,281248516818429312589,533342438671408377,22108391928622393,1536112187338215,1758557879147690169,41244502962387272]
  phase_lower := by decide +kernel
  phase_upper := by decide +kernel
  accepted := by decide +kernel

def leaf0609 : Leaf 80 window where
  rectangle := ⟨(5599/25600),(2809/12800),(7/10),(561/800)⟩
  data := momentData0000
  roots := ![-926027081512028896309,297156850333933886002,525820042777943032,21971831358500085,1536112187338215,1758557879147690169,41244502962387272]
  phase_lower := by decide +kernel
  phase_upper := by decide +kernel
  accepted := by decide +kernel

def leaf0610 : Leaf 80 window where
  rectangle := ⟨(5599/25600),(2809/12800),(561/800),(281/400)⟩
  data := momentData0000
  roots := ![-894849393261500845911,274370924470435210286,527426705531047344,21969644254803181,1536112187338215,1758557879147690169,41244502962387272]
  phase_lower := by decide +kernel
  phase_upper := by decide +kernel
  accepted := by decide +kernel

def leaf0611 : Leaf 80 window where
  rectangle := ⟨(279/1280),(5599/25600),(281/400),(141/200)⟩
  data := momentData0000
  roots := ![-766132683338176682091,282451966056257449564,540772839768271061,22129974765572634,1536153897962660,1758557879145284084,41244502962387272]
  phase_lower := by decide +kernel
  phase_upper := by decide +kernel
  accepted := by decide +kernel

def leaf0612 : Leaf 80 window where
  rectangle := ⟨(279/1280),(5599/25600),(7/10),(561/800)⟩
  data := momentData0000
  roots := ![-940565851928450701907,298331459122077603017,533138870274347219,21995304565175161,1536153897962660,1758557879145284084,41244502962387272]
  phase_lower := by decide +kernel
  phase_upper := by decide +kernel
  accepted := by decide +kernel

def leaf0613 : Leaf 80 window where
  rectangle := ⟨(279/1280),(5599/25600),(561/800),(281/400)⟩
  data := momentData0000
  roots := ![-909169974098452823163,275558527201335430617,534770960517139634,21993130290078625,1536153897962660,1758557879145284084,41244502962387272]
  phase_lower := by decide +kernel
  phase_upper := by decide +kernel
  accepted := by decide +kernel

def leaf0614 : Leaf 80 window where
  rectangle := ⟨(2771/12800),(279/1280),(143/200),(18/25)⟩
  data := momentData0000
  roots := ![-173725883503188215337,504711373813796456715,578821998910471004,22495116041840507,1536236135404377,1758557879144596631,41244502962387272]
  phase_lower := by decide +kernel
  phase_upper := by decide +kernel
  accepted := by decide +kernel

def leaf0615 : Leaf 80 window where
  rectangle := ⟨(2771/12800),(279/1280),(71/100),(143/200)⟩
  data := momentData0000
  roots := ![-318268733854013429159,415389620924221708606,573391339584466889,22486057137649861,1536236135404377,1758557879144596631,41244502962387272]
  phase_lower := by decide +kernel
  phase_upper := by decide +kernel
  accepted := by decide +kernel

def leaf0616 : Leaf 80 window where
  rectangle := ⟨(43/200),(2771/12800),(143/200),(18/25)⟩
  data := momentData0000
  roots := ![-197308218877402927200,510045236720112859423,593816959365162449,22534931929953361,1536314827399025,1758557879140471913,41244502962387272]
  phase_lower := by decide +kernel
  phase_upper := by decide +kernel
  accepted := by decide +kernel

def leaf0617 : Leaf 80 window where
  rectangle := ⟨(43/200),(2771/12800),(71/100),(143/200)⟩
  data := momentData0000
  roots := ![-343574119879231477194,420695481599603790983,588224323494915276,22525683001348927,1536314827399025,1758557879140471913,41244502962387272]
  phase_lower := by decide +kernel
  phase_upper := by decide +kernel
  accepted := by decide +kernel

def leaf0618 : Leaf 80 window where
  rectangle := ⟨(2771/12800),(279/1280),(141/200),(71/100)⟩
  data := momentData0000
  roots := ![-455461947362488147922,345871040406160449327,567539291348953693,22475607325264190,1536236135404377,1758557879144596631,41244502962387272]
  phase_lower := by decide +kernel
  phase_upper := by decide +kernel
  accepted := by decide +kernel

def leaf0619 : Leaf 80 window where
  rectangle := ⟨(5561/25600),(279/1280),(281/400),(141/200)⟩
  data := momentData0000
  roots := ![-780133902902474511928,283647223965900956895,548127722681403685,22153232601111812,1536195213974101,1758557879143221725,41244502962387272]
  phase_lower := by decide +kernel
  phase_upper := by decide +kernel
  accepted := by decide +kernel

def leaf0620 : Leaf 80 window where
  rectangle := ⟨(11141/51200),(279/1280),(7/10),(281/400)⟩
  data := momentData0000
  roots := ![-862102843202518833702,327819364489086120384,541210580546761163,22142816632758702,1536174752850181,1758557879142877999,41244502962387272]
  phase_lower := by decide +kernel
  phase_upper := by decide +kernel
  accepted := by decide +kernel

def leaf0621 : Leaf 80 window where
  rectangle := ⟨(5561/25600),(11141/51200),(7/10),(561/800)⟩
  data := momentData0000
  roots := ![-980514827586974977779,298983821475517568583,540347781569611324,22012668449965943,1536195213974101,1758557879141503093,41244502962387272]
  phase_lower := by decide +kernel
  phase_upper := by decide +kernel
  accepted := by decide +kernel

def leaf0622 : Leaf 80 window where
  rectangle := ⟨(5561/25600),(11141/51200),(561/800),(281/400)⟩
  data := momentData0000
  roots := ![-948844317042830506116,276225302217382106390,542003674240079359,22010788051779956,1536195213974101,1758557879141503093,41244502962387272]
  phase_lower := by decide +kernel
  phase_upper := by decide +kernel
  accepted := by decide +kernel

def leaf0623 : Leaf 80 window where
  rectangle := ⟨(2771/12800),(5561/25600),(281/400),(141/200)⟩
  data := momentData0000
  roots := ![-794087955331999379429,284834318519469020856,555407600833895746,22176803534440712,1536236135404377,1758557879141503093,41244502962387272]
  phase_lower := by decide +kernel
  phase_upper := by decide +kernel
  accepted := by decide +kernel

def leaf0624 : Leaf 80 window where
  rectangle := ⟨(11103/51200),(5561/25600),(7/10),(561/800)⟩
  data := momentData0000
  roots := ![-987698104693471256812,299565889072037207169,543942448681833212,22024373168297851,1536215281350155,1758557879140815640,41244502962387272]
  phase_lower := by decide +kernel
  phase_upper := by decide +kernel
  accepted := by decide +kernel

def leaf0625 : Leaf 80 window where
  rectangle := ⟨(11103/51200),(5561/25600),(561/800),(281/400)⟩
  data := momentData0000
  roots := ![-955919244605808405116,276813784644395855718,545610836418796291,22022497050324360,1536215281350155,1758557879140815640,41244502962387272]
  phase_lower := by decide +kernel
  phase_upper := by decide +kernel
  accepted := by decide +kernel

def leaf0626 : Leaf 80 window where
  rectangle := ⟨(2771/12800),(11103/51200),(7/10),(561/800)⟩
  data := momentData0000
  roots := ![-994869174103870228996,300145964962038587566,547518708664727158,22036054776881346,1536236135404377,1758557879139784460,41244502962387272]
  phase_lower := by decide +kernel
  phase_upper := by decide +kernel
  accepted := by decide +kernel

def leaf0627 : Leaf 80 window where
  rectangle := ⟨(2771/12800),(11103/51200),(561/800),(281/400)⟩
  data := momentData0000
  roots := ![-962982149560652851610,277400253456421435869,549199527474194800,22034182913015377,1536236135404377,1758557879139784460,41244502962387272]
  phase_lower := by decide +kernel
  phase_upper := by decide +kernel
  accepted := by decide +kernel

def leaf0628 : Leaf 80 window where
  rectangle := ⟨(43/200),(2771/12800),(141/200),(71/100)⟩
  data := momentData0000
  roots := ![-482494147607992088572,350427326560536050287,582199292225728066,22515050436627450,1536314827399025,1758557879140471913,41244502962387272]
  phase_lower := by decide +kernel
  phase_upper := by decide +kernel
  accepted := by decide +kernel

def leaf0629 : Leaf 80 window where
  rectangle := ⟨(5523/25600),(2771/12800),(281/400),(141/200)⟩
  data := momentData0000
  roots := ![-807994840626751284593,286013277689070827720,562612985897578707,22200272487459673,1536275481905552,1758557879139440734,41244502962387272]
  phase_lower := by decide +kernel
  phase_upper := by decide +kernel
  accepted := by decide +kernel

def leaf0630 : Leaf 80 window where
  rectangle := ⟨(2213/10240),(2771/12800),(7/10),(561/800)⟩
  data := momentData0000
  roots := ![-1002028035818171894331,300724052558938102735,551076624463785346,22047712435073655,1536255808780932,1758557879138753281,41244502962387272]
  phase_lower := by decide +kernel
  phase_upper := by decide +kernel
  accepted := by decide +kernel

def leaf0631 : Leaf 80 window where
  rectangle := ⟨(2213/10240),(2771/12800),(561/800),(281/400)⟩
  data := momentData0000
  roots := ![-970033031907363845599,277984712104351118000,552769810570639461,22045844799286778,1536255808780932,1758557879138753281,41244502962387272]
  phase_lower := by decide +kernel
  phase_upper := by decide +kernel
  accepted := by decide +kernel

def leaf0632 : Leaf 80 window where
  rectangle := ⟨(5523/25600),(2213/10240),(7/10),(561/800)⟩
  data := momentData0000
  roots := ![-1009174689836376252818,301300155276152145637,554616258916690489,22059345320082413,1536275481905552,1758557879137722101,41244502962387272]
  phase_lower := by decide +kernel
  phase_upper := by decide +kernel
  accepted := by decide +kernel

def leaf0633 : Leaf 80 window where
  rectangle := ⟨(5523/25600),(2213/10240),(561/800),(281/400)⟩
  data := momentData0000
  roots := ![-977071891645941387082,278567164039077173267,556321748764310442,22057481886424156,1536275481905552,1758557879137722101,41244502962387272]
  phase_lower := by decide +kernel
  phase_upper := by decide +kernel
  accepted := by decide +kernel

def leaf0634 : Leaf 80 window where
  rectangle := ⟨(43/200),(5523/25600),(281/400),(141/200)⟩
  data := momentData0000
  roots := ![-821854558786730227421,287184129446815563757,569744387793026007,22223633128807059,1536314827399025,1758557879137378375,41244502962387272]
  phase_lower := by decide +kernel
  phase_upper := by decide +kernel
  accepted := by decide +kernel

def leaf0635 : Leaf 80 window where
  rectangle := ⟨(11027/51200),(5523/25600),(7/10),(561/800)⟩
  data := momentData0000
  roots := ![-1016309136158483304456,301874276527097109230,558137674753315819,22070952626724610,1536295154778247,1758557879137034648,41244502962387272]
  phase_lower := by decide +kernel
  phase_upper := by decide +kernel
  accepted := by decide +kernel

def leaf0636 : Leaf 80 window where
  rectangle := ⟨(11027/51200),(5523/25600),(561/800),(281/400)⟩
  data := momentData0000
  roots := ![-984098728776385476059,279147612711491872829,559855405003203497,22069093369323831,1536295154778247,1758557879137034648,41244502962387272]
  phase_lower := by decide +kernel
  phase_upper := by decide +kernel
  accepted := by decide +kernel

def leaf0637 : Leaf 80 window where
  rectangle := ⟨(43/200),(11027/51200),(7/10),(561/800)⟩
  data := momentData0000
  roots := ![-1023431374784493049246,302446419725189386478,561640934595725103,22082533567187895,1536314827399025,1758557879135659742,41244502962387272]
  phase_lower := by decide +kernel
  phase_upper := by decide +kernel
  accepted := by decide +kernel

def leaf0638 : Leaf 80 window where
  rectangle := ⟨(43/200),(11027/51200),(561/800),(281/400)⟩
  data := momentData0000
  roots := ![-991113543298696112531,279726061572487487840,563370842127129979,22080678460254114,1536314827399025,1758557879135659742,41244502962387272]
  phase_lower := by decide +kernel
  phase_upper := by decide +kernel
  accepted := by decide +kernel

end Erdos513.Certificates.ArithmeticA9Part2Data
