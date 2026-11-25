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

def leaf0064 : Leaf 80 window where
  rectangle := ⟨(3721/12800),(7461/25600),(281/400),(141/200)⟩
  data := momentData0001
  roots := ![883967068995841308053,101290292118108631023,884929357350891037,11676890204300271981,17222228383198373192,173024789466214127,2674546157705694]
  phase_lower := by decide +kernel
  phase_upper := by decide +kernel
  accepted := by decide +kernel

def leaf0065 : Leaf 80 window where
  rectangle := ⟨(14903/51200),(7461/25600),(561/800),(281/400)⟩
  data := momentData0001
  roots := ![663962570315259811429,96876389045459401304,860321870172590382,11549417865806181997,17222228383198373192,173024789438266090,2674546157705694]
  phase_lower := by decide +kernel
  phase_upper := by decide +kernel
  accepted := by decide +kernel

def leaf0066 : Leaf 80 window where
  rectangle := ⟨(14903/51200),(7461/25600),(7/10),(561/800)⟩
  data := momentData0001
  roots := ![627772093123540177305,96791100456729519745,860312553106367561,11549829700323476119,17222228383198373192,173024789438266090,2674546157705694]
  phase_lower := by decide +kernel
  phase_upper := by decide +kernel
  accepted := by decide +kernel

def leaf0067 : Leaf 80 window where
  rectangle := ⟨(3721/12800),(14903/51200),(561/800),(281/400)⟩
  data := momentData0001
  roots := ![675702855514655213876,98769202476460249447,876935644843136477,11549437847447548093,17222228331930967254,173024789466214127,2674546157705694]
  phase_lower := by decide +kernel
  phase_upper := by decide +kernel
  accepted := by decide +kernel

def leaf0068 : Leaf 80 window where
  rectangle := ⟨(3721/12800),(14903/51200),(7/10),(561/800)⟩
  data := momentData0001
  roots := ![639274415819976941124,98678619671354054055,876926968128120687,11549849672513714623,17222228331930967254,173024789466214127,2674546157705694]
  phase_lower := by decide +kernel
  phase_upper := by decide +kernel
  accepted := by decide +kernel

def leaf0069 : Leaf 80 window where
  rectangle := ⟨(7423/25600),(3721/12800),(283/400),(71/100)⟩
  data := momentData0001
  roots := ![1063288939742386757588,106554725788818501919,918238126141825257,11673323184249166590,17222228280989339260,173024789515123192,2674546157705694]
  phase_lower := by decide +kernel
  phase_upper := by decide +kernel
  accepted := by decide +kernel

def leaf0070 : Leaf 80 window where
  rectangle := ⟨(7423/25600),(3721/12800),(141/200),(283/400)⟩
  data := momentData0001
  roots := ![984351749442265950006,105668963076715473580,918229055619593095,11675163566582156047,17222228280989339260,173024789515123192,2674546157705694]
  phase_lower := by decide +kernel
  phase_upper := by decide +kernel
  accepted := by decide +kernel

def leaf0071 : Leaf 80 window where
  rectangle := ⟨(1851/6400),(7423/25600),(283/400),(71/100)⟩
  data := momentData0001
  roots := ![1088930855029094184817,110289517379716924621,951254670826482481,11673362928618588106,17222228180076748522,173024789560538753,2674546157705694]
  phase_lower := by decide +kernel
  phase_upper := by decide +kernel
  accepted := by decide +kernel

def leaf0072 : Leaf 80 window where
  rectangle := ⟨(1851/6400),(7423/25600),(141/200),(283/400)⟩
  data := momentData0001
  roots := ![1009052252048080423065,109414884379260788474,951250788749579341,11675203239463741172,17222228180076748522,173024789560538753,2674546157705694]
  phase_lower := by decide +kernel
  phase_upper := by decide +kernel
  accepted := by decide +kernel

def leaf0073 : Leaf 80 window where
  rectangle := ⟨(7423/25600),(3721/12800),(281/400),(141/200)⟩
  data := momentData0001
  roots := ![907784121052375890406,105055107630897189769,918210872064057506,11676930211610578644,17222228280989339260,173024789515123192,2674546157705694]
  phase_lower := by decide +kernel
  phase_upper := by decide +kernel
  accepted := by decide +kernel

def leaf0074 : Leaf 80 window where
  rectangle := ⟨(2973/10240),(3721/12800),(561/800),(281/400)⟩
  data := momentData0001
  roots := ![687428110988155256702,100657392546213576983,893485910977237074,11549457727747792976,17222228280989339260,173024789487175155,2674546157705694]
  phase_lower := by decide +kernel
  phase_upper := by decide +kernel
  accepted := by decide +kernel

def leaf0075 : Leaf 80 window where
  rectangle := ⟨(2973/10240),(3721/12800),(7/10),(561/800)⟩
  data := momentData0001
  roots := ![650762012178590526081,100561726765063142947,893477872357382207,11549869543408387296,17222228280989339260,173024789487175155,2674546157705694]
  phase_lower := by decide +kernel
  phase_upper := by decide +kernel
  accepted := by decide +kernel

def leaf0076 : Leaf 80 window where
  rectangle := ⟨(7423/25600),(2973/10240),(561/800),(281/400)⟩
  data := momentData0001
  roots := ![699138336735759939908,102540952687929790438,909972830626557169,11549477507087664253,17222228230371804515,173024789515123192,2674546157705694]
  phase_lower := by decide +kernel
  phase_upper := by decide +kernel
  accepted := by decide +kernel

def leaf0077 : Leaf 80 window where
  rectangle := ⟨(7423/25600),(2973/10240),(7/10),(561/800)⟩
  data := momentData0001
  roots := ![662234882199380932170,102440402810809429520,909965427849954417,11549889313388077526,17222228230371804515,173024789515123192,2674546157705694]
  phase_lower := by decide +kernel
  phase_upper := by decide +kernel
  accepted := by decide +kernel

def leaf0078 : Leaf 80 window where
  rectangle := ⟨(1851/6400),(7423/25600),(281/400),(141/200)⟩
  data := momentData0001
  roots := ![931539870371209480469,108800806957016261975,951237757933752511,11676969812041613903,17222228180076748522,173024789560538753,2674546157705694]
  phase_lower := by decide +kernel
  phase_upper := by decide +kernel
  accepted := by decide +kernel

def leaf0079 : Leaf 80 window where
  rectangle := ⟨(14827/51200),(7423/25600),(561/800),(281/400)⟩
  data := momentData0001
  roots := ![710833532757469263490,104419877312409148614,926396565635904981,11549497185847014790,17222228180076748522,173024789536084220,2674546157705694]
  phase_lower := by decide +kernel
  phase_upper := by decide +kernel
  accepted := by decide +kernel

def leaf0080 : Leaf 80 window where
  rectangle := ⟨(14827/51200),(7423/25600),(7/10),(561/800)⟩
  data := momentData0001
  roots := ![673693025882348159393,104314630802134422449,926389796454872586,11549908982832474351,17222228180076748522,173024789536084220,2674546157705694]
  phase_lower := by decide +kernel
  phase_upper := by decide +kernel
  accepted := by decide +kernel

def leaf0081 : Leaf 80 window where
  rectangle := ⟨(1851/6400),(14827/51200),(561/800),(281/400)⟩
  data := momentData0001
  roots := ![722513699053283227453,106294161716181652069,942757277643216408,11549516764404803153,17222228130102451490,173024789560538753,2674546157705694]
  phase_lower := by decide +kernel
  phase_upper := by decide +kernel
  accepted := by decide +kernel

def leaf0082 : Leaf 80 window where
  rectangle := ⟨(5927/20480),(14827/51200),(7/10),(561/800)⟩
  data := momentData0001
  roots := ![663340331881909413613,105205184051018206966,934001846497416371,11549899199080819183,17222228130102451490,173024789550058239,2674546157705694]
  phase_lower := by decide +kernel
  phase_upper := by decide +kernel
  accepted := by decide +kernel

def leaf0083 : Leaf 80 window where
  rectangle := ⟨(1851/6400),(5927/20480),(1121/1600),(561/800)⟩
  data := momentData0001
  roots := ![618127930408402430213,105093960830122876577,938507477951494336,11485354269463588019,17222228105235144476,173024789560538753,2674546157705694]
  phase_lower := by decide +kernel
  phase_upper := by decide +kernel
  accepted := by decide +kernel

def leaf0084 : Leaf 80 window where
  rectangle := ⟨(1851/6400),(5927/20480),(7/10),(1121/1600)⟩
  data := momentData0001
  roots := ![599486225536839437656,105055549390003936246,938505869261483318,11485455826762095737,17222228105235144476,173024789560538753,2674546157705694]
  phase_lower := by decide +kernel
  phase_upper := by decide +kernel
  accepted := by decide +kernel

def leaf0085 : Leaf 80 window where
  rectangle := ⟨(3683/12800),(1851/6400),(143/200),(18/25)⟩
  data := momentData0001
  roots := ![1738379478644171330451,126631952649600553541,1034185814000682634,11912361153111659301,17222228080447369118,173024789654863379,2674546157705694]
  phase_lower := by decide +kernel
  phase_upper := by decide +kernel
  accepted := by decide +kernel

def leaf0086 : Leaf 80 window where
  rectangle := ⟨(3683/12800),(1851/6400),(71/100),(143/200)⟩
  data := momentData0001
  roots := ![1564286134297520533987,123671110625994610822,1034300015879952816,11920555584006020231,17222228080447369118,173024789654863379,2674546157705694]
  phase_lower := by decide +kernel
  phase_upper := by decide +kernel
  accepted := by decide +kernel

def leaf0087 : Leaf 80 window where
  rectangle := ⟨(229/800),(3683/12800),(143/200),(18/25)⟩
  data := momentData0000
  roots := ![2559691013001844409402,162112252028846863980,345845471040399740,22998478928207949,1527753503522829,1758557879667748334,41244502962387272]
  phase_lower := by decide +kernel
  phase_upper := by decide +kernel
  accepted := by decide +kernel

def leaf0088 : Leaf 80 window where
  rectangle := ⟨(229/800),(3683/12800),(71/100),(143/200)⟩
  data := momentData0000
  roots := ![2742852368956209147965,74790434249253268335,359877727896765075,23013552037486399,1527753503522829,1758557879667748334,41244502962387272]
  phase_lower := by decide +kernel
  phase_upper := by decide +kernel
  accepted := by decide +kernel

def leaf0089 : Leaf 80 window where
  rectangle := ⟨(1477/5120),(1851/6400),(283/400),(71/100)⟩
  data := momentData0001
  roots := ![1114506639581991829327,114006015127254765338,984017965414434257,11673402267800164850,17222228080447369118,173024789609447818,2674546157705694]
  phase_lower := by decide +kernel
  phase_upper := by decide +kernel
  accepted := by decide +kernel

def leaf0090 : Leaf 80 window where
  rectangle := ⟨(1477/5120),(1851/6400),(141/200),(283/400)⟩
  data := momentData0001
  roots := ![1033689033631661282687,113141720255516139395,984019232916416985,11675242507841534044,17222228080447369118,173024789609447818,2674546157705694]
  phase_lower := by decide +kernel
  phase_upper := by decide +kernel
  accepted := by decide +kernel

def leaf0091 : Leaf 80 window where
  rectangle := ⟨(3683/12800),(1477/5120),(283/400),(71/100)⟩
  data := momentData0001
  roots := ![1140016293401079691119,117704177754926638335,1016529307602426729,11673441204860342693,17222227982088214871,173024789654863379,2674546157705694]
  phase_lower := by decide +kernel
  phase_upper := by decide +kernel
  accepted := by decide +kernel

def leaf0092 : Leaf 80 window where
  rectangle := ⟨(3683/12800),(1477/5120),(141/200),(283/400)⟩
  data := momentData0001
  roots := ![1058262094193008528870,116849509650887347072,1016535686176355543,11675281374777086601,17222227982088214871,173024789654863379,2674546157705694]
  phase_lower := by decide +kernel
  phase_upper := by decide +kernel
  accepted := by decide +kernel

def leaf0093 : Leaf 80 window where
  rectangle := ⟨(14789/51200),(1851/6400),(281/400),(563/800)⟩
  data := momentData0001
  roots := ![772393036296635457901,108345182399008821897,959059472113819428,11549114642301107653,17222228080447369118,173024789581499781,2674546157705694]
  phase_lower := by decide +kernel
  phase_upper := by decide +kernel
  accepted := by decide +kernel

def leaf0094 : Leaf 80 window where
  rectangle := ⟨(14789/51200),(1851/6400),(563/800),(141/200)⟩
  data := momentData0001
  roots := ![811205062169251597967,108593243688500734942,959062653923462032,11548683366421400376,17222228080447369118,173024789581499781,2674546157705694]
  phase_lower := by decide +kernel
  phase_upper := by decide +kernel
  accepted := by decide +kernel

def leaf0095 : Leaf 80 window where
  rectangle := ⟨(1477/5120),(14789/51200),(563/800),(141/200)⟩
  data := momentData0001
  roots := ![823326223502523261412,110462401348229763353,975296542983423064,11548702763899416592,17222228031109851809,173024789609447818,2674546157705694]
  phase_lower := by decide +kernel
  phase_upper := by decide +kernel
  accepted := by decide +kernel

end Erdos513.Certificates.ArithmeticA9Part2Data
