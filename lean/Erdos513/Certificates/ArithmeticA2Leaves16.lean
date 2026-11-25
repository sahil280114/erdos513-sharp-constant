import Erdos513.Certificates.ArithmeticA2Moments09
import Erdos513.Certificates.ArithmeticA2Moments10

/- Original A2 integer rows with proposed endpoint enclosures. All proof
fields below are checked in the Lean kernel; no external computation is trusted. -/
set_option maxHeartbeats 0
set_option maxRecDepth 300000
set_option Elab.async false

namespace Erdos513.Certificates.ArithmeticA2Data
open ArithmeticA2Certificate ArithmeticRows EndpointInterval

def leaf1024 : Leaf 80 where
  rectangle := ⟨(33/100),(67/200),(19/32),(39/64)⟩
  data := momentData0317
  roots := ![1634532114537576973226,1521932357355154842685,34954185346116385836895,9215691347556720758418,78052885082027945679256]
  phase_lower := by decide +kernel
  phase_upper := by decide +kernel
  accepted := by decide +kernel

def leaf1025 : Leaf 80 where
  rectangle := ⟨(33/100),(17/50),(9/16),(19/32)⟩
  data := momentData0317
  roots := ![3271245222394504179349,3069626310811328800359,36507306992501016648178,9866309993492941889375,78270526091820735509701]
  phase_lower := by decide +kernel
  phase_upper := by decide +kernel
  accepted := by decide +kernel

def leaf1026 : Leaf 80 where
  rectangle := ⟨(13/40),(33/100),(39/64),(5/8)⟩
  data := momentData0319
  roots := ![1802825273166373637304,1309179297695320477575,13372483520618317622593,25727856694087670173757,99632624493895076582240]
  phase_lower := by decide +kernel
  phase_upper := by decide +kernel
  accepted := by decide +kernel

def leaf1027 : Leaf 80 where
  rectangle := ⟨(13/40),(33/100),(19/32),(39/64)⟩
  data := momentData0319
  roots := ![1802825273166373637304,1309179297695320477575,13372483520618317622593,25727856694087670173757,99632624493895076582240]
  phase_lower := by decide +kernel
  phase_upper := by decide +kernel
  accepted := by decide +kernel

def leaf1028 : Leaf 80 where
  rectangle := ⟨(8/25),(13/40),(39/64),(5/8)⟩
  data := momentData0316
  roots := ![1008704433364086897144,655237484142945350176,5913932384445723953044,27199652315464598318416,100151903090249458171408]
  phase_lower := by decide +kernel
  phase_upper := by decide +kernel
  accepted := by decide +kernel

def leaf1029 : Leaf 80 where
  rectangle := ⟨(8/25),(13/40),(19/32),(39/64)⟩
  data := momentData0316
  roots := ![1008704433364086897144,655237484142945350176,5913932384445723953044,27199652315464598318416,100151903090249458171408]
  phase_lower := by decide +kernel
  phase_upper := by decide +kernel
  accepted := by decide +kernel

def leaf1030 : Leaf 80 where
  rectangle := ⟨(8/25),(33/100),(9/16),(19/32)⟩
  data := momentData0316
  roots := ![2840391469461757111735,1906217526284291228879,7237426795243498910968,27658547529259778959891,100367992318061537630967]
  phase_lower := by decide +kernel
  phase_upper := by decide +kernel
  accepted := by decide +kernel

def leaf1031 : Leaf 80 where
  rectangle := ⟨(8/25),(17/50),(1/2),(9/16)⟩
  data := momentData0317
  roots := ![3634323106811450414977,3197227169083220975393,36708117378872095468152,10198334376587116407251,78270832846366527457230]
  phase_lower := by decide +kernel
  phase_upper := by decide +kernel
  accepted := by decide +kernel

def leaf1032 : Leaf 80 where
  rectangle := ⟨(8/25),(17/50),(7/16),(1/2)⟩
  data := momentData0320
  roots := ![210651895040393794631292,624825567082838066281,19317742309444588266343,22872514769141867140451,10593961343375459836730]
  phase_lower := by decide +kernel
  phase_upper := by decide +kernel
  accepted := by decide +kernel

def leaf1033 : Leaf 80 where
  rectangle := ⟨(8/25),(17/50),(3/8),(7/16)⟩
  data := momentData0320
  roots := ![210651895040393794631292,624825567082838066281,19317742309444588266343,22872514769141867140451,10593961343375459836730]
  phase_lower := by decide +kernel
  phase_upper := by decide +kernel
  accepted := by decide +kernel

def leaf1034 : Leaf 80 where
  rectangle := ⟨(8/25),(17/50),(1/4),(3/8)⟩
  data := momentData0320
  roots := ![210651895040393794631292,624825567082838066281,19317742309444588266343,22872514769141867140451,10593961343375459836730]
  phase_lower := by decide +kernel
  phase_upper := by decide +kernel
  accepted := by decide +kernel

def leaf1035 : Leaf 80 where
  rectangle := ⟨(8/25),(17/50),0,(1/4)⟩
  data := momentData0321
  roots := ![223390017425705229347307,569259405270416283859,16086452532099332965380,19852493440261275541544,12494712524617536106269]
  phase_lower := by decide +kernel
  phase_upper := by decide +kernel
  accepted := by decide +kernel

def leaf1036 : Leaf 80 where
  rectangle := ⟨(17/50),(9/25),(15/16),1⟩
  data := momentData0323
  roots := ![5892638815797339887141,125822327975491194390648,49433671710010556286881,286192960240729690405,6523209405228839089927]
  phase_lower := by decide +kernel
  phase_upper := by decide +kernel
  accepted := by decide +kernel

def leaf1037 : Leaf 80 where
  rectangle := ⟨(17/50),(9/25),(7/8),(15/16)⟩
  data := momentData0323
  roots := ![5892638815797339887141,125822327975491194390648,49433671710010556286881,286192960240729690405,6523209405228839089927]
  phase_lower := by decide +kernel
  phase_upper := by decide +kernel
  accepted := by decide +kernel

def leaf1038 : Leaf 80 where
  rectangle := ⟨(7/20),(9/25),(27/32),(7/8)⟩
  data := momentData0323
  roots := ![4450780241082574456451,125269736312681269711899,49381371053835032105778,273279485938691438731,6523192184932189241398]
  phase_lower := by decide +kernel
  phase_upper := by decide +kernel
  accepted := by decide +kernel

def leaf1039 : Leaf 80 where
  rectangle := ⟨(7/20),(9/25),(13/16),(27/32)⟩
  data := momentData0323
  roots := ![4450780241082574456451,125269736312681269711899,49381371053835032105778,273279485938691438731,6523192184932189241398]
  phase_lower := by decide +kernel
  phase_upper := by decide +kernel
  accepted := by decide +kernel

def leaf1040 : Leaf 80 where
  rectangle := ⟨(17/50),(7/20),(27/32),(7/8)⟩
  data := momentData0323
  roots := ![4202794536011726151362,118735180231516635252701,45408728694767570330135,248808749262087766369,5665011755189436443503]
  phase_lower := by decide +kernel
  phase_upper := by decide +kernel
  accepted := by decide +kernel

def leaf1041 : Leaf 80 where
  rectangle := ⟨(17/50),(7/20),(13/16),(27/32)⟩
  data := momentData0323
  roots := ![4202794536011726151362,118735180231516635252701,45408728694767570330135,248808749262087766369,5665011755189436443503]
  phase_lower := by decide +kernel
  phase_upper := by decide +kernel
  accepted := by decide +kernel

def leaf1042 : Leaf 80 where
  rectangle := ⟨(71/200),(9/25),(25/32),(13/16)⟩
  data := momentData0325
  roots := ![2265556141125548332548,125098072495341863363712,49252799946321605294724,365072399283632338104,6569344379842984913394]
  phase_lower := by decide +kernel
  phase_upper := by decide +kernel
  accepted := by decide +kernel

def leaf1043 : Leaf 80 where
  rectangle := ⟨(7/20),(71/200),(25/32),(13/16)⟩
  data := momentData0325
  roots := ![2205749802260059834498,121822466839524325392508,47247065580867672797505,350355104619687235993,6125035360523741790306]
  phase_lower := by decide +kernel
  phase_upper := by decide +kernel
  accepted := by decide +kernel

def leaf1044 : Leaf 80 where
  rectangle := ⟨(71/200),(9/25),(49/64),(25/32)⟩
  data := momentData0326
  roots := ![2120983631754021043265,110453944559936519184438,41111795259174201110390,4733013237816278466411,3670565868012644199314]
  phase_lower := by decide +kernel
  phase_upper := by decide +kernel
  accepted := by decide +kernel

def leaf1045 : Leaf 80 where
  rectangle := ⟨(143/400),(9/25),(3/4),(49/64)⟩
  data := momentData0327
  roots := ![1003755736827903019956,97924972117548542224759,35919001379754023721842,8204594404785945571236,1778867127240091221747]
  phase_lower := by decide +kernel
  phase_upper := by decide +kernel
  accepted := by decide +kernel

def leaf1046 : Leaf 80 where
  rectangle := ⟨(71/200),(143/400),(3/4),(49/64)⟩
  data := momentData0327
  roots := ![990389340534259687257,96643271067045818393061,35181714081779147523763,7979255522071207757022,1717747013819199378746]
  phase_lower := by decide +kernel
  phase_upper := by decide +kernel
  accepted := by decide +kernel

def leaf1047 : Leaf 80 where
  rectangle := ⟨(7/20),(71/200),(49/64),(25/32)⟩
  data := momentData0326
  roots := ![2063825034898654671913,107563182881655934095101,39435917834796820125120,4475426198759245858867,3422213097350874722765]
  phase_lower := by decide +kernel
  phase_upper := by decide +kernel
  accepted := by decide +kernel

def leaf1048 : Leaf 80 where
  rectangle := ⟨(141/400),(71/200),(3/4),(49/64)⟩
  data := momentData0328
  roots := ![993574217899538631070,100685911697313914996853,35534639928960806931520,6993251576913871303057,2357864231440208905160]
  phase_lower := by decide +kernel
  phase_upper := by decide +kernel
  accepted := by decide +kernel

def leaf1049 : Leaf 80 where
  rectangle := ⟨(7/20),(141/400),(3/4),(49/64)⟩
  data := momentData0328
  roots := ![979700850165358049629,99347224768505417441874,34794323281066749804902,6797914738583874377151,2275705715918686821953]
  phase_lower := by decide +kernel
  phase_upper := by decide +kernel
  accepted := by decide +kernel

def leaf1050 : Leaf 80 where
  rectangle := ⟨(69/200),(7/20),(25/32),(13/16)⟩
  data := momentData0329
  roots := ![2134084158951229994283,118802394339938987123254,45253676533522228463583,293219899624727757114,5687256716513568238674]
  phase_lower := by decide +kernel
  phase_upper := by decide +kernel
  accepted := by decide +kernel

def leaf1051 : Leaf 80 where
  rectangle := ⟨(17/50),(69/200),(25/32),(13/16)⟩
  data := momentData0329
  roots := ![2070620308521360495680,115592930039618748208518,43356241227963830030258,281451353358684103110,5291985984221927861463]
  phase_lower := by decide +kernel
  phase_upper := by decide +kernel
  accepted := by decide +kernel

def leaf1052 : Leaf 80 where
  rectangle := ⟨(69/200),(7/20),(49/64),(25/32)⟩
  data := momentData0330
  roots := ![2079456572385413454245,113638115994931827163183,42114742564895134259707,1930077792905099434534,4646361032088523741702]
  phase_lower := by decide +kernel
  phase_upper := by decide +kernel
  accepted := by decide +kernel

def leaf1053 : Leaf 80 where
  rectangle := ⟨(139/400),(7/20),(3/4),(49/64)⟩
  data := momentData0331
  roots := ![976039062561228901398,100676128370215672388048,34814510686136427134994,6017544619221180232536,2553232352236519131037]
  phase_lower := by decide +kernel
  phase_upper := by decide +kernel
  accepted := by decide +kernel

def leaf1054 : Leaf 80 where
  rectangle := ⟨(69/200),(139/400),(3/4),(49/64)⟩
  data := momentData0331
  roots := ![962733594088362364684,99314489087190673817557,34078811541947138175904,5847061822774851364655,2463096747807275091127]
  phase_lower := by decide +kernel
  phase_upper := by decide +kernel
  accepted := by decide +kernel

def leaf1055 : Leaf 80 where
  rectangle := ⟨(17/50),(69/200),(49/64),(25/32)⟩
  data := momentData0329
  roots := ![2070620308521360495680,115592930039618748208518,43356241227963830030258,281451353358684103110,5291985984221927861463]
  phase_lower := by decide +kernel
  phase_upper := by decide +kernel
  accepted := by decide +kernel

def leaf1056 : Leaf 80 where
  rectangle := ⟨(137/400),(69/200),(3/4),(49/64)⟩
  data := momentData0332
  roots := ![969357589632212858130,102213849434000324031482,35478706482389972604954,4481845979890150285409,2943934914651401853686]
  phase_lower := by decide +kernel
  phase_upper := by decide +kernel
  accepted := by decide +kernel

def leaf1057 : Leaf 80 where
  rectangle := ⟨(17/50),(137/400),(3/4),(49/64)⟩
  data := momentData0332
  roots := ![957255433610421706779,100808251179693156375950,34717969110832077519392,4352937652295938529107,2838605854151474671474]
  phase_lower := by decide +kernel
  phase_upper := by decide +kernel
  accepted := by decide +kernel

def leaf1058 : Leaf 80 where
  rectangle := ⟨(143/400),(9/25),(95/128),(3/4)⟩
  data := momentData0335
  roots := ![878634497686347887563,73265046704441121138437,18330840393203881710126,5185680563724788810012,8202375317644294341993]
  phase_lower := by decide +kernel
  phase_upper := by decide +kernel
  accepted := by decide +kernel

def leaf1059 : Leaf 80 where
  rectangle := ⟨(143/400),(9/25),(47/64),(95/128)⟩
  data := momentData0335
  roots := ![878634497686347887563,73265046704441121138437,18330840393203881710126,5185680563724788810012,8202375317644294341993]
  phase_lower := by decide +kernel
  phase_upper := by decide +kernel
  accepted := by decide +kernel

def leaf1060 : Leaf 80 where
  rectangle := ⟨(71/200),(143/400),(95/128),(3/4)⟩
  data := momentData0335
  roots := ![866657500239513060152,72231435519751087797972,17782919763964884484216,4886557251592517501325,8226196078629067121303]
  phase_lower := by decide +kernel
  phase_upper := by decide +kernel
  accepted := by decide +kernel

def leaf1061 : Leaf 80 where
  rectangle := ⟨(71/200),(143/400),(47/64),(95/128)⟩
  data := momentData0335
  roots := ![866657500239513060152,72231435519751087797972,17782919763964884484216,4886557251592517501325,8226196078629067121303]
  phase_lower := by decide +kernel
  phase_upper := by decide +kernel
  accepted := by decide +kernel

def leaf1062 : Leaf 80 where
  rectangle := ⟨(143/400),(9/25),(93/128),(47/64)⟩
  data := momentData0336
  roots := ![814393468956442366613,62896765174896855035681,22703190666880313352862,10208833502023219625034,4560933313489416566480]
  phase_lower := by decide +kernel
  phase_upper := by decide +kernel
  accepted := by decide +kernel

def leaf1063 : Leaf 80 where
  rectangle := ⟨(143/400),(9/25),(23/32),(93/128)⟩
  data := momentData0336
  roots := ![814393468956442366613,62896765174896855035681,22703190666880313352862,10208833502023219625034,4560933313489416566480]
  phase_lower := by decide +kernel
  phase_upper := by decide +kernel
  accepted := by decide +kernel

def leaf1064 : Leaf 80 where
  rectangle := ⟨(71/200),(143/400),(93/128),(47/64)⟩
  data := momentData0336
  roots := ![804005976911062567197,62043777753825369314670,22143643574211106164327,9800135991488518277624,4560477378311924996172]
  phase_lower := by decide +kernel
  phase_upper := by decide +kernel
  accepted := by decide +kernel

def leaf1065 : Leaf 80 where
  rectangle := ⟨(71/200),(143/400),(23/32),(93/128)⟩
  data := momentData0336
  roots := ![804005976911062567197,62043777753825369314670,22143643574211106164327,9800135991488518277624,4560477378311924996172]
  phase_lower := by decide +kernel
  phase_upper := by decide +kernel
  accepted := by decide +kernel

def leaf1066 : Leaf 80 where
  rectangle := ⟨(141/400),(71/200),(95/128),(3/4)⟩
  data := momentData0337
  roots := ![893680710580650354017,81578867903699655309529,24192170660946741671594,7660658064992422241026,2880337400695346011650]
  phase_lower := by decide +kernel
  phase_upper := by decide +kernel
  accepted := by decide +kernel

def leaf1067 : Leaf 80 where
  rectangle := ⟨(141/400),(71/200),(47/64),(95/128)⟩
  data := momentData0337
  roots := ![893680710580650354017,81578867903699655309529,24192170660946741671594,7660658064992422241026,2880337400695346011650]
  phase_lower := by decide +kernel
  phase_upper := by decide +kernel
  accepted := by decide +kernel

def leaf1068 : Leaf 80 where
  rectangle := ⟨(7/20),(141/400),(95/128),(3/4)⟩
  data := momentData0337
  roots := ![882922953736608684746,80463417494370867383556,23619806155984740087045,7348575969899043175004,2911592731683490794573]
  phase_lower := by decide +kernel
  phase_upper := by decide +kernel
  accepted := by decide +kernel

def leaf1069 : Leaf 80 where
  rectangle := ⟨(7/20),(141/400),(47/64),(95/128)⟩
  data := momentData0337
  roots := ![882922953736608684746,80463417494370867383556,23619806155984740087045,7348575969899043175004,2911592731683490794573]
  phase_lower := by decide +kernel
  phase_upper := by decide +kernel
  accepted := by decide +kernel

def leaf1070 : Leaf 80 where
  rectangle := ⟨(141/400),(71/200),(93/128),(47/64)⟩
  data := momentData0338
  roots := ![811770326385106699461,65253393571233463937990,20186770269547625730687,8403073402000899982996,4808341831557132003450]
  phase_lower := by decide +kernel
  phase_upper := by decide +kernel
  accepted := by decide +kernel

def leaf1071 : Leaf 80 where
  rectangle := ⟨(141/400),(71/200),(23/32),(93/128)⟩
  data := momentData0338
  roots := ![811770326385106699461,65253393571233463937990,20186770269547625730687,8403073402000899982996,4808341831557132003450]
  phase_lower := by decide +kernel
  phase_upper := by decide +kernel
  accepted := by decide +kernel

def leaf1072 : Leaf 80 where
  rectangle := ⟨(7/20),(141/400),(93/128),(47/64)⟩
  data := momentData0338
  roots := ![800592354872879671319,64348046538282953355055,19660655754631663513370,8024134365492018240710,4822762121378962551328]
  phase_lower := by decide +kernel
  phase_upper := by decide +kernel
  accepted := by decide +kernel

def leaf1073 : Leaf 80 where
  rectangle := ⟨(7/20),(141/400),(23/32),(93/128)⟩
  data := momentData0338
  roots := ![800592354872879671319,64348046538282953355055,19660655754631663513370,8024134365492018240710,4822762121378962551328]
  phase_lower := by decide +kernel
  phase_upper := by decide +kernel
  accepted := by decide +kernel

def leaf1074 : Leaf 80 where
  rectangle := ⟨(143/400),(9/25),(91/128),(23/32)⟩
  data := momentData0340
  roots := ![740737840197416898088,47162865668676647283083,23748074306771430999186,9497937187213668710829,7554711735563911189723]
  phase_lower := by decide +kernel
  phase_upper := by decide +kernel
  accepted := by decide +kernel

def leaf1075 : Leaf 80 where
  rectangle := ⟨(143/400),(9/25),(45/64),(91/128)⟩
  data := momentData0340
  roots := ![740737840197416898088,47162865668676647283083,23748074306771430999186,9497937187213668710829,7554711735563911189723]
  phase_lower := by decide +kernel
  phase_upper := by decide +kernel
  accepted := by decide +kernel

def leaf1076 : Leaf 80 where
  rectangle := ⟨(71/200),(143/400),(91/128),(23/32)⟩
  data := momentData0340
  roots := ![729885590948456754033,46509111299815624680705,23131824599150820480293,9061617331507036142787,7513384347157849365898]
  phase_lower := by decide +kernel
  phase_upper := by decide +kernel
  accepted := by decide +kernel

def leaf1077 : Leaf 80 where
  rectangle := ⟨(71/200),(143/400),(45/64),(91/128)⟩
  data := momentData0340
  roots := ![729885590948456754033,46509111299815624680705,23131824599150820480293,9061617331507036142787,7513384347157849365898]
  phase_lower := by decide +kernel
  phase_upper := by decide +kernel
  accepted := by decide +kernel

def leaf1078 : Leaf 80 where
  rectangle := ⟨(143/400),(9/25),(89/128),(45/64)⟩
  data := momentData0341
  roots := ![642737475969849201407,31164278050785156444101,33133809704457162355082,16891211530157513272896,2875107520722420977253]
  phase_lower := by decide +kernel
  phase_upper := by decide +kernel
  accepted := by decide +kernel

def leaf1079 : Leaf 80 where
  rectangle := ⟨(143/400),(9/25),(11/16),(89/128)⟩
  data := momentData0341
  roots := ![642737475969849201407,31164278050785156444101,33133809704457162355082,16891211530157513272896,2875107520722420977253]
  phase_lower := by decide +kernel
  phase_upper := by decide +kernel
  accepted := by decide +kernel

def leaf1080 : Leaf 80 where
  rectangle := ⟨(71/200),(143/400),(89/128),(45/64)⟩
  data := momentData0341
  roots := ![633811359117706016493,30770206093728272856456,32445369080026825871589,16410799223136068616554,2793482550688346057070]
  phase_lower := by decide +kernel
  phase_upper := by decide +kernel
  accepted := by decide +kernel

def leaf1081 : Leaf 80 where
  rectangle := ⟨(71/200),(143/400),(11/16),(89/128)⟩
  data := momentData0341
  roots := ![633811359117706016493,30770206093728272856456,32445369080026825871589,16410799223136068616554,2793482550688346057070]
  phase_lower := by decide +kernel
  phase_upper := by decide +kernel
  accepted := by decide +kernel

def leaf1082 : Leaf 80 where
  rectangle := ⟨(141/400),(71/200),(91/128),(23/32)⟩
  data := momentData0342
  roots := ![743936367564278096821,54596392606101989542233,26254630140703679113284,14932854274264568937691,1786793539860986000522]
  phase_lower := by decide +kernel
  phase_upper := by decide +kernel
  accepted := by decide +kernel

def leaf1083 : Leaf 80 where
  rectangle := ⟨(141/400),(71/200),(45/64),(91/128)⟩
  data := momentData0342
  roots := ![743936367564278096821,54596392606101989542233,26254630140703679113284,14932854274264568937691,1786793539860986000522]
  phase_lower := by decide +kernel
  phase_upper := by decide +kernel
  accepted := by decide +kernel

def leaf1084 : Leaf 80 where
  rectangle := ⟨(7/20),(141/400),(91/128),(23/32)⟩
  data := momentData0343
  roots := ![496205832777134422979,57385652602591871447951,22891621952725028001468,12366841682723461150973,2372264233620851327844]
  phase_lower := by decide +kernel
  phase_upper := by decide +kernel
  accepted := by decide +kernel

def leaf1085 : Leaf 80 where
  rectangle := ⟨(7/20),(141/400),(45/64),(91/128)⟩
  data := momentData0343
  roots := ![496205832777134422979,57385652602591871447951,22891621952725028001468,12366841682723461150973,2372264233620851327844]
  phase_lower := by decide +kernel
  phase_upper := by decide +kernel
  accepted := by decide +kernel

def leaf1086 : Leaf 80 where
  rectangle := ⟨(141/400),(71/200),(89/128),(45/64)⟩
  data := momentData0344
  roots := ![612174168930795112856,29861952703581450008489,32419739771798634245126,16788332908364317205344,2253461958331116363380]
  phase_lower := by decide +kernel
  phase_upper := by decide +kernel
  accepted := by decide +kernel

def leaf1087 : Leaf 80 where
  rectangle := ⟨(141/400),(71/200),(11/16),(89/128)⟩
  data := momentData0344
  roots := ![612174168930795112856,29861952703581450008489,32419739771798634245126,16788332908364317205344,2253461958331116363380]
  phase_lower := by decide +kernel
  phase_upper := by decide +kernel
  accepted := by decide +kernel

end Erdos513.Certificates.ArithmeticA2Data
