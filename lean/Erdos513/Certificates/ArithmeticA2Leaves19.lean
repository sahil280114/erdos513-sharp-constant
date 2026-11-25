import Erdos513.Certificates.ArithmeticA2Moments12
import Erdos513.Certificates.ArithmeticA2Moments13

/- Original A2 integer rows with proposed endpoint enclosures. All proof
fields below are checked in the Lean kernel; no external computation is trusted. -/
set_option maxHeartbeats 0
set_option maxRecDepth 300000
set_option Elab.async false

namespace Erdos513.Certificates.ArithmeticA2Data
open ArithmeticA2Certificate ArithmeticRows EndpointInterval

def leaf1216 : Leaf 80 where
  rectangle := ⟨(17/50),(9/25),(1/4),(3/8)⟩
  data := momentData0396
  roots := ![204477597171732477272469,1025913219469893586706,33851616814447148620587,33617339042053884250783,11598437289099470477347]
  phase_lower := by decide +kernel
  phase_upper := by decide +kernel
  accepted := by decide +kernel

def leaf1217 : Leaf 80 where
  rectangle := ⟨(17/50),(9/25),0,(1/4)⟩
  data := momentData0397
  roots := ![234297999733203376514441,618734918836411178321,21889852623688083350697,25997577896320715833276,12988418183289714393244]
  phase_lower := by decide +kernel
  phase_upper := by decide +kernel
  accepted := by decide +kernel

def leaf1218 : Leaf 80 where
  rectangle := ⟨(19/50),(2/5),(15/16),1⟩
  data := momentData0400
  roots := ![7379567906029824851858,151123198975184009016036,68236567273168540876203,441309968880504802888,11009326317478992088804]
  phase_lower := by decide +kernel
  phase_upper := by decide +kernel
  accepted := by decide +kernel

def leaf1219 : Leaf 80 where
  rectangle := ⟨(39/100),(2/5),(7/8),(15/16)⟩
  data := momentData0400
  roots := ![5569505515016685076982,150322724939790067318093,68117962080143945773748,441309968880504802888,11009311918411893961516]
  phase_lower := by decide +kernel
  phase_upper := by decide +kernel
  accepted := by decide +kernel

def leaf1220 : Leaf 80 where
  rectangle := ⟨(19/50),(39/100),(7/8),(15/16)⟩
  data := momentData0400
  roots := ![5293091029095162807088,143376503906682379158192,63202189786039038822016,369652029464014764844,9697269567066568024472]
  phase_lower := by decide +kernel
  phase_upper := by decide +kernel
  accepted := by decide +kernel

def leaf1221 : Leaf 80 where
  rectangle := ⟨(9/25),(19/50),(15/16),1⟩
  data := momentData0401
  roots := ![6596645734164071661359,137966375590733708508696,58519773652747408461532,331948454355182180631,8482423675769931187315]
  phase_lower := by decide +kernel
  phase_upper := by decide +kernel
  accepted := by decide +kernel

def leaf1222 : Leaf 80 where
  rectangle := ⟨(9/25),(19/50),(7/8),(15/16)⟩
  data := momentData0401
  roots := ![6596645734164071661359,137966375590733708508696,58519773652747408461532,331948454355182180631,8482423675769931187315]
  phase_lower := by decide +kernel
  phase_upper := by decide +kernel
  accepted := by decide +kernel

def leaf1223 : Leaf 80 where
  rectangle := ⟨(39/100),(2/5),(27/32),(7/8)⟩
  data := momentData0402
  roots := ![3559453343800373933503,139982030530760540718015,50909698647236456608971,16833122416794207494621,25590172240242761085833]
  phase_lower := by decide +kernel
  phase_upper := by decide +kernel
  accepted := by decide +kernel

def leaf1224 : Leaf 80 where
  rectangle := ⟨(39/100),(2/5),(13/16),(27/32)⟩
  data := momentData0402
  roots := ![3559453343800373933503,139982030530760540718015,50909698647236456608971,16833122416794207494621,25590172240242761085833]
  phase_lower := by decide +kernel
  phase_upper := by decide +kernel
  accepted := by decide +kernel

def leaf1225 : Leaf 80 where
  rectangle := ⟨(19/50),(39/100),(27/32),(7/8)⟩
  data := momentData0403
  roots := ![3549568348693526096844,143514739789047242335349,63205538654049601513242,670794345176843893310,9648726769086075863329]
  phase_lower := by decide +kernel
  phase_upper := by decide +kernel
  accepted := by decide +kernel

def leaf1226 : Leaf 80 where
  rectangle := ⟨(19/50),(39/100),(13/16),(27/32)⟩
  data := momentData0403
  roots := ![3549568348693526096844,143514739789047242335349,63205538654049601513242,670794345176843893310,9648726769086075863329]
  phase_lower := by decide +kernel
  phase_upper := by decide +kernel
  accepted := by decide +kernel

def leaf1227 : Leaf 80 where
  rectangle := ⟨(79/200),(2/5),(25/32),(13/16)⟩
  data := momentData0405
  roots := ![1394601346431520225939,88039985750276951491547,845303952369348396188,40441151594657890402892,46688380664917022601688]
  phase_lower := by decide +kernel
  phase_upper := by decide +kernel
  accepted := by decide +kernel

def leaf1228 : Leaf 80 where
  rectangle := ⟨(39/100),(79/200),(51/64),(13/16)⟩
  data := momentData0406
  roots := ![1398704484727744618508,91508674491754334414712,4118903635850271207580,38987743559419280811048,44462098554921806883305]
  phase_lower := by decide +kernel
  phase_upper := by decide +kernel
  accepted := by decide +kernel

def leaf1229 : Leaf 80 where
  rectangle := ⟨(39/100),(79/200),(25/32),(51/64)⟩
  data := momentData0406
  roots := ![1398704484727744618508,91508674491754334414712,4118903635850271207580,38987743559419280811048,44462098554921806883305]
  phase_lower := by decide +kernel
  phase_upper := by decide +kernel
  accepted := by decide +kernel

def leaf1230 : Leaf 80 where
  rectangle := ⟨(79/200),(2/5),(49/64),(25/32)⟩
  data := momentData0407
  roots := ![1280145923214360285528,72516435295353393710221,753363571272909875053,26558754546679468226024,40372527040517601278500]
  phase_lower := by decide +kernel
  phase_upper := by decide +kernel
  accepted := by decide +kernel

def leaf1231 : Leaf 80 where
  rectangle := ⟨(79/200),(2/5),(3/4),(49/64)⟩
  data := momentData0407
  roots := ![1280145923214360285528,72516435295353393710221,753363571272909875053,26558754546679468226024,40372527040517601278500]
  phase_lower := by decide +kernel
  phase_upper := by decide +kernel
  accepted := by decide +kernel

def leaf1232 : Leaf 80 where
  rectangle := ⟨(39/100),(79/200),(49/64),(25/32)⟩
  data := momentData0408
  roots := ![1243687042760774591345,71041247229651994697510,735568253434871547287,25618170506848780533405,38854147779014077477745]
  phase_lower := by decide +kernel
  phase_upper := by decide +kernel
  accepted := by decide +kernel

def leaf1233 : Leaf 80 where
  rectangle := ⟨(39/100),(79/200),(3/4),(49/64)⟩
  data := momentData0408
  roots := ![1243687042760774591345,71041247229651994697510,735568253434871547287,25618170506848780533405,38854147779014077477745]
  phase_lower := by decide +kernel
  phase_upper := by decide +kernel
  accepted := by decide +kernel

def leaf1234 : Leaf 80 where
  rectangle := ⟨(77/200),(39/100),(51/64),(13/16)⟩
  data := momentData0410
  roots := ![1597478133400971595107,119325512923061350972131,34331345268048151916843,19610244276903378994298,26617351900238806989924]
  phase_lower := by decide +kernel
  phase_upper := by decide +kernel
  accepted := by decide +kernel

def leaf1235 : Leaf 80 where
  rectangle := ⟨(77/200),(39/100),(25/32),(51/64)⟩
  data := momentData0410
  roots := ![1597478133400971595107,119325512923061350972131,34331345268048151916843,19610244276903378994298,26617351900238806989924]
  phase_lower := by decide +kernel
  phase_upper := by decide +kernel
  accepted := by decide +kernel

def leaf1236 : Leaf 80 where
  rectangle := ⟨(19/50),(77/200),(51/64),(13/16)⟩
  data := momentData0411
  roots := ![1715758657619746169310,136007256710676684659856,56717633395036522903628,642104657607784002049,8995465981095922257780]
  phase_lower := by decide +kernel
  phase_upper := by decide +kernel
  accepted := by decide +kernel

def leaf1237 : Leaf 80 where
  rectangle := ⟨(19/50),(77/200),(25/32),(51/64)⟩
  data := momentData0411
  roots := ![1715758657619746169310,136007256710676684659856,56717633395036522903628,642104657607784002049,8995465981095922257780]
  phase_lower := by decide +kernel
  phase_upper := by decide +kernel
  accepted := by decide +kernel

def leaf1238 : Leaf 80 where
  rectangle := ⟨(77/200),(39/100),(49/64),(25/32)⟩
  data := momentData0412
  roots := ![1214652520662312976968,70793711546433867061944,713911565214043344181,24938372046246114705722,37080812583717762270315]
  phase_lower := by decide +kernel
  phase_upper := by decide +kernel
  accepted := by decide +kernel

def leaf1239 : Leaf 80 where
  rectangle := ⟨(77/200),(39/100),(3/4),(49/64)⟩
  data := momentData0412
  roots := ![1214652520662312976968,70793711546433867061944,713911565214043344181,24938372046246114705722,37080812583717762270315]
  phase_lower := by decide +kernel
  phase_upper := by decide +kernel
  accepted := by decide +kernel

def leaf1240 : Leaf 80 where
  rectangle := ⟨(19/50),(77/200),(49/64),(25/32)⟩
  data := momentData0413
  roots := ![1204430434953544645286,72096346290563565090504,688132593069255186833,25026354134902423098925,34725934056477593167428]
  phase_lower := by decide +kernel
  phase_upper := by decide +kernel
  accepted := by decide +kernel

def leaf1241 : Leaf 80 where
  rectangle := ⟨(19/50),(77/200),(3/4),(49/64)⟩
  data := momentData0413
  roots := ![1204430434953544645286,72096346290563565090504,688132593069255186833,25026354134902423098925,34725934056477593167428]
  phase_lower := by decide +kernel
  phase_upper := by decide +kernel
  accepted := by decide +kernel

def leaf1242 : Leaf 80 where
  rectangle := ⟨(37/100),(19/50),(27/32),(7/8)⟩
  data := momentData0415
  roots := ![3363346728959148736893,137398957451131583514478,58301227181678244436494,497548194780949342466,8502963107739634280658]
  phase_lower := by decide +kernel
  phase_upper := by decide +kernel
  accepted := by decide +kernel

def leaf1243 : Leaf 80 where
  rectangle := ⟨(37/100),(19/50),(13/16),(27/32)⟩
  data := momentData0415
  roots := ![3363346728959148736893,137398957451131583514478,58301227181678244436494,497548194780949342466,8502963107739634280658]
  phase_lower := by decide +kernel
  phase_upper := by decide +kernel
  accepted := by decide +kernel

def leaf1244 : Leaf 80 where
  rectangle := ⟨(9/25),(37/100),(27/32),(7/8)⟩
  data := momentData0416
  roots := ![3183145071400301882757,131337168836310915026319,53648681516496941185335,428948759742816142535,7469583657612188328197]
  phase_lower := by decide +kernel
  phase_upper := by decide +kernel
  accepted := by decide +kernel

def leaf1245 : Leaf 80 where
  rectangle := ⟨(9/25),(37/100),(13/16),(27/32)⟩
  data := momentData0416
  roots := ![3183145071400301882757,131337168836310915026319,53648681516496941185335,428948759742816142535,7469583657612188328197]
  phase_lower := by decide +kernel
  phase_upper := by decide +kernel
  accepted := by decide +kernel

def leaf1246 : Leaf 80 where
  rectangle := ⟨(3/8),(19/50),(51/64),(13/16)⟩
  data := momentData0418
  roots := ![1699503703320595890662,136863523930263071516267,57278276335692258299594,339417292126553521271,8357930789619330926582]
  phase_lower := by decide +kernel
  phase_upper := by decide +kernel
  accepted := by decide +kernel

def leaf1247 : Leaf 80 where
  rectangle := ⟨(3/8),(19/50),(25/32),(51/64)⟩
  data := momentData0418
  roots := ![1699503703320595890662,136863523930263071516267,57278276335692258299594,339417292126553521271,8357930789619330926582]
  phase_lower := by decide +kernel
  phase_upper := by decide +kernel
  accepted := by decide +kernel

def leaf1248 : Leaf 80 where
  rectangle := ⟨(37/100),(3/8),(25/32),(13/16)⟩
  data := momentData0419
  roots := ![1655524715450951137415,134084420790615479074080,55131244019955118476030,507752285536112972363,7907934339351138083969]
  phase_lower := by decide +kernel
  phase_upper := by decide +kernel
  accepted := by decide +kernel

def leaf1249 : Leaf 80 where
  rectangle := ⟨(3/8),(19/50),(49/64),(25/32)⟩
  data := momentData0420
  roots := ![1209395066953254567856,76691535631155339992002,5558276682767210184783,20403899071403562042491,28817111595753157363464]
  phase_lower := by decide +kernel
  phase_upper := by decide +kernel
  accepted := by decide +kernel

def leaf1250 : Leaf 80 where
  rectangle := ⟨(3/8),(19/50),(3/4),(49/64)⟩
  data := momentData0420
  roots := ![1209395066953254567856,76691535631155339992002,5558276682767210184783,20403899071403562042491,28817111595753157363464]
  phase_lower := by decide +kernel
  phase_upper := by decide +kernel
  accepted := by decide +kernel

def leaf1251 : Leaf 80 where
  rectangle := ⟨(37/100),(3/8),(49/64),(25/32)⟩
  data := momentData0421
  roots := ![1203937234045952668885,78580507982188612523342,8249874859299986688915,17921275314545004877136,25603325153153625836373]
  phase_lower := by decide +kernel
  phase_upper := by decide +kernel
  accepted := by decide +kernel

def leaf1252 : Leaf 80 where
  rectangle := ⟨(149/400),(3/8),(3/4),(49/64)⟩
  data := momentData0421
  roots := ![1015917785828371864750,78469373527386411330264,8236940221351617342579,17787042685682771329935,25602454957241443700257]
  phase_lower := by decide +kernel
  phase_upper := by decide +kernel
  accepted := by decide +kernel

def leaf1253 : Leaf 80 where
  rectangle := ⟨(37/100),(149/400),(3/4),(49/64)⟩
  data := momentData0421
  roots := ![1003341782679772728269,77239367916838964710225,7640183530981572184693,17920671686232877358006,25577960877636503158193]
  phase_lower := by decide +kernel
  phase_upper := by decide +kernel
  accepted := by decide +kernel

def leaf1254 : Leaf 80 where
  rectangle := ⟨(73/200),(37/100),(25/32),(13/16)⟩
  data := momentData0423
  roots := ![1611793684358942147389,131497632180627643661902,53423396576350806692160,669982397496047679302,7532252036623093603838]
  phase_lower := by decide +kernel
  phase_upper := by decide +kernel
  accepted := by decide +kernel

def leaf1255 : Leaf 80 where
  rectangle := ⟨(9/25),(73/200),(25/32),(13/16)⟩
  data := momentData0424
  roots := ![1561867585021220081170,127929282910000760677166,51464692591629556510762,292292002485715641304,7018512105141631582404]
  phase_lower := by decide +kernel
  phase_upper := by decide +kernel
  accepted := by decide +kernel

def leaf1256 : Leaf 80 where
  rectangle := ⟨(73/200),(37/100),(49/64),(25/32)⟩
  data := momentData0425
  roots := ![1341288263164038102081,96765856884430301156095,28047914003548491648642,5046683561721099338280,10383483830727028211427]
  phase_lower := by decide +kernel
  phase_upper := by decide +kernel
  accepted := by decide +kernel

def leaf1257 : Leaf 80 where
  rectangle := ⟨(147/400),(37/100),(3/4),(49/64)⟩
  data := momentData0425
  roots := ![1051832890027802042099,96637675738969818487261,28035347347417737098447,4977762030972262150957,10367676301577039800068]
  phase_lower := by decide +kernel
  phase_upper := by decide +kernel
  accepted := by decide +kernel

def leaf1258 : Leaf 80 where
  rectangle := ⟨(73/200),(147/400),(3/4),(49/64)⟩
  data := momentData0425
  roots := ![1036213160884244695012,95311408681150326044954,27315212798292747661496,4935945320698555177350,10334942814810190782385]
  phase_lower := by decide +kernel
  phase_upper := by decide +kernel
  accepted := by decide +kernel

def leaf1259 : Leaf 80 where
  rectangle := ⟨(9/25),(73/200),(49/64),(25/32)⟩
  data := momentData0426
  roots := ![1416844054514055777127,106143086164387142036900,39993379613489561944713,7043230366884645443073,2776227672101290231482]
  phase_lower := by decide +kernel
  phase_upper := by decide +kernel
  accepted := by decide +kernel

def leaf1260 : Leaf 80 where
  rectangle := ⟨(29/80),(73/200),(3/4),(49/64)⟩
  data := momentData0426
  roots := ![1064499062574801130133,106007097432796825269483,39981252326722225505646,7041443062823973639686,2776227672101290231482]
  phase_lower := by decide +kernel
  phase_upper := by decide +kernel
  accepted := by decide +kernel

def leaf1261 : Leaf 80 where
  rectangle := ⟨(9/25),(29/80),(3/4),(49/64)⟩
  data := momentData0426
  roots := ![1049611315877594733039,104641320120646175073466,39172227481753178983233,6850552926261396708753,2682202264933201949159]
  phase_lower := by decide +kernel
  phase_upper := by decide +kernel
  accepted := by decide +kernel

def leaf1262 : Leaf 80 where
  rectangle := ⟨(79/200),(2/5),(47/64),(3/4)⟩
  data := momentData0430
  roots := ![1123730695832277933876,44881988523286670227262,15754255084243919944247,13355045838706446960665,35930865696954874786772]
  phase_lower := by decide +kernel
  phase_upper := by decide +kernel
  accepted := by decide +kernel

def leaf1263 : Leaf 80 where
  rectangle := ⟨(79/200),(2/5),(23/32),(47/64)⟩
  data := momentData0430
  roots := ![1123730695832277933876,44881988523286670227262,15754255084243919944247,13355045838706446960665,35930865696954874786772]
  phase_lower := by decide +kernel
  phase_upper := by decide +kernel
  accepted := by decide +kernel

def leaf1264 : Leaf 80 where
  rectangle := ⟨(39/100),(79/200),(47/64),(3/4)⟩
  data := momentData0431
  roots := ![1092235993696540178120,44406523616047082682236,14471931806826642619331,13938452476027247901444,35316758581603586952960]
  phase_lower := by decide +kernel
  phase_upper := by decide +kernel
  accepted := by decide +kernel

def leaf1265 : Leaf 80 where
  rectangle := ⟨(39/100),(79/200),(23/32),(47/64)⟩
  data := momentData0431
  roots := ![1092235993696540178120,44406523616047082682236,14471931806826642619331,13938452476027247901444,35316758581603586952960]
  phase_lower := by decide +kernel
  phase_upper := by decide +kernel
  accepted := by decide +kernel

def leaf1266 : Leaf 80 where
  rectangle := ⟨(79/200),(2/5),(45/64),(23/32)⟩
  data := momentData0432
  roots := ![843710252081507316156,356311274923884068256,40016733590459674275937,5719379037639087114584,26483514216528955533105]
  phase_lower := by decide +kernel
  phase_upper := by decide +kernel
  accepted := by decide +kernel

def leaf1267 : Leaf 80 where
  rectangle := ⟨(79/200),(2/5),(11/16),(45/64)⟩
  data := momentData0432
  roots := ![843710252081507316156,356311274923884068256,40016733590459674275937,5719379037639087114584,26483514216528955533105]
  phase_lower := by decide +kernel
  phase_upper := by decide +kernel
  accepted := by decide +kernel

def leaf1268 : Leaf 80 where
  rectangle := ⟨(39/100),(79/200),(45/64),(23/32)⟩
  data := momentData0433
  roots := ![829150743205904820768,2580128476868358012044,42125249514153869592154,9149269229333006781645,19075834657323791577358]
  phase_lower := by decide +kernel
  phase_upper := by decide +kernel
  accepted := by decide +kernel

def leaf1269 : Leaf 80 where
  rectangle := ⟨(39/100),(79/200),(11/16),(45/64)⟩
  data := momentData0433
  roots := ![829150743205904820768,2580128476868358012044,42125249514153869592154,9149269229333006781645,19075834657323791577358]
  phase_lower := by decide +kernel
  phase_upper := by decide +kernel
  accepted := by decide +kernel

def leaf1270 : Leaf 80 where
  rectangle := ⟨(77/200),(39/100),(47/64),(3/4)⟩
  data := momentData0435
  roots := ![1123514624409101573661,52726841718931806534705,16047836693731760514184,7593776001666382613850,26793323426017217102638]
  phase_lower := by decide +kernel
  phase_upper := by decide +kernel
  accepted := by decide +kernel

def leaf1271 : Leaf 80 where
  rectangle := ⟨(77/200),(39/100),(23/32),(47/64)⟩
  data := momentData0435
  roots := ![1123514624409101573661,52726841718931806534705,16047836693731760514184,7593776001666382613850,26793323426017217102638]
  phase_lower := by decide +kernel
  phase_upper := by decide +kernel
  accepted := by decide +kernel

def leaf1272 : Leaf 80 where
  rectangle := ⟨(19/50),(77/200),(47/64),(3/4)⟩
  data := momentData0436
  roots := ![1095279064202700197030,51429289620975731037544,15107538280939140404741,7911453586177946540984,26254368319152610996658]
  phase_lower := by decide +kernel
  phase_upper := by decide +kernel
  accepted := by decide +kernel

def leaf1273 : Leaf 80 where
  rectangle := ⟨(19/50),(77/200),(23/32),(47/64)⟩
  data := momentData0436
  roots := ![1095279064202700197030,51429289620975731037544,15107538280939140404741,7911453586177946540984,26254368319152610996658]
  phase_lower := by decide +kernel
  phase_upper := by decide +kernel
  accepted := by decide +kernel

def leaf1274 : Leaf 80 where
  rectangle := ⟨(77/200),(39/100),(45/64),(23/32)⟩
  data := momentData0437
  roots := ![860207160002121336714,11206896153428397522674,37985185561035637763842,7874401539032885610620,18154839634887609096613]
  phase_lower := by decide +kernel
  phase_upper := by decide +kernel
  accepted := by decide +kernel

def leaf1275 : Leaf 80 where
  rectangle := ⟨(77/200),(39/100),(11/16),(45/64)⟩
  data := momentData0437
  roots := ![860207160002121336714,11206896153428397522674,37985185561035637763842,7874401539032885610620,18154839634887609096613]
  phase_lower := by decide +kernel
  phase_upper := by decide +kernel
  accepted := by decide +kernel

def leaf1276 : Leaf 80 where
  rectangle := ⟨(19/50),(77/200),(45/64),(23/32)⟩
  data := momentData0438
  roots := ![837874887484045683725,12226652185982130449819,36434042736841938622572,7446766286021257788435,17323232485958770312133]
  phase_lower := by decide +kernel
  phase_upper := by decide +kernel
  accepted := by decide +kernel

def leaf1277 : Leaf 80 where
  rectangle := ⟨(19/50),(77/200),(11/16),(45/64)⟩
  data := momentData0438
  roots := ![837874887484045683725,12226652185982130449819,36434042736841938622572,7446766286021257788435,17323232485958770312133]
  phase_lower := by decide +kernel
  phase_upper := by decide +kernel
  accepted := by decide +kernel

def leaf1278 : Leaf 80 where
  rectangle := ⟨(39/100),(2/5),(21/32),(11/16)⟩
  data := momentData0439
  roots := ![1678990618797433699297,529153689844516695708,47861980015548987655542,23918485247524645265918,16684664067651249723653]
  phase_lower := by decide +kernel
  phase_upper := by decide +kernel
  accepted := by decide +kernel

def leaf1279 : Leaf 80 where
  rectangle := ⟨(39/100),(2/5),(5/8),(21/32)⟩
  data := momentData0439
  roots := ![1678990618797433699297,529153689844516695708,47861980015548987655542,23918485247524645265918,16684664067651249723653]
  phase_lower := by decide +kernel
  phase_upper := by decide +kernel
  accepted := by decide +kernel

end Erdos513.Certificates.ArithmeticA2Data
