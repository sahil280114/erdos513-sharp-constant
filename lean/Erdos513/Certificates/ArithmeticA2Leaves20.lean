import Erdos513.Certificates.ArithmeticA2Moments13
import Erdos513.Certificates.ArithmeticA2Moments14
import Erdos513.Certificates.ArithmeticA2Moments15

/- Original A2 integer rows with proposed endpoint enclosures. All proof
fields below are checked in the Lean kernel; no external computation is trusted. -/
set_option maxHeartbeats 0
set_option maxRecDepth 300000
set_option Elab.async false

namespace Erdos513.Certificates.ArithmeticA2Data
open ArithmeticA2Certificate ArithmeticRows EndpointInterval

def leaf1280 : Leaf 80 where
  rectangle := ⟨(77/200),(39/100),(21/32),(11/16)⟩
  data := momentData0441
  roots := ![797711823114666859456,264300768094527107698,41866140386442853319832,16732442877235151632340,17475813842185666195960]
  phase_lower := by decide +kernel
  phase_upper := by decide +kernel
  accepted := by decide +kernel

def leaf1281 : Leaf 80 where
  rectangle := ⟨(19/50),(77/200),(43/64),(11/16)⟩
  data := momentData0442
  roots := ![767174317943506316161,208152450346026562103,44973640879687256798903,17561383676790020995645,10912076929577486872596]
  phase_lower := by decide +kernel
  phase_upper := by decide +kernel
  accepted := by decide +kernel

def leaf1282 : Leaf 80 where
  rectangle := ⟨(19/50),(77/200),(21/32),(43/64)⟩
  data := momentData0442
  roots := ![767174317943506316161,208152450346026562103,44973640879687256798903,17561383676790020995645,10912076929577486872596]
  phase_lower := by decide +kernel
  phase_upper := by decide +kernel
  accepted := by decide +kernel

def leaf1283 : Leaf 80 where
  rectangle := ⟨(19/50),(39/100),(5/8),(21/32)⟩
  data := momentData0440
  roots := ![1579564550119168860598,504531735254810220038,44259181719954726274382,21555400520976954795819,15672511792172554676311]
  phase_lower := by decide +kernel
  phase_upper := by decide +kernel
  accepted := by decide +kernel

def leaf1284 : Leaf 80 where
  rectangle := ⟨(151/400),(19/50),(47/64),(3/4)⟩
  data := momentData0445
  roots := ![914307238842135838897,56270863271275607737686,11863687390739804761356,8029432639384544901941,25335983124353393984591]
  phase_lower := by decide +kernel
  phase_upper := by decide +kernel
  accepted := by decide +kernel

def leaf1285 : Leaf 80 where
  rectangle := ⟨(3/8),(151/400),(47/64),(3/4)⟩
  data := momentData0445
  roots := ![903888861985331096508,55407036056081254983249,11190680634442466901721,8424954435055766580672,25273484554785830395926]
  phase_lower := by decide +kernel
  phase_upper := by decide +kernel
  accepted := by decide +kernel

def leaf1286 : Leaf 80 where
  rectangle := ⟨(151/400),(19/50),(23/32),(47/64)⟩
  data := momentData0445
  roots := ![914307238842135838897,56270863271275607737686,11863687390739804761356,8029432639384544901941,25335983124353393984591]
  phase_lower := by decide +kernel
  phase_upper := by decide +kernel
  accepted := by decide +kernel

def leaf1287 : Leaf 80 where
  rectangle := ⟨(3/8),(151/400),(23/32),(47/64)⟩
  data := momentData0445
  roots := ![903888861985331096508,55407036056081254983249,11190680634442466901721,8424954435055766580672,25273484554785830395926]
  phase_lower := by decide +kernel
  phase_upper := by decide +kernel
  accepted := by decide +kernel

def leaf1288 : Leaf 80 where
  rectangle := ⟨(149/400),(3/8),(47/64),(3/4)⟩
  data := momentData0447
  roots := ![580239721395841939833,69489313918938586183923,12048001356063299716200,8359785922110216938065,21316280427576491758496]
  phase_lower := by decide +kernel
  phase_upper := by decide +kernel
  accepted := by decide +kernel

def leaf1289 : Leaf 80 where
  rectangle := ⟨(37/100),(149/400),(47/64),(3/4)⟩
  data := momentData0448
  roots := ![572465089514827643498,69283667264155949395104,11643766350775860234224,8200194265763657293401,20528959035852320123798]
  phase_lower := by decide +kernel
  phase_upper := by decide +kernel
  accepted := by decide +kernel

def leaf1290 : Leaf 80 where
  rectangle := ⟨(149/400),(3/8),(23/32),(47/64)⟩
  data := momentData0449
  roots := ![511735365364286996412,47336592034849826085418,17168072919409804247139,2368400343797175280365,20400153711050685114714]
  phase_lower := by decide +kernel
  phase_upper := by decide +kernel
  accepted := by decide +kernel

def leaf1291 : Leaf 80 where
  rectangle := ⟨(37/100),(149/400),(93/128),(47/64)⟩
  data := momentData0450
  roots := ![544519467759122558963,58095182605653163992821,18546130069328747564090,1933988366202210902790,15197543503783919189125]
  phase_lower := by decide +kernel
  phase_upper := by decide +kernel
  accepted := by decide +kernel

def leaf1292 : Leaf 80 where
  rectangle := ⟨(37/100),(149/400),(23/32),(93/128)⟩
  data := momentData0450
  roots := ![544519467759122558963,58095182605653163992821,18546130069328747564090,1933988366202210902790,15197543503783919189125]
  phase_lower := by decide +kernel
  phase_upper := by decide +kernel
  accepted := by decide +kernel

def leaf1293 : Leaf 80 where
  rectangle := ⟨(3/8),(19/50),(45/64),(23/32)⟩
  data := momentData0451
  roots := ![891120200435340859933,23856790847216313767222,35498103962676804615572,13005897749498670394857,10854011326257915728100]
  phase_lower := by decide +kernel
  phase_upper := by decide +kernel
  accepted := by decide +kernel

def leaf1294 : Leaf 80 where
  rectangle := ⟨(3/8),(19/50),(11/16),(45/64)⟩
  data := momentData0451
  roots := ![891120200435340859933,23856790847216313767222,35498103962676804615572,13005897749498670394857,10854011326257915728100]
  phase_lower := by decide +kernel
  phase_upper := by decide +kernel
  accepted := by decide +kernel

def leaf1295 : Leaf 80 where
  rectangle := ⟨(149/400),(3/8),(45/64),(23/32)⟩
  data := momentData0449
  roots := ![511735365364286996412,47336592034849826085418,17168072919409804247139,2368400343797175280365,20400153711050685114714]
  phase_lower := by decide +kernel
  phase_upper := by decide +kernel
  accepted := by decide +kernel

def leaf1296 : Leaf 80 where
  rectangle := ⟨(37/100),(149/400),(45/64),(23/32)⟩
  data := momentData0453
  roots := ![481112822480516207584,39680551934038445898439,23912221054684790697625,5448034220338320953382,14769015695718691403735]
  phase_lower := by decide +kernel
  phase_upper := by decide +kernel
  accepted := by decide +kernel

def leaf1297 : Leaf 80 where
  rectangle := ⟨(37/100),(3/8),(11/16),(45/64)⟩
  data := momentData0452
  roots := ![866416027355377011295,23767646003121788890613,34126382117056284677865,12215145984860759548000,10391169812906059724496]
  phase_lower := by decide +kernel
  phase_upper := by decide +kernel
  accepted := by decide +kernel

def leaf1298 : Leaf 80 where
  rectangle := ⟨(147/400),(37/100),(95/128),(3/4)⟩
  data := momentData0456
  roots := ![564239397493622519259,68057852258722255583155,11217398202900830636521,8151803034858161713865,20341623424035276197887]
  phase_lower := by decide +kernel
  phase_upper := by decide +kernel
  accepted := by decide +kernel

def leaf1299 : Leaf 80 where
  rectangle := ⟨(147/400),(37/100),(47/64),(95/128)⟩
  data := momentData0456
  roots := ![564239397493622519259,68057852258722255583155,11217398202900830636521,8151803034858161713865,20341623424035276197887]
  phase_lower := by decide +kernel
  phase_upper := by decide +kernel
  accepted := by decide +kernel

def leaf1300 : Leaf 80 where
  rectangle := ⟨(73/200),(147/400),(95/128),(3/4)⟩
  data := momentData0457
  roots := ![557355339695370684193,67349992550459715234347,11031820352384614974152,7979211475246135172799,19891988907814821565763]
  phase_lower := by decide +kernel
  phase_upper := by decide +kernel
  accepted := by decide +kernel

def leaf1301 : Leaf 80 where
  rectangle := ⟨(73/200),(147/400),(47/64),(95/128)⟩
  data := momentData0457
  roots := ![557355339695370684193,67349992550459715234347,11031820352384614974152,7979211475246135172799,19891988907814821565763]
  phase_lower := by decide +kernel
  phase_upper := by decide +kernel
  accepted := by decide +kernel

def leaf1302 : Leaf 80 where
  rectangle := ⟨(147/400),(37/100),(93/128),(47/64)⟩
  data := momentData0458
  roots := ![536037969267302416701,57574412993710147119718,18096978648875126076498,1701351082003059149514,14974310297597253335982]
  phase_lower := by decide +kernel
  phase_upper := by decide +kernel
  accepted := by decide +kernel

def leaf1303 : Leaf 80 where
  rectangle := ⟨(147/400),(37/100),(23/32),(93/128)⟩
  data := momentData0458
  roots := ![536037969267302416701,57574412993710147119718,18096978648875126076498,1701351082003059149514,14974310297597253335982]
  phase_lower := by decide +kernel
  phase_upper := by decide +kernel
  accepted := by decide +kernel

def leaf1304 : Leaf 80 where
  rectangle := ⟨(73/200),(147/400),(93/128),(47/64)⟩
  data := momentData0459
  roots := ![528082315202476529905,57077882403373616888907,17716919707605404721291,1556003818797877113421,14676852596615187889434]
  phase_lower := by decide +kernel
  phase_upper := by decide +kernel
  accepted := by decide +kernel

def leaf1305 : Leaf 80 where
  rectangle := ⟨(73/200),(147/400),(23/32),(93/128)⟩
  data := momentData0459
  roots := ![528082315202476529905,57077882403373616888907,17716919707605404721291,1556003818797877113421,14676852596615187889434]
  phase_lower := by decide +kernel
  phase_upper := by decide +kernel
  accepted := by decide +kernel

def leaf1306 : Leaf 80 where
  rectangle := ⟨(29/80),(73/200),(95/128),(3/4)⟩
  data := momentData0461
  roots := ![571296332140599468656,73220512187861031433382,18564117568079997421529,5230116834791835577050,9179391378845462784320]
  phase_lower := by decide +kernel
  phase_upper := by decide +kernel
  accepted := by decide +kernel

def leaf1307 : Leaf 80 where
  rectangle := ⟨(29/80),(73/200),(47/64),(95/128)⟩
  data := momentData0461
  roots := ![571296332140599468656,73220512187861031433382,18564117568079997421529,5230116834791835577050,9179391378845462784320]
  phase_lower := by decide +kernel
  phase_upper := by decide +kernel
  accepted := by decide +kernel

def leaf1308 : Leaf 80 where
  rectangle := ⟨(9/25),(29/80),(95/128),(3/4)⟩
  data := momentData0462
  roots := ![569260383336762822330,73910780106573757225023,18778848357476577140135,5532908295524708882661,8207698602195768335401]
  phase_lower := by decide +kernel
  phase_upper := by decide +kernel
  accepted := by decide +kernel

def leaf1309 : Leaf 80 where
  rectangle := ⟨(9/25),(29/80),(47/64),(95/128)⟩
  data := momentData0462
  roots := ![569260383336762822330,73910780106573757225023,18778848357476577140135,5532908295524708882661,8207698602195768335401]
  phase_lower := by decide +kernel
  phase_upper := by decide +kernel
  accepted := by decide +kernel

def leaf1310 : Leaf 80 where
  rectangle := ⟨(29/80),(73/200),(93/128),(47/64)⟩
  data := momentData0463
  roots := ![527047980353006994068,59434226986674820566284,16684444172319793172409,3037852530474056171947,12698702501668775179675]
  phase_lower := by decide +kernel
  phase_upper := by decide +kernel
  accepted := by decide +kernel

def leaf1311 : Leaf 80 where
  rectangle := ⟨(29/80),(73/200),(23/32),(93/128)⟩
  data := momentData0463
  roots := ![527047980353006994068,59434226986674820566284,16684444172319793172409,3037852530474056171947,12698702501668775179675]
  phase_lower := by decide +kernel
  phase_upper := by decide +kernel
  accepted := by decide +kernel

def leaf1312 : Leaf 80 where
  rectangle := ⟨(9/25),(29/80),(93/128),(47/64)⟩
  data := momentData0464
  roots := ![518582797492002998506,58702568216877095121955,15998120790466997830345,2546051786282661597929,12856335486398893682264]
  phase_lower := by decide +kernel
  phase_upper := by decide +kernel
  accepted := by decide +kernel

def leaf1313 : Leaf 80 where
  rectangle := ⟨(9/25),(29/80),(23/32),(93/128)⟩
  data := momentData0464
  roots := ![518582797492002998506,58702568216877095121955,15998120790466997830345,2546051786282661597929,12856335486398893682264]
  phase_lower := by decide +kernel
  phase_upper := by decide +kernel
  accepted := by decide +kernel

def leaf1314 : Leaf 80 where
  rectangle := ⟨(147/400),(37/100),(91/128),(23/32)⟩
  data := momentData0466
  roots := ![477760244466638836098,40319643775073181951252,25109962693796790747667,7083975910507930365157,12059604609328619839474]
  phase_lower := by decide +kernel
  phase_upper := by decide +kernel
  accepted := by decide +kernel

def leaf1315 : Leaf 80 where
  rectangle := ⟨(147/400),(37/100),(45/64),(91/128)⟩
  data := momentData0466
  roots := ![477760244466638836098,40319643775073181951252,25109962693796790747667,7083975910507930365157,12059604609328619839474]
  phase_lower := by decide +kernel
  phase_upper := by decide +kernel
  accepted := by decide +kernel

def leaf1316 : Leaf 80 where
  rectangle := ⟨(73/200),(147/400),(91/128),(23/32)⟩
  data := momentData0467
  roots := ![482289873282003259462,42603893605703067277182,27564410659468190229760,11144045202133423866504,7775344369351961833299]
  phase_lower := by decide +kernel
  phase_upper := by decide +kernel
  accepted := by decide +kernel

def leaf1317 : Leaf 80 where
  rectangle := ⟨(73/200),(147/400),(45/64),(91/128)⟩
  data := momentData0467
  roots := ![482289873282003259462,42603893605703067277182,27564410659468190229760,11144045202133423866504,7775344369351961833299]
  phase_lower := by decide +kernel
  phase_upper := by decide +kernel
  accepted := by decide +kernel

def leaf1318 : Leaf 80 where
  rectangle := ⟨(147/400),(37/100),(11/16),(45/64)⟩
  data := momentData0465
  roots := ![693735978352042705896,32898916940028839499851,33870812052813995150481,16357667883769943969032,4921621153818592298773]
  phase_lower := by decide +kernel
  phase_upper := by decide +kernel
  accepted := by decide +kernel

def leaf1319 : Leaf 80 where
  rectangle := ⟨(73/200),(147/400),(89/128),(45/64)⟩
  data := momentData0468
  roots := ![417763999555720828768,22856555559994654514407,31975841912385498440441,10852453235399847737622,10018749513788356667558]
  phase_lower := by decide +kernel
  phase_upper := by decide +kernel
  accepted := by decide +kernel

def leaf1320 : Leaf 80 where
  rectangle := ⟨(73/200),(147/400),(11/16),(89/128)⟩
  data := momentData0468
  roots := ![417763999555720828768,22856555559994654514407,31975841912385498440441,10852453235399847737622,10018749513788356667558]
  phase_lower := by decide +kernel
  phase_upper := by decide +kernel
  accepted := by decide +kernel

def leaf1321 : Leaf 80 where
  rectangle := ⟨(29/80),(73/200),(91/128),(23/32)⟩
  data := momentData0470
  roots := ![474483851791476414438,42325524136400712423250,26938917950467711222935,10695598560501614944742,7694259731998013950778]
  phase_lower := by decide +kernel
  phase_upper := by decide +kernel
  accepted := by decide +kernel

def leaf1322 : Leaf 80 where
  rectangle := ⟨(29/80),(73/200),(45/64),(91/128)⟩
  data := momentData0470
  roots := ![474483851791476414438,42325524136400712423250,26938917950467711222935,10695598560501614944742,7694259731998013950778]
  phase_lower := by decide +kernel
  phase_upper := by decide +kernel
  accepted := by decide +kernel

def leaf1323 : Leaf 80 where
  rectangle := ⟨(9/25),(29/80),(91/128),(23/32)⟩
  data := momentData0471
  roots := ![486194480263517880546,47339506882665779317999,24390571634101042831987,10039223619073046962425,7525128749802289176908]
  phase_lower := by decide +kernel
  phase_upper := by decide +kernel
  accepted := by decide +kernel

def leaf1324 : Leaf 80 where
  rectangle := ⟨(9/25),(29/80),(45/64),(91/128)⟩
  data := momentData0471
  roots := ![486194480263517880546,47339506882665779317999,24390571634101042831987,10039223619073046962425,7525128749802289176908]
  phase_lower := by decide +kernel
  phase_upper := by decide +kernel
  accepted := by decide +kernel

def leaf1325 : Leaf 80 where
  rectangle := ⟨(29/80),(73/200),(89/128),(45/64)⟩
  data := momentData0472
  roots := ![424638496607598311486,25994787516402819024600,35267813964584494116253,16384084217785171107853,4280346898487167089955]
  phase_lower := by decide +kernel
  phase_upper := by decide +kernel
  accepted := by decide +kernel

def leaf1326 : Leaf 80 where
  rectangle := ⟨(29/80),(73/200),(11/16),(89/128)⟩
  data := momentData0472
  roots := ![424638496607598311486,25994787516402819024600,35267813964584494116253,16384084217785171107853,4280346898487167089955]
  phase_lower := by decide +kernel
  phase_upper := by decide +kernel
  accepted := by decide +kernel

def leaf1327 : Leaf 80 where
  rectangle := ⟨(9/25),(29/80),(89/128),(45/64)⟩
  data := momentData0473
  roots := ![418183524134863492107,25910111015708587773325,34577266827240475732655,15938918290614517366453,4143257658171780183918]
  phase_lower := by decide +kernel
  phase_upper := by decide +kernel
  accepted := by decide +kernel

def leaf1328 : Leaf 80 where
  rectangle := ⟨(9/25),(29/80),(11/16),(89/128)⟩
  data := momentData0473
  roots := ![418183524134863492107,25910111015708587773325,34577266827240475732655,15938918290614517366453,4143257658171780183918]
  phase_lower := by decide +kernel
  phase_upper := by decide +kernel
  accepted := by decide +kernel

def leaf1329 : Leaf 80 where
  rectangle := ⟨(3/8),(19/50),(43/64),(11/16)⟩
  data := momentData0475
  roots := ![743938852291570829792,230509380506556211471,46711679732323579522567,19549404638171752300121,6008324497796827449513]
  phase_lower := by decide +kernel
  phase_upper := by decide +kernel
  accepted := by decide +kernel

def leaf1330 : Leaf 80 where
  rectangle := ⟨(3/8),(19/50),(21/32),(43/64)⟩
  data := momentData0475
  roots := ![743938852291570829792,230509380506556211471,46711679732323579522567,19549404638171752300121,6008324497796827449513]
  phase_lower := by decide +kernel
  phase_upper := by decide +kernel
  accepted := by decide +kernel

def leaf1331 : Leaf 80 where
  rectangle := ⟨(37/100),(3/8),(43/64),(11/16)⟩
  data := momentData0476
  roots := ![718611096606434183008,217675724417643476730,44894894162085189060329,18332877281335230898090,5892452369219575439714]
  phase_lower := by decide +kernel
  phase_upper := by decide +kernel
  accepted := by decide +kernel

def leaf1332 : Leaf 80 where
  rectangle := ⟨(37/100),(3/8),(21/32),(43/64)⟩
  data := momentData0476
  roots := ![718611096606434183008,217675724417643476730,44894894162085189060329,18332877281335230898090,5892452369219575439714]
  phase_lower := by decide +kernel
  phase_upper := by decide +kernel
  accepted := by decide +kernel

def leaf1333 : Leaf 80 where
  rectangle := ⟨(3/8),(19/50),(5/8),(21/32)⟩
  data := momentData0474
  roots := ![1125700454759543057513,358280486173346724540,47385632185340494067278,20904593824066785930641,5553612094187917712668]
  phase_lower := by decide +kernel
  phase_upper := by decide +kernel
  accepted := by decide +kernel

def leaf1334 : Leaf 80 where
  rectangle := ⟨(37/100),(3/8),(41/64),(21/32)⟩
  data := momentData0476
  roots := ![718611096606434183008,217675724417643476730,44894894162085189060329,18332877281335230898090,5892452369219575439714]
  phase_lower := by decide +kernel
  phase_upper := by decide +kernel
  accepted := by decide +kernel

def leaf1335 : Leaf 80 where
  rectangle := ⟨(37/100),(3/8),(5/8),(41/64)⟩
  data := momentData0476
  roots := ![718611096606434183008,217675724417643476730,44894894162085189060329,18332877281335230898090,5892452369219575439714]
  phase_lower := by decide +kernel
  phase_upper := by decide +kernel
  accepted := by decide +kernel

def leaf1336 : Leaf 80 where
  rectangle := ⟨(73/200),(37/100),(43/64),(11/16)⟩
  data := momentData0478
  roots := ![675760727145318313641,232729143050190623334,45384833651452009876976,19757241534670307115955,2889372105482418897617]
  phase_lower := by decide +kernel
  phase_upper := by decide +kernel
  accepted := by decide +kernel

def leaf1337 : Leaf 80 where
  rectangle := ⟨(73/200),(37/100),(21/32),(43/64)⟩
  data := momentData0478
  roots := ![675760727145318313641,232729143050190623334,45384833651452009876976,19757241534670307115955,2889372105482418897617]
  phase_lower := by decide +kernel
  phase_upper := by decide +kernel
  accepted := by decide +kernel

def leaf1338 : Leaf 80 where
  rectangle := ⟨(29/80),(73/200),(43/64),(11/16)⟩
  data := momentData0479
  roots := ![488209199665843688795,159351698182745843841,43701189420310170757304,18690875148792559821368,2676777701853937358905]
  phase_lower := by decide +kernel
  phase_upper := by decide +kernel
  accepted := by decide +kernel

def leaf1339 : Leaf 80 where
  rectangle := ⟨(9/25),(29/80),(43/64),(11/16)⟩
  data := momentData0479
  roots := ![481393840658986826781,155048098848722769139,42823100442411931327088,18186793502645876758093,2586679348472792061441]
  phase_lower := by decide +kernel
  phase_upper := by decide +kernel
  accepted := by decide +kernel

def leaf1340 : Leaf 80 where
  rectangle := ⟨(9/25),(73/200),(21/32),(43/64)⟩
  data := momentData0479
  roots := ![649806675280859410429,222009062494112428110,43728124082552869288232,18695884968286200987923,2677458479184302020573]
  phase_lower := by decide +kernel
  phase_upper := by decide +kernel
  accepted := by decide +kernel

def leaf1341 : Leaf 80 where
  rectangle := ⟨(73/200),(37/100),(41/64),(21/32)⟩
  data := momentData0480
  roots := ![702399579815730033784,198511485106889735605,44301043677433667264907,20103127023917799090752,4602162436250300056314]
  phase_lower := by decide +kernel
  phase_upper := by decide +kernel
  accepted := by decide +kernel

def leaf1342 : Leaf 80 where
  rectangle := ⟨(73/200),(37/100),(5/8),(41/64)⟩
  data := momentData0480
  roots := ![702399579815730033784,198511485106889735605,44301043677433667264907,20103127023917799090752,4602162436250300056314]
  phase_lower := by decide +kernel
  phase_upper := by decide +kernel
  accepted := by decide +kernel

def leaf1343 : Leaf 80 where
  rectangle := ⟨(9/25),(73/200),(41/64),(21/32)⟩
  data := momentData0479
  roots := ![649806675280859410429,222009062494112428110,43728124082552869288232,18695884968286200987923,2677458479184302020573]
  phase_lower := by decide +kernel
  phase_upper := by decide +kernel
  accepted := by decide +kernel

end Erdos513.Certificates.ArithmeticA2Data
