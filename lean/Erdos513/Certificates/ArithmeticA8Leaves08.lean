import Erdos513.Certificates.ArithmeticA8Moments00

/- Original A8 rows, Howe--Huffman--Kohlmeyer--Kruer, Hexagon 2611.00583v1.
AI-assisted certificate generation. Every proof field is kernel checked;
the external arithmetic only proposes witnesses. -/
set_option maxHeartbeats 0
set_option maxRecDepth 300000
set_option Elab.async false

namespace Erdos513.Certificates.ArithmeticA8Data
open ArithmeticA6Certificate ArithmeticRows EndpointInterval
open ArithmeticGroupedMoments

def leaf0512 : Leaf 80 where
  rectangle := ⟨(1541/6400),(6177/25600),(577/800),(289/400)⟩
  data := momentData0002
  roots := ![253137842928740454728,74282583629586819923,296869259406814777,693743464879179808922,48374789529064340932]
  phase_lower := by decide +kernel
  phase_upper := by decide +kernel
  accepted := by decide +kernel

def leaf0513 : Leaf 80 where
  rectangle := ⟨(1541/6400),(6177/25600),(18/25),(577/800)⟩
  data := momentData0002
  roots := ![317528230171567394583,74280590482320104804,296866170115169766,693743464879179808922,48374789529064340932]
  phase_lower := by decide +kernel
  phase_upper := by decide +kernel
  accepted := by decide +kernel

def leaf0514 : Leaf 80 where
  rectangle := ⟨(191/800),(1541/6400),(29/40),(73/100)⟩
  data := momentData0002
  roots := ![588376145254359677305,85767854760921026412,349437800133721793,693743612557648243877,48374789625179584736]
  phase_lower := by decide +kernel
  phase_upper := by decide +kernel
  accepted := by decide +kernel

def leaf0515 : Leaf 80 where
  rectangle := ⟨(3069/12800),(1541/6400),(289/400),(29/40)⟩
  data := momentData0002
  roots := ![331406516343567038783,79755741242173960624,321505685375563959,693743511322588356956,48374789559727781281]
  phase_lower := by decide +kernel
  phase_upper := by decide +kernel
  accepted := by decide +kernel

def leaf0516 : Leaf 80 where
  rectangle := ⟨(6151/25600),(1541/6400),(577/800),(289/400)⟩
  data := momentData0002
  roots := ![221271338945367047436,76773802302008834456,307660628196798615,693743460057729986232,48374789526477990642]
  phase_lower := by decide +kernel
  phase_upper := by decide +kernel
  accepted := by decide +kernel

def leaf0517 : Leaf 80 where
  rectangle := ⟨(6151/25600),(1541/6400),(18/25),(577/800)⟩
  data := momentData0002
  roots := ![285399378896101305144,76771823760486918175,307657705283242888,693743460057729986232,48374789526477990642]
  phase_lower := by decide +kernel
  phase_upper := by decide +kernel
  accepted := by decide +kernel

def leaf0518 : Leaf 80 where
  rectangle := ⟨(3069/12800),(6151/25600),(577/800),(289/400)⟩
  data := momentData0002
  roots := ![189471810319929122239,79254517880461087543,318392494755446392,693743455275886082804,48374789523918030662]
  phase_lower := by decide +kernel
  phase_upper := by decide +kernel
  accepted := by decide +kernel

def leaf0519 : Leaf 80 where
  rectangle := ⟨(3069/12800),(6151/25600),(18/25),(577/800)⟩
  data := momentData0002
  roots := ![253338056088491890605,79252553964767249988,318389749343910811,693743455275886082804,48374789523918030662]
  phase_lower := by decide +kernel
  phase_upper := by decide +kernel
  accepted := by decide +kernel

def leaf0520 : Leaf 80 where
  rectangle := ⟨(191/800),(3069/12800),(289/400),(29/40)⟩
  data := momentData0002
  roots := ![268292117685485259890,84702631345124423901,342936128590052479,693743500936079393799,48374789553936495349]
  phase_lower := by decide +kernel
  phase_upper := by decide +kernel
  accepted := by decide +kernel

def leaf0521 : Leaf 80 where
  rectangle := ⟨(245/1024),(3069/12800),(577/800),(289/400)⟩
  data := momentData0002
  roots := ![157739257052426679139,81724751902048208871,329064139967506903,693743450533403513373,48374789521384236073]
  phase_lower := by decide +kernel
  phase_upper := by decide +kernel
  accepted := by decide +kernel

def leaf0522 : Leaf 80 where
  rectangle := ⟨(245/1024),(3069/12800),(18/25),(577/800)⟩
  data := momentData0002
  roots := ![221344261748739150967,81722802625902624496,329061581781682874,693743450533403513373,48374789521384236073]
  phase_lower := by decide +kernel
  phase_upper := by decide +kernel
  accepted := by decide +kernel

def leaf0523 : Leaf 80 where
  rectangle := ⟨(191/800),(245/1024),(577/800),(289/400)⟩
  data := momentData0002
  roots := ![126073679142859718136,84184525988620962814,339674981573313031,693743445830038705993,48374789518876419445]
  phase_lower := by decide +kernel
  phase_upper := by decide +kernel
  accepted := by decide +kernel

def leaf0524 : Leaf 80 where
  rectangle := ⟨(191/800),(245/1024),(18/25),(577/800)⟩
  data := momentData0002
  roots := ![189417995876843086229,84182591360183867969,339672619130370517,693743445830038705993,48374789518876419445]
  phase_lower := by decide +kernel
  phase_upper := by decide +kernel
  accepted := by decide +kernel

def leaf0525 : Leaf 80 where
  rectangle := ⟨(751/3200),(191/800),(3/4),(19/25)⟩
  data := momentData0002
  roots := ![2961143148213548436502,107819714940490325097,447999591873646748,693743779266457379836,48374789732450744340]
  phase_lower := by decide +kernel
  phase_upper := by decide +kernel
  accepted := by decide +kernel

def leaf0526 : Leaf 80 where
  rectangle := ⟨(751/3200),(191/800),(37/50),(3/4)⟩
  data := momentData0002
  roots := ![2402772606645848636187,107789611201510385576,448493545915992383,693743779266457379836,48374789732450744340]
  phase_lower := by decide +kernel
  phase_upper := by decide +kernel
  accepted := by decide +kernel

def leaf0527 : Leaf 80 where
  rectangle := ⟨(369/1600),(751/3200),(3/4),(19/25)⟩
  data := momentData0002
  roots := ![3046335443167464671174,126882582650755336323,529870177234090959,693743720680402176639,48374789695564576614]
  phase_lower := by decide +kernel
  phase_upper := by decide +kernel
  accepted := by decide +kernel

def leaf0528 : Leaf 80 where
  rectangle := ⟨(369/1600),(751/3200),(37/50),(3/4)⟩
  data := momentData0002
  roots := ![2470813038964435122005,126861742469337476774,530513918654974209,693743720680402176639,48374789695564576614]
  phase_lower := by decide +kernel
  phase_upper := by decide +kernel
  accepted := by decide +kernel

def leaf0529 : Leaf 80 where
  rectangle := ⟨(303/1280),(191/800),(147/200),(37/50)⟩
  data := momentData0002
  roots := ![1092947613243963896526,95643630738077002820,392056466019615646,693743588557782311088,48374789610981035981]
  phase_lower := by decide +kernel
  phase_upper := by decide +kernel
  accepted := by decide +kernel

def leaf0530 : Leaf 80 where
  rectangle := ⟨(303/1280),(191/800),(73/100),(147/200)⟩
  data := momentData0002
  roots := ![844298570869541224976,95623908607910833516,392099122122978807,693743588557782311088,48374789610981035981]
  phase_lower := by decide +kernel
  phase_upper := by decide +kernel
  accepted := by decide +kernel

def leaf0531 : Leaf 80 where
  rectangle := ⟨(751/3200),(303/1280),(147/200),(37/50)⟩
  data := momentData0002
  roots := ![1123794542900481872809,105308289414831160522,433668953165942731,693743565305461130092,48374789597329448877]
  phase_lower := by decide +kernel
  phase_upper := by decide +kernel
  accepted := by decide +kernel

def leaf0532 : Leaf 80 where
  rectangle := ⟨(751/3200),(303/1280),(73/100),(147/200)⟩
  data := momentData0002
  roots := ![870762604251827759655,105289614996727299352,433728077584338861,693743565305461130092,48374789597329448877]
  phase_lower := by decide +kernel
  phase_upper := by decide +kernel
  accepted := by decide +kernel

def leaf0533 : Leaf 80 where
  rectangle := ⟨(303/1280),(191/800),(29/40),(73/100)⟩
  data := momentData0002
  roots := ![608001095813927677745,95601247923813667995,392113074820664277,693743588557782311088,48374789610981035981]
  phase_lower := by decide +kernel
  phase_upper := by decide +kernel
  accepted := by decide +kernel

def leaf0534 : Leaf 80 where
  rectangle := ⟨(3043/12800),(191/800),(289/400),(29/40)⟩
  data := momentData0002
  roots := ![205443205944863962856,89607669851083915351,364118169974829140,693743490716963294041,48374789548260804470]
  phase_lower := by decide +kernel
  phase_upper := by decide +kernel
  accepted := by decide +kernel

def leaf0535 : Leaf 80 where
  rectangle := ⟨(6099/25600),(191/800),(577/800),(289/400)⟩
  data := momentData0002
  roots := ![94475076591228239230,86633861833960011393,350224551648535434,693743441165549097677,48374789516394330869]
  phase_lower := by decide +kernel
  phase_upper := by decide +kernel
  accepted := by decide +kernel

def leaf0536 : Leaf 80 where
  rectangle := ⟨(6099/25600),(191/800),(18/25),(1153/1600)⟩
  data := momentData0002
  roots := ![88847877827745748238,86464636630800689292,348958043456664407,693743441165549097677,48374789516394330869]
  phase_lower := by decide +kernel
  phase_upper := by decide +kernel
  accepted := by decide +kernel

def leaf0537 : Leaf 80 where
  rectangle := ⟨(6099/25600),(191/800),(1153/1600),(577/800)⟩
  data := momentData0002
  roots := ![57202590464123332000,86465669001563408596,348961736398047121,693743441165549097677,48374789516394330869]
  phase_lower := by decide +kernel
  phase_upper := by decide +kernel
  accepted := by decide +kernel

def leaf0538 : Leaf 80 where
  rectangle := ⟨(3043/12800),(6099/25600),(577/800),(289/400)⟩
  data := momentData0002
  roots := ![62943449397532242422,89072781193217218013,360712478355117173,693743436539693136137,48374789513937782915]
  phase_lower := by decide +kernel
  phase_upper := by decide +kernel
  accepted := by decide +kernel

def leaf0539 : Leaf 80 where
  rectangle := ⟨(3043/12800),(6099/25600),(18/25),(577/800)⟩
  data := momentData0004
  roots := ![245322822593354618438,1780147412922864229,215005386803144170201,1221731000450860527366,53298845025191508833]
  phase_lower := by decide +kernel
  phase_upper := by decide +kernel
  accepted := by decide +kernel

def leaf0540 : Leaf 80 where
  rectangle := ⟨(303/1280),(3043/12800),(18/25),(29/40)⟩
  data := momentData0004
  roots := ![939646098484216645368,7072604509578235734,219377045715318848316,1221731131473929441291,53298845123867782775]
  phase_lower := by decide +kernel
  phase_upper := by decide +kernel
  accepted := by decide +kernel

def leaf0541 : Leaf 80 where
  rectangle := ⟨(751/3200),(303/1280),(29/40),(73/100)⟩
  data := momentData0004
  roots := ![1266880841183528786456,17823245047663586679,219091938740860996013,1221731386429415910926,53298845314619678957]
  phase_lower := by decide +kernel
  phase_upper := by decide +kernel
  accepted := by decide +kernel

def leaf0542 : Leaf 80 where
  rectangle := ⟨(751/3200),(303/1280),(18/25),(29/40)⟩
  data := momentData0004
  roots := ![1008868187171598394606,17756766156378641998,219364195479812938455,1221731386429415910926,53298845314619678957]
  phase_lower := by decide +kernel
  phase_upper := by decide +kernel
  accepted := by decide +kernel

def leaf0543 : Leaf 80 where
  rectangle := ⟨(1489/6400),(751/3200),(73/100),(147/200)⟩
  data := momentData0004
  roots := ![1494270612964197900395,27882449529351033926,218647349968499940493,1221731599705858139896,53298845475683081464]
  phase_lower := by decide +kernel
  phase_upper := by decide +kernel
  accepted := by decide +kernel

def leaf0544 : Leaf 80 where
  rectangle := ⟨(1489/6400),(751/3200),(147/200),(37/50)⟩
  data := momentData0004
  roots := ![1782629914105008027547,27949493871102306315,218088490144618632149,1221731599705858139896,53298845475683081464]
  phase_lower := by decide +kernel
  phase_upper := by decide +kernel
  accepted := by decide +kernel

def leaf0545 : Leaf 80 where
  rectangle := ⟨(369/1600),(1489/6400),(73/100),(147/200)⟩
  data := momentData0004
  roots := ![1450810657741945681109,37818828892582046625,218620408445236697674,1221731805643717207548,53298845629851431008]
  phase_lower := by decide +kernel
  phase_upper := by decide +kernel
  accepted := by decide +kernel

def leaf0546 : Leaf 80 where
  rectangle := ⟨(369/1600),(1489/6400),(147/200),(37/50)⟩
  data := momentData0004
  roots := ![1743327504598160616633,37888729998551077925,218061958324281327050,1221731805643717207548,53298845629851431008]
  phase_lower := by decide +kernel
  phase_upper := by decide +kernel
  accepted := by decide +kernel

def leaf0547 : Leaf 80 where
  rectangle := ⟨(1489/6400),(751/3200),(29/40),(73/100)⟩
  data := momentData0004
  roots := ![1218851146344680547648,27811798342464128526,219063885140092261576,1221731599705858139896,53298845475683081464]
  phase_lower := by decide +kernel
  phase_upper := by decide +kernel
  accepted := by decide +kernel

def leaf0548 : Leaf 80 where
  rectangle := ⟨(1489/6400),(751/3200),(18/25),(29/40)⟩
  data := momentData0004
  roots := ![956620067945725547087,27737572590000400056,219335754498149496511,1221731599705858139896,53298845475683081464]
  phase_lower := by decide +kernel
  phase_upper := by decide +kernel
  accepted := by decide +kernel

def leaf0549 : Leaf 80 where
  rectangle := ⟨(369/1600),(1489/6400),(29/40),(73/100)⟩
  data := momentData0004
  roots := ![1171221068549561052147,37745272513118579719,219036549812343825308,1221731805643717207548,53298845629851431008]
  phase_lower := by decide +kernel
  phase_upper := by decide +kernel
  accepted := by decide +kernel

def leaf0550 : Leaf 80 where
  rectangle := ⟨(369/1600),(1489/6400),(18/25),(29/40)⟩
  data := momentData0004
  roots := ![904808058304309724176,37668100511329131804,219308041783421678179,1221731805643717207548,53298845629851431008]
  phase_lower := by decide +kernel
  phase_upper := by decide +kernel
  accepted := by decide +kernel

def leaf0551 : Leaf 80 where
  rectangle := ⟨(29/128),(369/1600),(3/4),(19/25)⟩
  data := momentData0004
  roots := ![3741303036589202421795,59383761623669634260,220358383639102616974,1221732255185000023578,53298845955949561549]
  phase_lower := by decide +kernel
  phase_upper := by decide +kernel
  accepted := by decide +kernel

def leaf0552 : Leaf 80 where
  rectangle := ⟨(29/128),(369/1600),(37/50),(3/4)⟩
  data := momentData0004
  roots := ![3084940551100791878856,59176855857693507981,222462553054145762045,1221732255185000023578,53298845955949561549]
  phase_lower := by decide +kernel
  phase_upper := by decide +kernel
  accepted := by decide +kernel

def leaf0553 : Leaf 80 where
  rectangle := ⟨(89/400),(29/128),(3/4),(19/25)⟩
  data := momentData0004
  roots := ![3688123466951094112644,78328801539128388823,220310140600030661004,1221732614639870910800,53298846216543280366]
  phase_lower := by decide +kernel
  phase_upper := by decide +kernel
  accepted := by decide +kernel

def leaf0554 : Leaf 80 where
  rectangle := ⟨(89/400),(29/128),(37/50),(3/4)⟩
  data := momentData0004
  roots := ![3015666965414312882449,78117182348228711895,222412602347430524350,1221732614639870910800,53298846216543280366]
  phase_lower := by decide +kernel
  phase_upper := by decide +kernel
  accepted := by decide +kernel

def leaf0555 : Leaf 80 where
  rectangle := ⟨(1463/6400),(369/1600),(73/100),(37/50)⟩
  data := momentData0004
  roots := ![2290113231218882282768,48345533543351524159,224019307042503914116,1221732004434018050270,53298845777362922946]
  phase_lower := by decide +kernel
  phase_upper := by decide +kernel
  accepted := by decide +kernel

def leaf0556 : Leaf 80 where
  rectangle := ⟨(29/128),(1463/6400),(73/100),(37/50)⟩
  data := momentData0004
  roots := ![2248873783933106629849,58131292800617836587,223993282149472259849,1221732196264441898738,53298845918449481053]
  phase_lower := by decide +kernel
  phase_upper := by decide +kernel
  accepted := by decide +kernel

def leaf0557 : Leaf 80 where
  rectangle := ⟨(1463/6400),(369/1600),(29/40),(73/100)⟩
  data := momentData0004
  roots := ![1123990607798170299952,47547793247602635659,219009920391580958018,1221732004434018050270,53298845777362922946]
  phase_lower := by decide +kernel
  phase_upper := by decide +kernel
  accepted := by decide +kernel

def leaf0558 : Leaf 80 where
  rectangle := ⟨(1463/6400),(369/1600),(18/25),(29/40)⟩
  data := momentData0004
  roots := ![853432158247350925871,47469320807665465805,219281044796209442413,1221732004434018050270,53298845777362922946]
  phase_lower := by decide +kernel
  phase_upper := by decide +kernel
  accepted := by decide +kernel

def leaf0559 : Leaf 80 where
  rectangle := ⟨(29/128),(1463/6400),(29/40),(73/100)⟩
  data := momentData0004
  roots := ![1077159764090508291064,57197558694463612596,218983984619144371523,1221732196264441898738,53298845918449481053]
  phase_lower := by decide +kernel
  phase_upper := by decide +kernel
  accepted := by decide +kernel

def leaf0560 : Leaf 80 where
  rectangle := ⟨(29/128),(1463/6400),(18/25),(29/40)⟩
  data := momentData0004
  roots := ![802492367774849152174,57118536156726072167,219254751105985458031,1221732196264441898738,53298845918449481053]
  phase_lower := by decide +kernel
  phase_upper := by decide +kernel
  accepted := by decide +kernel

def leaf0561 : Leaf 80 where
  rectangle := ⟨(89/400),(29/128),(73/100),(147/200)⟩
  data := momentData0004
  roots := ![1506869687958661041888,76696749022478850289,218547012491557901464,1221732614639870910800,53298846216543280366]
  phase_lower := by decide +kernel
  phase_upper := by decide +kernel
  accepted := by decide +kernel

def leaf0562 : Leaf 80 where
  rectangle := ⟨(89/400),(29/128),(147/200),(37/50)⟩
  data := momentData0004
  roots := ![1813335449327934671278,76829514081225645330,217989978789537714893,1221732614639870910800,53298846216543280366]
  phase_lower := by decide +kernel
  phase_upper := by decide +kernel
  accepted := by decide +kernel

def leaf0563 : Leaf 80 where
  rectangle := ⟨(1437/6400),(29/128),(29/40),(73/100)⟩
  data := momentData0004
  roots := ![1030728537426575025480,66686694217303430602,218958730343750218654,1221732381319355780586,53298846053336984337]
  phase_lower := by decide +kernel
  phase_upper := by decide +kernel
  accepted := by decide +kernel

def leaf0564 : Leaf 80 where
  rectangle := ⟨(1437/6400),(29/128),(18/25),(29/40)⟩
  data := momentData0004
  roots := ![751988686886804403083,66607524606231393791,219229148391115103721,1221732381319355780586,53298846053336984337]
  phase_lower := by decide +kernel
  phase_upper := by decide +kernel
  accepted := by decide +kernel

def leaf0565 : Leaf 80 where
  rectangle := ⟨(89/400),(1437/6400),(29/40),(73/100)⟩
  data := momentData0004
  roots := ![984696927806370503204,76012222363243332269,218934145521490093249,1221732559779842025945,53298846182245244360]
  phase_lower := by decide +kernel
  phase_upper := by decide +kernel
  accepted := by decide +kernel

def leaf0566 : Leaf 80 where
  rectangle := ⟨(89/400),(1437/6400),(18/25),(29/40)⟩
  data := momentData0004
  roots := ![701921115583216678600,75933146477826964564,219204224438856468038,1221732559779842025945,53298846182245244360]
  phase_lower := by decide +kernel
  phase_upper := by decide +kernel
  accepted := by decide +kernel

def leaf0567 : Leaf 80 where
  rectangle := ⟨(699/3200),(89/400),(3/4),(19/25)⟩
  data := momentData0004
  roots := ![3635765728616831380843,96648204117369698423,220264416020525024932,1221732948638699493119,53298846454292579977]
  phase_lower := by decide +kernel
  phase_upper := by decide +kernel
  accepted := by decide +kernel

def leaf0568 : Leaf 80 where
  rectangle := ⟨(699/3200),(89/400),(37/50),(3/4)⟩
  data := momentData0004
  roots := ![2947503291122915514225,96437206242971509615,222365260444914627899,1221732948638699493119,53298846454292579977]
  phase_lower := by decide +kernel
  phase_upper := by decide +kernel
  accepted := by decide +kernel

def leaf0569 : Leaf 80 where
  rectangle := ⟨(343/1600),(699/3200),(3/4),(19/25)⟩
  data := momentData0004
  roots := ![3584229821586414226392,114324203632027595240,220221120694534825305,1221733258557946711165,53298846670828275664]
  phase_lower := by decide +kernel
  phase_upper := by decide +kernel
  accepted := by decide +kernel

def leaf0570 : Leaf 80 where
  rectangle := ⟨(343/1600),(699/3200),(37/50),(3/4)⟩
  data := momentData0004
  roots := ![2880449528226599774187,114116328569511439774,222320434896182943061,1221733258557946711165,53298846670828275664]
  phase_lower := by decide +kernel
  phase_upper := by decide +kernel
  accepted := by decide +kernel

def leaf0571 : Leaf 80 where
  rectangle := ⟨(699/3200),(89/400),(73/100),(37/50)⟩
  data := momentData0004
  roots := ![2308166034477681700167,96194561014239032729,223922371612906874823,1221732948638699493119,53298846454292579977]
  phase_lower := by decide +kernel
  phase_upper := by decide +kernel
  accepted := by decide +kernel

def leaf0572 : Leaf 80 where
  rectangle := ⟨(1411/6400),(89/400),(29/40),(73/100)⟩
  data := momentData0004
  roots := ![939064935229894724234,85173248039985710297,218910218215831030160,1221732731823727772409,53298846305388220716]
  phase_lower := by decide +kernel
  phase_upper := by decide +kernel
  accepted := by decide +kernel

def leaf0573 : Leaf 80 where
  rectangle := ⟨(1411/6400),(89/400),(18/25),(29/40)⟩
  data := momentData0004
  roots := ![652289653864085978723,85094420895323191341,219179967145360349404,1221732731823727772409,53298846305388220716]
  phase_lower := by decide +kernel
  phase_upper := by decide +kernel
  accepted := by decide +kernel

def leaf0574 : Leaf 80 where
  rectangle := ⟨(699/3200),(1411/6400),(29/40),(73/100)⟩
  data := momentData0004
  roots := ![893832559697147688573,94169884100727707759,218886936597615505242,1221732897625614468458,53298846422974032375]
  phase_lower := by decide +kernel
  phase_upper := by decide +kernel
  accepted := by decide +kernel

def leaf0575 : Leaf 80 where
  rectangle := ⟨(699/3200),(1411/6400),(18/25),(29/40)⟩
  data := momentData0004
  roots := ![603094301729412303455,94091411122383251774,219156364515670256105,1221732897625614468458,53298846422974032375]
  phase_lower := by decide +kernel
  phase_upper := by decide +kernel
  accepted := by decide +kernel

end Erdos513.Certificates.ArithmeticA8Data
