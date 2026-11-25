import Erdos513.Certificates.ArithmeticA5Moments06
import Erdos513.Certificates.ArithmeticA5Moments07

/- Original A5 integer rows with proposed endpoint enclosures. All proof
fields below are checked in the Lean kernel; no external computation is trusted. -/
set_option maxHeartbeats 0
set_option maxRecDepth 300000
set_option Elab.async false

namespace Erdos513.Certificates.ArithmeticA5Data
open ArithmeticA5Certificate ArithmeticRows EndpointInterval
open ArithmeticGroupedMoments

def leaf0384 : Leaf 80 where
  rectangle := ⟨(29/200),(59/400),(309/400),(1249/1600)⟩
  data := momentData0100
  roots := ![1283134491080647465946,85894637539939654306,6203837356966908350257,166748028866567941818,25672175958528760219]
  phase_lower := by decide +kernel
  phase_upper := by decide +kernel
  accepted := by decide +kernel

def leaf0385 : Leaf 80 where
  rectangle := ⟨(29/200),(59/400),(1249/1600),(631/800)⟩
  data := momentData0100
  roots := ![1969088259793059251292,0,6203837356966908350257,166748028866567941818,25672175958528760219]
  phase_lower := by decide +kernel
  phase_upper := by decide +kernel
  accepted := by decide +kernel

def leaf0386 : Leaf 80 where
  rectangle := ⟨(7/50),(29/200),(631/800),(161/200)⟩
  data := momentData0102
  roots := ![3666617128792678673079,0,5695149689402763686540,280744698537981732939,30600664312311921544]
  phase_lower := by decide +kernel
  phase_upper := by decide +kernel
  accepted := by decide +kernel

def leaf0387 : Leaf 80 where
  rectangle := ⟨(7/50),(29/200),(309/400),(631/800)⟩
  data := momentData0102
  roots := ![2487124566562145130790,448923100661312010741,5695149689402763686540,280744698537981732939,30600664312311921544]
  phase_lower := by decide +kernel
  phase_upper := by decide +kernel
  accepted := by decide +kernel

def leaf0388 : Leaf 80 where
  rectangle := ⟨(59/400),(3/20),(1223/1600),(309/400)⟩
  data := momentData0104
  roots := ![1332207480783421379273,85278336083124702808,6456264127104176774246,122328240989561349641,24264533792196408483]
  phase_lower := by decide +kernel
  phase_upper := by decide +kernel
  accepted := by decide +kernel

def leaf0389 : Leaf 80 where
  rectangle := ⟨(59/400),(3/20),(121/160),(1223/1600)⟩
  data := momentData0104
  roots := ![1614007491400326916520,422067758873775382290,6456264127104176774246,122328240989561349641,24264533792196408483]
  phase_lower := by decide +kernel
  phase_upper := by decide +kernel
  accepted := by decide +kernel

def leaf0390 : Leaf 80 where
  rectangle := ⟨(29/200),(59/400),(1223/1600),(309/400)⟩
  data := momentData0104
  roots := ![1405028916617468136950,85660208346742849819,6456260459708647642384,122328305030281667424,24264533825100125320]
  phase_lower := by decide +kernel
  phase_upper := by decide +kernel
  accepted := by decide +kernel

def leaf0391 : Leaf 80 where
  rectangle := ⟨(29/200),(59/400),(121/160),(1223/1600)⟩
  data := momentData0104
  roots := ![1471160456053684124733,422278995857263299115,6456260459708647642384,122328305030281667424,24264533825100125320]
  phase_lower := by decide +kernel
  phase_upper := by decide +kernel
  accepted := by decide +kernel

def leaf0392 : Leaf 80 where
  rectangle := ⟨(59/400),(3/20),(1197/1600),(121/160)⟩
  data := momentData0105
  roots := ![1347947894626874538781,103268919473654224352,6568025579787657608415,75636731780864429195,22435537494249612435]
  phase_lower := by decide +kernel
  phase_upper := by decide +kernel
  accepted := by decide +kernel

def leaf0393 : Leaf 80 where
  rectangle := ⟨(59/400),(3/20),(37/50),(1197/1600)⟩
  data := momentData0105
  roots := ![1627391031652908270115,478808215456476081109,6568025579787657608415,75636731780864429195,22435537494249612435]
  phase_lower := by decide +kernel
  phase_upper := by decide +kernel
  accepted := by decide +kernel

def leaf0394 : Leaf 80 where
  rectangle := ⟨(29/200),(59/400),(1197/1600),(121/160)⟩
  data := momentData0105
  roots := ![1395691527859140185508,102747986224794986103,6568022602348059366265,75636796940169805685,22435537530587349181]
  phase_lower := by decide +kernel
  phase_upper := by decide +kernel
  accepted := by decide +kernel

def leaf0395 : Leaf 80 where
  rectangle := ⟨(29/200),(59/400),(37/50),(1197/1600)⟩
  data := momentData0105
  roots := ![1465653060338066220930,478112861466881519813,6568022602348059366265,75636796940169805685,22435537530587349181]
  phase_lower := by decide +kernel
  phase_upper := by decide +kernel
  accepted := by decide +kernel

def leaf0396 : Leaf 80 where
  rectangle := ⟨(57/400),(29/200),(1223/1600),(309/400)⟩
  data := momentData0104
  roots := ![1486733815623750185208,86027429273341512624,6456256974125299710266,122328364803461346342,24264533855286334914]
  phase_lower := by decide +kernel
  phase_upper := by decide +kernel
  accepted := by decide +kernel

def leaf0397 : Leaf 80 where
  rectangle := ⟨(57/400),(29/200),(121/160),(1223/1600)⟩
  data := momentData0104
  roots := ![1331292595998774720812,422481313742320080445,6456256974125299710266,122328364803461346342,24264533855286334914]
  phase_lower := by decide +kernel
  phase_upper := by decide +kernel
  accepted := by decide +kernel

def leaf0398 : Leaf 80 where
  rectangle := ⟨(7/50),(57/400),(1223/1600),(309/400)⟩
  data := momentData0104
  roots := ![1566996377763437753070,86380280922318956055,6456253664243495803948,122328420526029820450,24264533882937637654]
  phase_lower := by decide +kernel
  phase_upper := by decide +kernel
  accepted := by decide +kernel

def leaf0399 : Leaf 80 where
  rectangle := ⟨(7/50),(57/400),(121/160),(1223/1600)⟩
  data := momentData0104
  roots := ![1213456788608772939902,422674896643796548923,6456253664243495803948,122328420526029820450,24264533882937637654]
  phase_lower := by decide +kernel
  phase_upper := by decide +kernel
  accepted := by decide +kernel

def leaf0400 : Leaf 80 where
  rectangle := ⟨(57/400),(29/200),(1197/1600),(121/160)⟩
  data := momentData0105
  roots := ![1453607128498649407824,102242748304272501966,6568019772516462043934,75636857757393007457,22435537563923966425]
  phase_lower := by decide +kernel
  phase_upper := by decide +kernel
  accepted := by decide +kernel

def leaf0401 : Leaf 80 where
  rectangle := ⟨(57/400),(29/200),(37/50),(1197/1600)⟩
  data := momentData0105
  roots := ![1306716531685740728627,477439061803344333615,6568019772516462043934,75636857757393007457,22435537563923966425]
  phase_lower := by decide +kernel
  phase_upper := by decide +kernel
  accepted := by decide +kernel

def leaf0402 : Leaf 80 where
  rectangle := ⟨(7/50),(57/400),(1197/1600),(121/160)⟩
  data := momentData0105
  roots := ![1510490844634824780795,101752968932083064634,6568017085331750948588,75636914453252781721,22435537594461099664]
  phase_lower := by decide +kernel
  phase_upper := by decide +kernel
  accepted := by decide +kernel

def leaf0403 : Leaf 80 where
  rectangle := ⟨(7/50),(57/400),(37/50),(1197/1600)⟩
  data := momentData0105
  roots := ![1164958667692422150366,476786479582524362420,6568017085331750948588,75636914453252781721,22435537594461099664]
  phase_lower := by decide +kernel
  phase_upper := by decide +kernel
  accepted := by decide +kernel

def leaf0404 : Leaf 80 where
  rectangle := ⟨(17/100),(19/100),(47/50),1⟩
  data := momentData0107
  roots := ![8549034306968419203894,33340308525737341753,143644509281452526,1251709741415319631760,57396903389308832569]
  phase_lower := by decide +kernel
  phase_upper := by decide +kernel
  accepted := by decide +kernel

def leaf0405 : Leaf 80 where
  rectangle := ⟨(17/100),(19/100),(22/25),(47/50)⟩
  data := momentData0106
  roots := ![8954486312390785566719,97937519389224032994,177356000440500695,1233797577495917040637,55041069677721432409]
  phase_lower := by decide +kernel
  phase_upper := by decide +kernel
  accepted := by decide +kernel

def leaf0406 : Leaf 80 where
  rectangle := ⟨(3/20),(17/100),(47/50),1⟩
  data := momentData0108
  roots := ![8145800268243658696453,32989921825075702691,63506910453503381,1232247349820711579934,55589159154357832661]
  phase_lower := by decide +kernel
  phase_upper := by decide +kernel
  accepted := by decide +kernel

def leaf0407 : Leaf 80 where
  rectangle := ⟨(3/20),(17/100),(22/25),(47/50)⟩
  data := momentData0106
  roots := ![10699207314450105770366,134574611799053607357,148533015650865727,1233796814323314388918,55041069244204312668]
  phase_lower := by decide +kernel
  phase_upper := by decide +kernel
  accepted := by decide +kernel

def leaf0408 : Leaf 80 where
  rectangle := ⟨(9/50),(19/100),(17/20),(22/25)⟩
  data := momentData0110
  roots := ![5534232358617969750782,57044723522320052603,113996883586627300,1257003794778050140334,55666053041574432508]
  phase_lower := by decide +kernel
  phase_upper := by decide +kernel
  accepted := by decide +kernel

def leaf0409 : Leaf 80 where
  rectangle := ⟨(9/50),(19/100),(41/50),(17/20)⟩
  data := momentData0109
  roots := ![5375382451470712762548,62032695947887434241,748197918589822251257,1153373000900767964543,53738850652883492408]
  phase_lower := by decide +kernel
  phase_upper := by decide +kernel
  accepted := by decide +kernel

def leaf0410 : Leaf 80 where
  rectangle := ⟨(17/100),(9/50),(17/20),(22/25)⟩
  data := momentData0111
  roots := ![5432421179348500514216,64627736376809817794,103264659149596470,1251814919706437272816,55007006584841399084]
  phase_lower := by decide +kernel
  phase_upper := by decide +kernel
  accepted := by decide +kernel

def leaf0411 : Leaf 80 where
  rectangle := ⟨(7/40),(9/50),(41/50),(17/20)⟩
  data := momentData0109
  roots := ![5626009489658087751824,67427403703417439048,748179334248416120605,1153372781768392551252,53738850538553861415]
  phase_lower := by decide +kernel
  phase_upper := by decide +kernel
  accepted := by decide +kernel

def leaf0412 : Leaf 80 where
  rectangle := ⟨(17/100),(7/40),(41/50),(17/20)⟩
  data := momentData0112
  roots := ![5152301506677685582661,355614588999796543926,89295562414493546,1247059034845669525481,54928790202308343129]
  phase_lower := by decide +kernel
  phase_upper := by decide +kernel
  accepted := by decide +kernel

def leaf0413 : Leaf 80 where
  rectangle := ⟨(37/200),(19/100),(161/200),(41/50)⟩
  data := momentData0114
  roots := ![2913351782699661386199,51180387747839228307,1587257193965407520329,1024032475655594687702,51555482946713116017]
  phase_lower := by decide +kernel
  phase_upper := by decide +kernel
  accepted := by decide +kernel

def leaf0414 : Leaf 80 where
  rectangle := ⟨(37/200),(19/100),(79/100),(161/200)⟩
  data := momentData0114
  roots := ![3598545670216378824279,289358031341176426792,1587257193965407520329,1024032475655594687702,51555482946713116017]
  phase_lower := by decide +kernel
  phase_upper := by decide +kernel
  accepted := by decide +kernel

def leaf0415 : Leaf 80 where
  rectangle := ⟨(9/50),(37/200),(161/200),(41/50)⟩
  data := momentData0115
  roots := ![2855642886946409767132,52243607006087321307,2074689572337259010231,948899303543975730159,50151202165999547449]
  phase_lower := by decide +kernel
  phase_upper := by decide +kernel
  accepted := by decide +kernel

def leaf0416 : Leaf 80 where
  rectangle := ⟨(9/50),(37/200),(79/100),(161/200)⟩
  data := momentData0115
  roots := ![3527710145856660783450,298317340247646599367,2074689572337259010231,948899303543975730159,50151202165999547449]
  phase_lower := by decide +kernel
  phase_upper := by decide +kernel
  accepted := by decide +kernel

def leaf0417 : Leaf 80 where
  rectangle := ⟨(3/16),(19/100),(313/400),(79/100)⟩
  data := momentData0117
  roots := ![1402962088739933049565,35896442944773900120,4063940339480260795793,619703483046922206830,42223992514238210397]
  phase_lower := by decide +kernel
  phase_upper := by decide +kernel
  accepted := by decide +kernel

def leaf0418 : Leaf 80 where
  rectangle := ⟨(3/16),(19/100),(31/40),(313/400)⟩
  data := momentData0117
  roots := ![1696543836373171127500,179217095989550033034,4063940339480260795793,619703483046922206830,42223992514238210397]
  phase_lower := by decide +kernel
  phase_upper := by decide +kernel
  accepted := by decide +kernel

def leaf0419 : Leaf 80 where
  rectangle := ⟨(37/200),(3/16),(313/400),(79/100)⟩
  data := momentData0117
  roots := ![1564050003046507645466,39110440276739272785,4063931598616080381369,619703563346535485409,42223992562686327743]
  phase_lower := by decide +kernel
  phase_upper := by decide +kernel
  accepted := by decide +kernel

def leaf0420 : Leaf 80 where
  rectangle := ⟨(37/200),(3/16),(31/40),(313/400)⟩
  data := momentData0117
  roots := ![1564171955781207059902,182225646235640743938,4063931598616080381369,619703563346535485409,42223992562686327743]
  phase_lower := by decide +kernel
  phase_upper := by decide +kernel
  accepted := by decide +kernel

def leaf0421 : Leaf 80 where
  rectangle := ⟨(3/16),(19/100),(307/400),(31/40)⟩
  data := momentData0118
  roots := ![1376217409574361013571,43571949087675307204,5483142285602506017011,358750391229631545717,34207738350095430525]
  phase_lower := by decide +kernel
  phase_upper := by decide +kernel
  accepted := by decide +kernel

def leaf0422 : Leaf 80 where
  rectangle := ⟨(151/800),(19/100),(19/25),(611/800)⟩
  data := momentData0118
  roots := ![1235723186952239389429,182426348048919684967,5483142285597727867105,358750315215384524302,34207738308971228978]
  phase_lower := by decide +kernel
  phase_upper := by decide +kernel
  accepted := by decide +kernel

def leaf0423 : Leaf 80 where
  rectangle := ⟨(151/800),(19/100),(611/800),(307/400)⟩
  data := momentData0118
  roots := ![863104988697379575559,101725889981404954609,5483142285597727867105,358750315215384524302,34207738308971228978]
  phase_lower := by decide +kernel
  phase_upper := by decide +kernel
  accepted := by decide +kernel

def leaf0424 : Leaf 80 where
  rectangle := ⟨(3/16),(151/800),(19/25),(307/400)⟩
  data := momentData0118
  roots := ![1517757320097777552624,203680058598573531714,5483137081180077141232,358750376197843129913,34207738344453162206]
  phase_lower := by decide +kernel
  phase_upper := by decide +kernel
  accepted := by decide +kernel

def leaf0425 : Leaf 80 where
  rectangle := ⟨(37/200),(3/16),(307/400),(31/40)⟩
  data := momentData0118
  roots := ![1513762667125884387031,45867667358652041509,5483131979151800305642,358750507626556367638,34207738417234053571]
  phase_lower := by decide +kernel
  phase_upper := by decide +kernel
  accepted := by decide +kernel

def leaf0426 : Leaf 80 where
  rectangle := ⟨(37/200),(3/16),(19/25),(307/400)⟩
  data := momentData0118
  roots := ![1504950746274371433366,207608947589715295120,5483131979151800305642,358750507626556367638,34207738417234053571]
  phase_lower := by decide +kernel
  phase_upper := by decide +kernel
  accepted := by decide +kernel

def leaf0427 : Leaf 80 where
  rectangle := ⟨(73/400),(37/200),(313/400),(79/100)⟩
  data := momentData0117
  roots := ![1735088229620152116039,42237674460011113664,4063923200114034220859,619703639388129014217,42223992607950306113]
  phase_lower := by decide +kernel
  phase_upper := by decide +kernel
  accepted := by decide +kernel

def leaf0428 : Leaf 80 where
  rectangle := ⟨(73/400),(37/200),(31/40),(313/400)⟩
  data := momentData0117
  roots := ![1452595017614080327774,185152878346614927165,4063923200114034220859,619703639388129014217,42223992607950306113]
  phase_lower := by decide +kernel
  phase_upper := by decide +kernel
  accepted := by decide +kernel

def leaf0429 : Leaf 80 where
  rectangle := ⟨(9/50),(73/400),(313/400),(79/100)⟩
  data := momentData0119
  roots := ![1374044397979846039354,35057237377234566406,4634310674049623918543,519137094959842567144,39395134050112998262]
  phase_lower := by decide +kernel
  phase_upper := by decide +kernel
  accepted := by decide +kernel

def leaf0430 : Leaf 80 where
  rectangle := ⟨(9/50),(73/400),(31/40),(313/400)⟩
  data := momentData0119
  roots := ![1660937729156004149882,175888359518173164227,4634310674049623918543,519137094959842567144,39395134050112998262]
  phase_lower := by decide +kernel
  phase_upper := by decide +kernel
  accepted := by decide +kernel

def leaf0431 : Leaf 80 where
  rectangle := ⟨(73/400),(37/200),(307/400),(31/40)⟩
  data := momentData0118
  roots := ![1662974857500506795480,48100912794127379432,5483122076841680588583,358750617878751580641,34207738479976998778]
  phase_lower := by decide +kernel
  phase_upper := by decide +kernel
  accepted := by decide +kernel

def leaf0432 : Leaf 80 where
  rectangle := ⟨(73/400),(37/200),(19/25),(307/400)⟩
  data := momentData0118
  roots := ![1372666453942301896488,209626121215074648727,5483122076841680588583,358750617878751580641,34207738479976998778]
  phase_lower := by decide +kernel
  phase_upper := by decide +kernel
  accepted := by decide +kernel

def leaf0433 : Leaf 80 where
  rectangle := ⟨(9/50),(73/400),(307/400),(31/40)⟩
  data := momentData0120
  roots := ![1372097809825834927514,45684904918633201505,5192998302523609311361,413745309166000740439,35910790002102776711]
  phase_lower := by decide +kernel
  phase_upper := by decide +kernel
  accepted := by decide +kernel

def leaf0434 : Leaf 80 where
  rectangle := ⟨(9/50),(73/400),(19/25),(307/400)⟩
  data := momentData0120
  roots := ![1655974825791199590512,217730618728333388237,5192998302523609311361,413745309166000740439,35910790002102776711]
  phase_lower := by decide +kernel
  phase_upper := by decide +kernel
  accepted := by decide +kernel

def leaf0435 : Leaf 80 where
  rectangle := ⟨(7/40),(9/50),(161/200),(41/50)⟩
  data := momentData0121
  roots := ![2816462379084354969736,65510932407512823819,2114581358923195121531,932640192270353239937,49523472020573418047]
  phase_lower := by decide +kernel
  phase_upper := by decide +kernel
  accepted := by decide +kernel

def leaf0436 : Leaf 80 where
  rectangle := ⟨(7/40),(9/50),(79/100),(319/400)⟩
  data := momentData0121
  roots := ![2742867754519576675373,356637720709110624486,2114581358923195121531,932640192270353239937,49523472020573418047]
  phase_lower := by decide +kernel
  phase_upper := by decide +kernel
  accepted := by decide +kernel

def leaf0437 : Leaf 80 where
  rectangle := ⟨(7/40),(9/50),(319/400),(161/200)⟩
  data := momentData0121
  roots := ![1905344388590030967558,196416129307815369512,2114581358923195121531,932640192270353239937,49523472020573418047]
  phase_lower := by decide +kernel
  phase_upper := by decide +kernel
  accepted := by decide +kernel

def leaf0438 : Leaf 80 where
  rectangle := ⟨(17/100),(7/40),(161/200),(41/50)⟩
  data := momentData0121
  roots := ![3157957895826388280321,72348190093577785562,2114570779068704017969,932640247482562568005,49523472057132145419]
  phase_lower := by decide +kernel
  phase_upper := by decide +kernel
  accepted := by decide +kernel

def leaf0439 : Leaf 80 where
  rectangle := ⟨(17/100),(7/40),(79/100),(161/200)⟩
  data := momentData0121
  roots := ![3268250844513938359754,394132392657320717361,2114570779068704017969,932640247482562568005,49523472057132145419]
  phase_lower := by decide +kernel
  phase_upper := by decide +kernel
  accepted := by decide +kernel

def leaf0440 : Leaf 80 where
  rectangle := ⟨(71/400),(9/50),(313/400),(79/100)⟩
  data := momentData0119
  roots := ![1529955811217584869335,38126584725790335938,4634303239735431055189,519137159193797258168,39395134087648275717]
  phase_lower := by decide +kernel
  phase_upper := by decide +kernel
  accepted := by decide +kernel

def leaf0441 : Leaf 80 where
  rectangle := ⟨(71/400),(9/50),(31/40),(313/400)⟩
  data := momentData0119
  roots := ![1537192111262377861752,178765945003806865837,4634303239735431055189,519137159193797258168,39395134087648275717]
  phase_lower := by decide +kernel
  phase_upper := by decide +kernel
  accepted := by decide +kernel

def leaf0442 : Leaf 80 where
  rectangle := ⟨(7/40),(71/400),(313/400),(79/100)⟩
  data := momentData0119
  roots := ![1695026528370261564549,41109612138789029539,4634296108780845092757,519137219877437269855,39395134122612503952]
  phase_lower := by decide +kernel
  phase_upper := by decide +kernel
  accepted := by decide +kernel

def leaf0443 : Leaf 80 where
  rectangle := ⟨(7/40),(71/400),(31/40),(313/400)⟩
  data := momentData0119
  roots := ![1431318686923254432621,181562503548813296534,4634296108780845092757,519137219877437269855,39395134122612503952]
  phase_lower := by decide +kernel
  phase_upper := by decide +kernel
  accepted := by decide +kernel

def leaf0444 : Leaf 80 where
  rectangle := ⟨(71/400),(9/50),(307/400),(31/40)⟩
  data := momentData0120
  roots := ![1499433891687507823575,47690449075842144813,5192989157442602351258,413745412810215083893,35910790064280123123]
  phase_lower := by decide +kernel
  phase_upper := by decide +kernel
  accepted := by decide +kernel

def leaf0445 : Leaf 80 where
  rectangle := ⟨(71/400),(9/50),(19/25),(307/400)⟩
  data := momentData0120
  roots := ![1505467774652843913333,219526834318852320353,5192989157442602351258,413745412810215083893,35910790064280123123]
  phase_lower := by decide +kernel
  phase_upper := by decide +kernel
  accepted := by decide +kernel

def leaf0446 : Leaf 80 where
  rectangle := ⟨(7/40),(71/400),(307/400),(31/40)⟩
  data := momentData0120
  roots := ![1637756101544437049133,49638977634616779120,5192980385584405779666,413745510760881150704,35910790122223426991]
  phase_lower := by decide +kernel
  phase_upper := by decide +kernel
  accepted := by decide +kernel

def leaf0447 : Leaf 80 where
  rectangle := ⟨(7/40),(71/400),(19/25),(307/400)⟩
  data := momentData0120
  roots := ![1371251383464944472809,221271811440885988223,5192980385584405779666,413745510760881150704,35910790122223426991]
  phase_lower := by decide +kernel
  phase_upper := by decide +kernel
  accepted := by decide +kernel

end Erdos513.Certificates.ArithmeticA5Data
