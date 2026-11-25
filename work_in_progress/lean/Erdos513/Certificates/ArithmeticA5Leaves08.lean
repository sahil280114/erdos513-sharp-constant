import Erdos513.Certificates.ArithmeticA5Moments09
import Erdos513.Certificates.ArithmeticA5Moments10

/- Original A5 integer rows with proposed endpoint enclosures. All proof
fields below are checked in the Lean kernel; no external computation is trusted. -/
set_option maxHeartbeats 0
set_option maxRecDepth 300000
set_option Elab.async false

namespace Erdos513.Certificates.ArithmeticA5Data
open ArithmeticA5Certificate ArithmeticRows EndpointInterval
open ArithmeticGroupedMoments

def leaf0512 : Leaf 80 where
  rectangle := ⟨(11/50),(9/40),(79/100),(161/200)⟩
  data := momentData0145
  roots := ![3881346698540491263636,12951053365053571226,324237127857782359460,1229021768309163775202,55616551689294851413]
  phase_lower := by decide +kernel
  phase_upper := by decide +kernel
  accepted := by decide +kernel

def leaf0513 : Leaf 80 where
  rectangle := ⟨(9/40),(23/100),(31/40),(79/100)⟩
  data := momentData0146
  roots := ![3032670337978867033308,14516881843301608958,3500570680145320253285,743942533383083158178,46146665131248935116]
  phase_lower := by decide +kernel
  phase_upper := by decide +kernel
  accepted := by decide +kernel

def leaf0514 : Leaf 80 where
  rectangle := ⟨(91/400),(23/100),(307/400),(31/40)⟩
  data := momentData0147
  roots := ![1483685785129965645853,7275604621883439464,4793454699953050931752,514557403783024691315,39894389649234800497]
  phase_lower := by decide +kernel
  phase_upper := by decide +kernel
  accepted := by decide +kernel

def leaf0515 : Leaf 80 where
  rectangle := ⟨(91/400),(23/100),(19/25),(307/400)⟩
  data := momentData0147
  roots := ![1776400035729794092878,7276206620617383387,4793454699953050931752,514557403783024691315,39894389649234800497]
  phase_lower := by decide +kernel
  phase_upper := by decide +kernel
  accepted := by decide +kernel

def leaf0516 : Leaf 80 where
  rectangle := ⟨(9/40),(91/400),(307/400),(31/40)⟩
  data := momentData0148
  roots := ![1467015766761670880138,7145264792738571642,5176587738551421297781,447797800521244307766,37810891130922602080]
  phase_lower := by decide +kernel
  phase_upper := by decide +kernel
  accepted := by decide +kernel

def leaf0517 : Leaf 80 where
  rectangle := ⟨(9/40),(91/400),(19/25),(307/400)⟩
  data := momentData0148
  roots := ![1756969232633528259368,7150845093632031374,5176587738551421297781,447797800521244307766,37810891130922602080]
  phase_lower := by decide +kernel
  phase_upper := by decide +kernel
  accepted := by decide +kernel

def leaf0518 : Leaf 80 where
  rectangle := ⟨(11/50),(9/40),(31/40),(79/100)⟩
  data := momentData0149
  roots := ![2999773921240783988916,14017880165812453970,3799284465378255341708,696601171169469133834,44941874595754447884]
  phase_lower := by decide +kernel
  phase_upper := by decide +kernel
  accepted := by decide +kernel

def leaf0519 : Leaf 80 where
  rectangle := ⟨(89/400),(9/40),(307/400),(31/40)⟩
  data := momentData0150
  roots := ![1496869297423143356796,7122385167839149217,4501791996476929324352,569978841263444779221,41518813523207229468]
  phase_lower := by decide +kernel
  phase_upper := by decide +kernel
  accepted := by decide +kernel

def leaf0520 : Leaf 80 where
  rectangle := ⟨(89/400),(9/40),(19/25),(307/400)⟩
  data := momentData0150
  roots := ![1794381656779006849229,7127230941783863771,4501791996476929324352,569978841263444779221,41518813523207229468]
  phase_lower := by decide +kernel
  phase_upper := by decide +kernel
  accepted := by decide +kernel

def leaf0521 : Leaf 80 where
  rectangle := ⟨(11/50),(89/400),(307/400),(31/40)⟩
  data := momentData0151
  roots := ![1485003824806929312490,7116389884656225514,4490254238393071488236,576450102243201887690,41558727759723051709]
  phase_lower := by decide +kernel
  phase_upper := by decide +kernel
  accepted := by decide +kernel

def leaf0522 : Leaf 80 where
  rectangle := ⟨(11/50),(89/400),(19/25),(307/400)⟩
  data := momentData0151
  roots := ![1781400423524490587311,7124299187667891844,4490254238393071488236,576450102243201887690,41558727759723051709]
  phase_lower := by decide +kernel
  phase_upper := by decide +kernel
  accepted := by decide +kernel

def leaf0523 : Leaf 80 where
  rectangle := ⟨(43/200),(11/50),(161/200),(41/50)⟩
  data := momentData0153
  roots := ![3079036582645144453469,12709831563165766283,988212629424081753081,1133167289920923874887,54027656256123470474]
  phase_lower := by decide +kernel
  phase_upper := by decide +kernel
  accepted := by decide +kernel

def leaf0524 : Leaf 80 where
  rectangle := ⟨(43/200),(11/50),(79/100),(161/200)⟩
  data := momentData0153
  roots := ![3778010112105572822943,12789333652252058360,988212629424081753081,1133167289920923874887,54027656256123470474]
  phase_lower := by decide +kernel
  phase_upper := by decide +kernel
  accepted := by decide +kernel

def leaf0525 : Leaf 80 where
  rectangle := ⟨(21/100),(43/200),(161/200),(41/50)⟩
  data := momentData0153
  roots := ![3597604580250994525325,31366005946587128427,988217091774229767636,1133167133996514599136,54027656149956864046]
  phase_lower := by decide +kernel
  phase_upper := by decide +kernel
  accepted := by decide +kernel

def leaf0526 : Leaf 80 where
  rectangle := ⟨(21/100),(43/200),(79/100),(161/200)⟩
  data := momentData0153
  roots := ![3609875512138352659984,31436630766033044482,988217091774229767636,1133167133996514599136,54027656149956864046]
  phase_lower := by decide +kernel
  phase_upper := by decide +kernel
  accepted := by decide +kernel

def leaf0527 : Leaf 80 where
  rectangle := ⟨(87/400),(11/50),(31/40),(79/100)⟩
  data := momentData0154
  roots := ![2708657784214434827402,6823730933288008335,2896526766847311848735,841356871075038477540,48566092092756613619]
  phase_lower := by decide +kernel
  phase_upper := by decide +kernel
  accepted := by decide +kernel

def leaf0528 : Leaf 80 where
  rectangle := ⟨(43/200),(87/400),(31/40),(79/100)⟩
  data := momentData0154
  roots := ![2722249799082502126852,16638925424366603326,2896520561983402622584,841356914917272673199,48566092112278092476]
  phase_lower := by decide +kernel
  phase_upper := by decide +kernel
  accepted := by decide +kernel

def leaf0529 : Leaf 80 where
  rectangle := ⟨(87/400),(11/50),(307/400),(31/40)⟩
  data := momentData0151
  roots := ![1692227974980512219605,17048454743525604112,4490241966414165304479,576450234107462624294,41558727832756595022]
  phase_lower := by decide +kernel
  phase_upper := by decide +kernel
  accepted := by decide +kernel

def leaf0530 : Leaf 80 where
  rectangle := ⟨(87/400),(11/50),(19/25),(307/400)⟩
  data := momentData0151
  roots := ![1638828020325272322341,17018050196415646617,4490241966414165304479,576450234107462624294,41558727832756595022]
  phase_lower := by decide +kernel
  phase_upper := by decide +kernel
  accepted := by decide +kernel

def leaf0531 : Leaf 80 where
  rectangle := ⟨(43/200),(87/400),(307/400),(31/40)⟩
  data := momentData0151
  roots := ![1912279528196740071670,27193593327811414955,4490230102511903383191,576450359987545307257,41558727901668436027]
  phase_lower := by decide +kernel
  phase_upper := by decide +kernel
  accepted := by decide +kernel

def leaf0532 : Leaf 80 where
  rectangle := ⟨(43/200),(87/400),(19/25),(307/400)⟩
  data := momentData0151
  roots := ![1545238394296340809174,27156186268443316041,4490230102511903383191,576450359987545307257,41558727901668436027]
  phase_lower := by decide +kernel
  phase_upper := by decide +kernel
  accepted := by decide +kernel

def leaf0533 : Leaf 80 where
  rectangle := ⟨(21/100),(43/200),(31/40),(313/400)⟩
  data := momentData0154
  roots := ![1876853496593414573568,36744833308651118533,2896527502356898723248,841357137621838759621,48566092224130514359]
  phase_lower := by decide +kernel
  phase_upper := by decide +kernel
  accepted := by decide +kernel

def leaf0534 : Leaf 80 where
  rectangle := ⟨(21/100),(43/200),(313/400),(79/100)⟩
  data := momentData0154
  roots := ![2299554792941220902793,36766102001923537380,2896527502356898723248,841357137621838759621,48566092224130514359]
  phase_lower := by decide +kernel
  phase_upper := by decide +kernel
  accepted := by decide +kernel

def leaf0535 : Leaf 80 where
  rectangle := ⟨(17/80),(43/200),(307/400),(31/40)⟩
  data := momentData0156
  roots := ![1462271693445392143229,15659383507085230943,4878730071692845250923,502394152980003970269,39418417535852538309]
  phase_lower := by decide +kernel
  phase_upper := by decide +kernel
  accepted := by decide +kernel

def leaf0536 : Leaf 80 where
  rectangle := ⟨(17/80),(43/200),(19/25),(611/800)⟩
  data := momentData0156
  roots := ![1380044432261229028287,53065359790338494030,4878730071692845250923,502394152980003970269,39418417535852538309]
  phase_lower := by decide +kernel
  phase_upper := by decide +kernel
  accepted := by decide +kernel

def leaf0537 : Leaf 80 where
  rectangle := ⟨(17/80),(43/200),(611/800),(307/400)⟩
  data := momentData0156
  roots := ![990243370039165913275,31786783622988932442,4878730071692845250923,502394152980003970269,39418417535852538309]
  phase_lower := by decide +kernel
  phase_upper := by decide +kernel
  accepted := by decide +kernel

def leaf0538 : Leaf 80 where
  rectangle := ⟨(21/100),(17/80),(307/400),(31/40)⟩
  data := momentData0157
  roots := ![1457849873832786837436,15252799657819742047,4896619851343304687068,499265879882557114311,39330456902265318342]
  phase_lower := by decide +kernel
  phase_upper := by decide +kernel
  accepted := by decide +kernel

def leaf0539 : Leaf 80 where
  rectangle := ⟨(21/100),(17/80),(19/25),(611/800)⟩
  data := momentData0156
  roots := ![1231339988956903994014,56910441906880331342,4878717937367193340128,502394286969746776401,39418417597856054551]
  phase_lower := by decide +kernel
  phase_upper := by decide +kernel
  accepted := by decide +kernel

def leaf0540 : Leaf 80 where
  rectangle := ⟨(21/100),(17/80),(611/800),(307/400)⟩
  data := momentData0156
  roots := ![872333533597962595466,35752388697535373722,4878717937367193340128,502394286969746776401,39418417597856054551]
  phase_lower := by decide +kernel
  phase_upper := by decide +kernel
  accepted := by decide +kernel

def leaf0541 : Leaf 80 where
  rectangle := ⟨(1/5),(21/100),(17/20),(22/25)⟩
  data := momentData0159
  roots := ![5749836537912315968911,22808421916414554069,155860636687191751,1274786808033986225325,57244455703005761004]
  phase_lower := by decide +kernel
  phase_upper := by decide +kernel
  accepted := by decide +kernel

def leaf0542 : Leaf 80 where
  rectangle := ⟨(1/5),(21/100),(41/50),(17/20)⟩
  data := momentData0159
  roots := ![7425872991399953413190,68044041665794659979,155860636687191751,1274786808033986225325,57244455703005761004]
  phase_lower := by decide +kernel
  phase_upper := by decide +kernel
  accepted := by decide +kernel

def leaf0543 : Leaf 80 where
  rectangle := ⟨(19/100),(1/5),(17/20),(22/25)⟩
  data := momentData0160
  roots := ![5616281360836345454554,45636455666255919722,136925549207869201,1262723799212901900730,56160688507205070424]
  phase_lower := by decide +kernel
  phase_upper := by decide +kernel
  accepted := by decide +kernel

def leaf0544 : Leaf 80 where
  rectangle := ⟨(19/100),(1/5),(41/50),(17/20)⟩
  data := momentData0158
  roots := ![6520095735345054714056,46937667341044954583,133767099640566776,1271190859248157254049,56167647487374210661]
  phase_lower := by decide +kernel
  phase_upper := by decide +kernel
  accepted := by decide +kernel

def leaf0545 : Leaf 80 where
  rectangle := ⟨(41/200),(21/100),(161/200),(41/50)⟩
  data := momentData0162
  roots := ![3070164820215811935270,19913297762974471679,796410918836287434515,1160032199226857640364,54324044688796723535]
  phase_lower := by decide +kernel
  phase_upper := by decide +kernel
  accepted := by decide +kernel

def leaf0546 : Leaf 80 where
  rectangle := ⟨(41/200),(21/100),(79/100),(161/200)⟩
  data := momentData0162
  roots := ![3780076042735243413907,75105120817166246746,796410918836287434515,1160032199226857640364,54324044688796723535]
  phase_lower := by decide +kernel
  phase_upper := by decide +kernel
  accepted := by decide +kernel

def leaf0547 : Leaf 80 where
  rectangle := ⟨(1/5),(41/200),(161/200),(41/50)⟩
  data := momentData0163
  roots := ![3050734283549754121867,18866938155317521681,890698051974389609974,1146562601986987144058,54096240321159403897]
  phase_lower := by decide +kernel
  phase_upper := by decide +kernel
  accepted := by decide +kernel

def leaf0548 : Leaf 80 where
  rectangle := ⟨(1/5),(41/200),(79/100),(161/200)⟩
  data := momentData0163
  roots := ![3755844478286553145583,70765547165731667696,890698051974389609974,1146562601986987144058,54096240321159403897]
  phase_lower := by decide +kernel
  phase_upper := by decide +kernel
  accepted := by decide +kernel

def leaf0549 : Leaf 80 where
  rectangle := ⟨(83/400),(21/100),(313/400),(79/100)⟩
  data := momentData0165
  roots := ![1498385572297344112457,7163020883425918482,3285548572183216540919,782363495586444582567,47133669735484204957]
  phase_lower := by decide +kernel
  phase_upper := by decide +kernel
  accepted := by decide +kernel

def leaf0550 : Leaf 80 where
  rectangle := ⟨(83/400),(21/100),(31/40),(313/400)⟩
  data := momentData0165
  roots := ![1802633256816416113539,17335171005038478610,3285548572183216540919,782363495586444582567,47133669735484204957]
  phase_lower := by decide +kernel
  phase_upper := by decide +kernel
  accepted := by decide +kernel

def leaf0551 : Leaf 80 where
  rectangle := ⟨(41/200),(83/400),(313/400),(79/100)⟩
  data := momentData0166
  roots := ![1467579384650947142713,11660241253260767089,3829425663189093814562,686407732362539473942,44661796799098898153]
  phase_lower := by decide +kernel
  phase_upper := by decide +kernel
  accepted := by decide +kernel

def leaf0552 : Leaf 80 where
  rectangle := ⟨(41/200),(83/400),(31/40),(313/400)⟩
  data := momentData0166
  roots := ![1765993383049586091980,42423280334953979143,3829425663189093814562,686407732362539473942,44661796799098898153]
  phase_lower := by decide +kernel
  phase_upper := by decide +kernel
  accepted := by decide +kernel

def leaf0553 : Leaf 80 where
  rectangle := ⟨(83/400),(21/100),(307/400),(31/40)⟩
  data := momentData0167
  roots := ![1457418126599308719924,14554111244571821465,4863091905424010690598,505539368815469008042,39516044962462598983]
  phase_lower := by decide +kernel
  phase_upper := by decide +kernel
  accepted := by decide +kernel

def leaf0554 : Leaf 80 where
  rectangle := ⟨(167/800),(21/100),(19/25),(611/800)⟩
  data := momentData0167
  roots := ![1295762315464528470285,45030198725210578954,4863087350575568854879,505539262683486312420,39516044909557943937]
  phase_lower := by decide +kernel
  phase_upper := by decide +kernel
  accepted := by decide +kernel

def leaf0555 : Leaf 80 where
  rectangle := ⟨(167/800),(21/100),(611/800),(307/400)⟩
  data := momentData0167
  roots := ![905143290232304185573,25641167275465728605,4863087350575568854879,505539262683486312420,39516044909557943937]
  phase_lower := by decide +kernel
  phase_upper := by decide +kernel
  accepted := by decide +kernel

def leaf0556 : Leaf 80 where
  rectangle := ⟨(83/400),(167/800),(19/25),(611/800)⟩
  data := momentData0167
  roots := ![1224522138680538982337,46957645992323835358,4863081884039286408276,505539325011908355947,39516044939454792927]
  phase_lower := by decide +kernel
  phase_upper := by decide +kernel
  accepted := by decide +kernel

def leaf0557 : Leaf 80 where
  rectangle := ⟨(83/400),(167/800),(611/800),(307/400)⟩
  data := momentData0167
  roots := ![835510622478021460500,27627375793588296484,4863081884039286408276,505539325011908355947,39516044939454792927]
  phase_lower := by decide +kernel
  phase_upper := by decide +kernel
  accepted := by decide +kernel

def leaf0558 : Leaf 80 where
  rectangle := ⟨(41/200),(83/400),(307/400),(31/40)⟩
  data := momentData0168
  roots := ![1453472392314620332681,13704746594126900383,4920531608781885985919,494716875049840782055,39195800558702211620]
  phase_lower := by decide +kernel
  phase_upper := by decide +kernel
  accepted := by decide +kernel

def leaf0559 : Leaf 80 where
  rectangle := ⟨(33/160),(83/400),(19/25),(611/800)⟩
  data := momentData0167
  roots := ![1153704464178348114317,48861895108891388373,4863076514398045122606,505539385850266547715,39516044968460535842]
  phase_lower := by decide +kernel
  phase_upper := by decide +kernel
  accepted := by decide +kernel

def leaf0560 : Leaf 80 where
  rectangle := ⟨(33/160),(83/400),(611/800),(307/400)⟩
  data := momentData0167
  roots := ![771596908578114871134,29589684014780675433,4863076514398045122606,505539385850266547715,39516044968460535842]
  phase_lower := by decide +kernel
  phase_upper := by decide +kernel
  accepted := by decide +kernel

def leaf0561 : Leaf 80 where
  rectangle := ⟨(41/200),(33/160),(19/25),(611/800)⟩
  data := momentData0167
  roots := ![1083309291957955866227,50743086516965112163,4863071240498476092073,505539445225436434047,39516044996596542099]
  phase_lower := by decide +kernel
  phase_upper := by decide +kernel
  accepted := by decide +kernel

def leaf0562 : Leaf 80 where
  rectangle := ⟨(41/200),(33/160),(611/800),(307/400)⟩
  data := momentData0167
  roots := ![743635579988182652680,31528236601417846678,4863071240498476092073,505539445225436434047,39516044996596542099]
  phase_lower := by decide +kernel
  phase_upper := by decide +kernel
  accepted := by decide +kernel

def leaf0563 : Leaf 80 where
  rectangle := ⟨(81/400),(41/200),(31/40),(313/400)⟩
  data := momentData0170
  roots := ![1754754449959684819209,82009275138584648928,3804961954413953764212,684287192157241184063,44398134003943542796]
  phase_lower := by decide +kernel
  phase_upper := by decide +kernel
  accepted := by decide +kernel

def leaf0564 : Leaf 80 where
  rectangle := ⟨(81/400),(41/200),(313/400),(79/100)⟩
  data := momentData0170
  roots := ![1455359427841372390008,18818832410370926898,3804961954413953764212,684287192157241184063,44398134003943542796]
  phase_lower := by decide +kernel
  phase_upper := by decide +kernel
  accepted := by decide +kernel

def leaf0565 : Leaf 80 where
  rectangle := ⟨(1/5),(81/400),(313/400),(79/100)⟩
  data := momentData0171
  roots := ![1468416326642412137832,17500790192918784904,3403950815568277090549,753530250939470524882,46128976522304222248]
  phase_lower := by decide +kernel
  phase_upper := by decide +kernel
  accepted := by decide +kernel

def leaf0566 : Leaf 80 where
  rectangle := ⟨(1/5),(81/400),(31/40),(313/400)⟩
  data := momentData0171
  roots := ![1771400320858595558100,74933972875144499033,3403950815568277090549,753530250939470524882,46128976522304222248]
  phase_lower := by decide +kernel
  phase_upper := by decide +kernel
  accepted := by decide +kernel

def leaf0567 : Leaf 80 where
  rectangle := ⟨(81/400),(41/200),(307/400),(31/40)⟩
  data := momentData0172
  roots := ![1442305703975569632864,31101486181512910133,4775321163570684618429,503845361238499909613,39170774127811100558]
  phase_lower := by decide +kernel
  phase_upper := by decide +kernel
  accepted := by decide +kernel

def leaf0568 : Leaf 80 where
  rectangle := ⟨(163/800),(41/200),(19/25),(611/800)⟩
  data := momentData0172
  roots := ![1290495562116688937052,121663849828171296740,4775319674790888174689,503845260280197271809,39170774072797668084]
  phase_lower := by decide +kernel
  phase_upper := by decide +kernel
  accepted := by decide +kernel

def leaf0569 : Leaf 80 where
  rectangle := ⟨(163/800),(41/200),(611/800),(307/400)⟩
  data := momentData0172
  roots := ![902296515346330100222,68177392972035758482,4775319674790888174689,503845260280197271809,39170774072797668084]
  phase_lower := by decide +kernel
  phase_upper := by decide +kernel
  accepted := by decide +kernel

def leaf0570 : Leaf 80 where
  rectangle := ⟨(81/400),(163/800),(19/25),(307/400)⟩
  data := momentData0172
  roots := ![1585820534218323823970,136525643215053175045,4775313146537681719148,503845332838854625642,39170774114296475116]
  phase_lower := by decide +kernel
  phase_upper := by decide +kernel
  accepted := by decide +kernel

def leaf0571 : Leaf 80 where
  rectangle := ⟨(1/5),(81/400),(307/400),(31/40)⟩
  data := momentData0172
  roots := ![1605874980135751452423,34227985739137949436,4775308171687341389716,503845499702850590465,39170774206241907663]
  phase_lower := by decide +kernel
  phase_upper := by decide +kernel
  accepted := by decide +kernel

def leaf0572 : Leaf 80 where
  rectangle := ⟨(1/5),(81/400),(19/25),(611/800)⟩
  data := momentData0172
  roots := ![1204850126340793036977,127976585465217938065,4775308171687341389716,503845499702850590465,39170774206241907663]
  phase_lower := by decide +kernel
  phase_upper := by decide +kernel
  accepted := by decide +kernel

def leaf0573 : Leaf 80 where
  rectangle := ⟨(1/5),(81/400),(611/800),(307/400)⟩
  data := momentData0172
  roots := ![839253429324254635171,74646427146594504212,4775308171687341389716,503845499702850590465,39170774206241907663]
  phase_lower := by decide +kernel
  phase_upper := by decide +kernel
  accepted := by decide +kernel

def leaf0574 : Leaf 80 where
  rectangle := ⟨(39/200),(1/5),(161/200),(41/50)⟩
  data := momentData0174
  roots := ![3022025586311832497814,20412212893279550414,1053371801936099349619,1121684858250497953334,53699776018172803672]
  phase_lower := by decide +kernel
  phase_upper := by decide +kernel
  accepted := by decide +kernel

def leaf0575 : Leaf 80 where
  rectangle := ⟨(39/200),(1/5),(79/100),(161/200)⟩
  data := momentData0174
  roots := ![3721691459219075696741,82500332518764302340,1053371801936099349619,1121684858250497953334,53699776018172803672]
  phase_lower := by decide +kernel
  phase_upper := by decide +kernel
  accepted := by decide +kernel

end Erdos513.Certificates.ArithmeticA5Data
