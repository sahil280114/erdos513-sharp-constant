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

def leaf0384 : Leaf 80 where
  rectangle := ⟨(1671/6400),(6697/25600),(18/25),(577/800)⟩
  data := momentData0002
  roots := ![1658055624832684390483,-1621680696189710810,144429011062410397,693743693149176638776,48374789656802447720]
  phase_lower := by decide +kernel
  phase_upper := by decide +kernel
  accepted := by decide +kernel

def leaf0385 : Leaf 80 where
  rectangle := ⟨(829/3200),(1671/6400),(29/40),(73/100)⟩
  data := momentData0002
  roots := ![1854367230783247009203,-866833306096668059,151392772921483474,693743897722292987441,48374789801249068698]
  phase_lower := by decide +kernel
  phase_upper := by decide +kernel
  accepted := by decide +kernel

def leaf0386 : Leaf 80 where
  rectangle := ⟨(3329/12800),(1671/6400),(289/400),(29/40)⟩
  data := momentData0002
  roots := ![1649446742171903806910,-1284155082937734027,141876503426936703,693743757478993267361,48374789702878528399]
  phase_lower := by decide +kernel
  phase_upper := by decide +kernel
  accepted := by decide +kernel

def leaf0387 : Leaf 80 where
  rectangle := ⟨(6671/25600),(1671/6400),(577/800),(289/400)⟩
  data := momentData0002
  roots := ![1548172277469979374676,-1491766700869947986,137176118252394341,693743686531038280703,48374789652967818309]
  phase_lower := by decide +kernel
  phase_upper := by decide +kernel
  accepted := by decide +kernel

def leaf0388 : Leaf 80 where
  rectangle := ⟨(6671/25600),(1671/6400),(18/25),(577/800)⟩
  data := momentData0002
  roots := ![1623225634842951305027,-1477514841538916169,138188313234750411,693743686531038280703,48374789652967818309]
  phase_lower := by decide +kernel
  phase_upper := by decide +kernel
  accepted := by decide +kernel

def leaf0389 : Leaf 80 where
  rectangle := ⟨(3329/12800),(6671/25600),(577/800),(289/400)⟩
  data := momentData0002
  roots := ![1513693734527122165607,-1346865711213821698,131053510759214366,693743679963144501075,48374789649169350619]
  phase_lower := by decide +kernel
  phase_upper := by decide +kernel
  accepted := by decide +kernel

def leaf0390 : Leaf 80 where
  rectangle := ⟨(3329/12800),(6671/25600),(18/25),(577/800)⟩
  data := momentData0002
  roots := ![1588463173321074894472,-1333910322842470969,131983866452975525,693743679963144501075,48374789649169350619]
  phase_lower := by decide +kernel
  phase_upper := by decide +kernel
  accepted := by decide +kernel

def leaf0391 : Leaf 80 where
  rectangle := ⟨(829/3200),(3329/12800),(289/400),(29/40)⟩
  data := momentData0002
  roots := ![1581022605164612390848,-994773890675496195,129674181281652582,693743743292514323386,48374789694351484567]
  phase_lower := by decide +kernel
  phase_upper := by decide +kernel
  accepted := by decide +kernel

def leaf0392 : Leaf 80 where
  rectangle := ⟨(1329/5120),(3329/12800),(577/800),(289/400)⟩
  data := momentData0002
  roots := ![1479282166942200438634,-1202530013623227179,124966535920079006,693743673445208426486,48374789645406769751]
  phase_lower := by decide +kernel
  phase_upper := by decide +kernel
  accepted := by decide +kernel

def leaf0393 : Leaf 80 where
  rectangle := ⟨(1329/5120),(3329/12800),(18/25),(577/800)⟩
  data := momentData0002
  roots := ![1553768240267055158818,-1190866045138619615,125815530061590074,693743673445208426486,48374789645406769751]
  phase_lower := by decide +kernel
  phase_upper := by decide +kernel
  accepted := by decide +kernel

def leaf0394 : Leaf 80 where
  rectangle := ⟨(829/3200),(1329/5120),(577/800),(289/400)⟩
  data := momentData0002
  roots := ![1444937574715214193759,-1058758503277652537,118915055215714078,693743666976944280483,48374789641679825797]
  phase_lower := by decide +kernel
  phase_upper := by decide +kernel
  accepted := by decide +kernel

def leaf0395 : Leaf 80 where
  rectangle := ⟨(829/3200),(1329/5120),(18/25),(577/800)⟩
  data := momentData0002
  roots := ![1519140835680892098063,-1048380913465606514,119683163678502178,693743666976944280483,48374789641679825797]
  phase_lower := by decide +kernel
  phase_upper := by decide +kernel
  accepted := by decide +kernel

def leaf0396 : Leaf 80 where
  rectangle := ⟨(51/200),(829/3200),(73/100),(37/50)⟩
  data := momentData0002
  roots := ![2142496436467261075295,5371620235729189820,148618226981446524,693744130663973273879,48374789964204267715]
  phase_lower := by decide +kernel
  phase_upper := by decide +kernel
  accepted := by decide +kernel

def leaf0397 : Leaf 80 where
  rectangle := ⟨(329/1280),(829/3200),(29/40),(73/100)⟩
  data := momentData0002
  roots := ![1719646787747768284663,-289840835540593298,127298833732843913,693743865222435141842,48374789780563314636]
  phase_lower := by decide +kernel
  phase_upper := by decide +kernel
  accepted := by decide +kernel

def leaf0398 : Leaf 80 where
  rectangle := ⟨(3303/12800),(829/3200),(289/400),(29/40)⟩
  data := momentData0002
  roots := ![1512863955074781456645,-707657157760573165,117613522693872960,693743729317579484517,48374789685981945397]
  phase_lower := by decide +kernel
  phase_upper := by decide +kernel
  accepted := by decide +kernel

def leaf0399 : Leaf 80 where
  rectangle := ⟨(6619/25600),(829/3200),(577/800),(289/400)⟩
  data := momentData0002
  roots := ![1410659957846163430979,-915550075356585882,112898930396610280,693743660558067387053,48374789637988231362]
  phase_lower := by decide +kernel
  phase_upper := by decide +kernel
  accepted := by decide +kernel

def leaf0400 : Leaf 80 where
  rectangle := ⟨(6619/25600),(829/3200),(18/25),(577/800)⟩
  data := momentData0002
  roots := ![1484580959562585712209,-906453832861676072,113586627195023745,693743660558067387053,48374789637988231362]
  phase_lower := by decide +kernel
  phase_upper := by decide +kernel
  accepted := by decide +kernel

def leaf0401 : Leaf 80 where
  rectangle := ⟨(3303/12800),(6619/25600),(577/800),(289/400)⟩
  data := momentData0002
  roots := ![1376449316335048150298,-772903625039515322,106918023483023187,693743654188294167134,48374789634331699052]
  phase_lower := by decide +kernel
  phase_upper := by decide +kernel
  accepted := by decide +kernel

def leaf0402 : Leaf 80 where
  rectangle := ⟨(3303/12800),(6619/25600),(18/25),(577/800)⟩
  data := momentData0002
  roots := ![1450088611912136001255,-765083708365072697,107525780775870464,693743654188294167134,48374789634331699052]
  phase_lower := by decide +kernel
  phase_upper := by decide +kernel
  accepted := by decide +kernel

def leaf0403 : Leaf 80 where
  rectangle := ⟨(329/1280),(3303/12800),(289/400),(29/40)⟩
  data := momentData0002
  roots := ![1444970791902411004301,-422795989547377914,105760253709719495,693743715551815256886,48374789677767561752]
  phase_lower := by decide +kernel
  phase_upper := by decide +kernel
  accepted := by decide +kernel

def leaf0404 : Leaf 80 where
  rectangle := ⟨(6593/25600),(3303/12800),(577/800),(289/400)⟩
  data := momentData0002
  roots := ![1342305650181868351714,-630818047505928965,100972196764973255,693743647867342130775,48374789630709991454]
  phase_lower := by decide +kernel
  phase_upper := by decide +kernel
  accepted := by decide +kernel

def leaf0405 : Leaf 80 where
  rectangle := ⟨(6593/25600),(3303/12800),(18/25),(577/800)⟩
  data := momentData0002
  roots := ![1415663792729542965202,-624269445014040793,101500484859161816,693743647867342130775,48374789630709991454]
  phase_lower := by decide +kernel
  phase_upper := by decide +kernel
  accepted := by decide +kernel

def leaf0406 : Leaf 80 where
  rectangle := ⟨(329/1280),(6593/25600),(577/800),(289/400)⟩
  data := momentData0002
  roots := ![1308228959386624035226,-489292237935314921,95094930274081994,693743641594929882366,48374789627122833669]
  phase_lower := by decide +kernel
  phase_upper := by decide +kernel
  accepted := by decide +kernel

def leaf0407 : Leaf 80 where
  rectangle := ⟨(329/1280),(6593/25600),(18/25),(577/800)⟩
  data := momentData0002
  roots := ![1381306502014806604050,-484009947846824769,95544353509069519,693743641594929882366,48374789627122833669]
  phase_lower := by decide +kernel
  phase_upper := by decide +kernel
  accepted := by decide +kernel

def leaf0408 : Leaf 80 where
  rectangle := ⟨(51/200),(329/1280),(29/40),(73/100)⟩
  data := momentData0002
  roots := ![1585968915922298011167,2699781815377430716,104461918944643025,693743833660716370974,48374789760615914439]
  phase_lower := by decide +kernel
  phase_upper := by decide +kernel
  accepted := by decide +kernel

def leaf0409 : Leaf 80 where
  rectangle := ⟨(3277/12800),(329/1280),(289/400),(29/40)⟩
  data := momentData0002
  roots := ![1377343115647501033814,-140181491390323423,94190815061272694,693743701992866034154,48374789669706046971]
  phase_lower := by decide +kernel
  phase_upper := by decide +kernel
  accepted := by decide +kernel

def leaf0410 : Leaf 80 where
  rectangle := ⟨(6567/25600),(329/1280),(577/800),(289/400)⟩
  data := momentData0002
  roots := ![1274219243949315200835,-348325091507161299,89272129798225871,693743635370777117152,48374789623569963293]
  phase_lower := by decide +kernel
  phase_upper := by decide +kernel
  accepted := by decide +kernel

def leaf0411 : Leaf 80 where
  rectangle := ⟨(6567/25600),(329/1280),(18/25),(577/800)⟩
  data := momentData0002
  roots := ![1347016739767926917798,-344304121901669029,89643234254903294,693743635370777117152,48374789623569963293]
  phase_lower := by decide +kernel
  phase_upper := by decide +kernel
  accepted := by decide +kernel

def leaf0412 : Leaf 80 where
  rectangle := ⟨(3277/12800),(6567/25600),(577/800),(289/400)⟩
  data := momentData0002
  roots := ![1240276503869941848540,-207915503400956207,83483682538340313,693743629194604612518,48374789620051105428]
  phase_lower := by decide +kernel
  phase_upper := by decide +kernel
  accepted := by decide +kernel

def leaf0413 : Leaf 80 where
  rectangle := ⟨(3277/12800),(6567/25600),(18/25),(577/800)⟩
  data := momentData0002
  roots := ![1312794505988903906446,-205150872216817980,83776931714632555,693743629194604612518,48374789620051105428]
  phase_lower := by decide +kernel
  phase_upper := by decide +kernel
  accepted := by decide +kernel

def leaf0414 : Leaf 80 where
  rectangle := ⟨(51/200),(3277/12800),(289/400),(29/40)⟩
  data := momentData0002
  roots := ![1309980926310051545187,1361160693653101849,82757252316591875,693743688638394028688,48374789661795101899]
  phase_lower := by decide +kernel
  phase_upper := by decide +kernel
  accepted := by decide +kernel

def leaf0415 : Leaf 80 where
  rectangle := ⟨(6541/25600),(3277/12800),(577/800),(289/400)⟩
  data := momentData0002
  roots := ![1206400739148503978342,-68062368796187754,77729453111266798,693743623066134233220,48374789616566010164]
  phase_lower := by decide +kernel
  phase_upper := by decide +kernel
  accepted := by decide +kernel

def leaf0416 : Leaf 80 where
  rectangle := ⟨(6541/25600),(3277/12800),(18/25),(577/800)⟩
  data := momentData0002
  roots := ![1278639800677737569994,-66549103830516029,77945308672796845,693743623066134233220,48374789616566010164]
  phase_lower := by decide +kernel
  phase_upper := by decide +kernel
  accepted := by decide +kernel

def leaf0417 : Leaf 80 where
  rectangle := ⟨(51/200),(6541/25600),(577/800),(289/400)⟩
  data := momentData0002
  roots := ![1172591949785001590242,691627303241194139,72009306401139167,693743616985088926155,48374789613114415099]
  phase_lower := by decide +kernel
  phase_upper := by decide +kernel
  accepted := by decide +kernel

def leaf0418 : Leaf 80 where
  rectangle := ⟨(51/200),(6541/25600),(18/25),(577/800)⟩
  data := momentData0002
  roots := ![1244552623834427908443,694218267460724002,72148228184856988,693743616985088926155,48374789613114415099]
  phase_lower := by decide +kernel
  phase_upper := by decide +kernel
  accepted := by decide +kernel

def leaf0419 : Leaf 80 where
  rectangle := ⟨(803/3200),(51/200),(3/4),(19/25)⟩
  data := momentData0002
  roots := ![2604394967847535034005,24973396913937546162,115754524190969198,693744052007548652458,48374789910911924660]
  phase_lower := by decide +kernel
  phase_upper := by decide +kernel
  accepted := by decide +kernel

def leaf0420 : Leaf 80 where
  rectangle := ⟨(803/3200),(51/200),(37/50),(3/4)⟩
  data := momentData0002
  roots := ![2117598158137213028540,24930477660465113015,114455904250478360,693744052007548652458,48374789910911924660]
  phase_lower := by decide +kernel
  phase_upper := by decide +kernel
  accepted := by decide +kernel

def leaf0421 : Leaf 80 where
  rectangle := ⟨(79/320),(803/3200),(3/4),(19/25)⟩
  data := momentData0002
  roots := ![2695978863021590654201,46625086484602011229,176824977674104642,693743977718954076455,48374789861288084444]
  phase_lower := by decide +kernel
  phase_upper := by decide +kernel
  accepted := by decide +kernel

def leaf0422 : Leaf 80 where
  rectangle := ⟨(79/320),(803/3200),(37/50),(3/4)⟩
  data := momentData0002
  roots := ![2190843678149515380110,46573801076454578626,176995392905489016,693743977718954076455,48374789861288084444]
  phase_lower := by decide +kernel
  phase_upper := by decide +kernel
  accepted := by decide +kernel

def leaf0423 : Leaf 80 where
  rectangle := ⟨(803/3200),(51/200),(73/100),(37/50)⟩
  data := momentData0002
  roots := ![1883539226410325705763,24869916686846183484,112863955295046829,693744052007548652458,48374789910911924660]
  phase_lower := by decide +kernel
  phase_upper := by decide +kernel
  accepted := by decide +kernel

def leaf0424 : Leaf 80 where
  rectangle := ⟨(1619/6400),(51/200),(29/40),(73/100)⟩
  data := momentData0002
  roots := ![1453333615306836188711,12327848407948541994,82728996835668717,693743803016769745285,48374789741385775851]
  phase_lower := by decide +kernel
  phase_upper := by decide +kernel
  accepted := by decide +kernel

def leaf0425 : Leaf 80 where
  rectangle := ⟨(3251/12800),(51/200),(289/400),(29/40)⟩
  data := momentData0002
  roots := ![1242884223890062538417,6123320064431068844,71458497462075246,693743675486079199249,48374789654032489858]
  phase_lower := by decide +kernel
  phase_upper := by decide +kernel
  accepted := by decide +kernel

def leaf0426 : Leaf 80 where
  rectangle := ⟨(1303/5120),(51/200),(577/800),(289/400)⟩
  data := momentData0002
  roots := ![1138850135779434684237,3040211685486524728,66323107559383637,693743610951192719493,48374789609696070324]
  phase_lower := by decide +kernel
  phase_upper := by decide +kernel
  accepted := by decide +kernel

def leaf0427 : Leaf 80 where
  rectangle := ⟨(1303/5120),(51/200),(18/25),(577/800)⟩
  data := momentData0002
  roots := ![1210532975458974921792,3038555589104100555,66385553577195094,693743610951192719493,48374789609696070324]
  phase_lower := by decide +kernel
  phase_upper := by decide +kernel
  accepted := by decide +kernel

def leaf0428 : Leaf 80 where
  rectangle := ⟨(3251/12800),(1303/5120),(577/800),(289/400)⟩
  data := momentData0002
  roots := ![1105175297131803260330,5784954562563833061,60676893803571050,693743604964170717446,48374789606310713435]
  phase_lower := by decide +kernel
  phase_upper := by decide +kernel
  accepted := by decide +kernel

def leaf0429 : Leaf 80 where
  rectangle := ⟨(3251/12800),(1303/5120),(18/25),(577/800)⟩
  data := momentData0002
  roots := ![1176580855551378610043,5782916462372652410,60668746082859511,693743604964170717446,48374789606310713435]
  phase_lower := by decide +kernel
  phase_upper := by decide +kernel
  accepted := by decide +kernel

def leaf0430 : Leaf 80 where
  rectangle := ⟨(1619/6400),(3251/12800),(289/400),(29/40)⟩
  data := momentData0002
  roots := ![1176053008387534013506,11606519615345472790,63255272308941454,693743662533619183911,48374789646415974168]
  phase_lower := by decide +kernel
  phase_upper := by decide +kernel
  accepted := by decide +kernel

def leaf0431 : Leaf 80 where
  rectangle := ⟨(6489/25600),(3251/12800),(577/800),(289/400)⟩
  data := momentData0002
  roots := ![1071567433842107318521,8543759637559678051,56422038495486716,693743599023749101141,48374789602958082030]
  phase_lower := by decide +kernel
  phase_upper := by decide +kernel
  accepted := by decide +kernel

def leaf0432 : Leaf 80 where
  rectangle := ⟨(6489/25600),(3251/12800),(18/25),(577/800)⟩
  data := momentData0002
  roots := ![1142696264111638973193,8541602835846906240,56398075936916202,693743599023749101141,48374789602958082030]
  phase_lower := by decide +kernel
  phase_upper := by decide +kernel
  accepted := by decide +kernel

def leaf0433 : Leaf 80 where
  rectangle := ⟨(1619/6400),(6489/25600),(577/800),(289/400)⟩
  data := momentData0002
  roots := ![1038026545910346858807,11298141845549333647,54886699103296686,693743593129655123395,48374789599637938694]
  phase_lower := by decide +kernel
  phase_upper := by decide +kernel
  accepted := by decide +kernel

def leaf0434 : Leaf 80 where
  rectangle := ⟨(1619/6400),(6489/25600),(18/25),(577/800)⟩
  data := momentData0002
  roots := ![1108879201139756011244,11295934005945272923,54846767422924298,693743593129655123395,48374789599637938694]
  phase_lower := by decide +kernel
  phase_upper := by decide +kernel
  accepted := by decide +kernel

def leaf0435 : Leaf 80 where
  rectangle := ⟨(803/3200),(1619/6400),(29/40),(73/100)⟩
  data := momentData0002
  roots := ![1321740885901382817299,23249420923562036910,82908819534018417,693743773270524875958,48374789722852268948]
  phase_lower := by decide +kernel
  phase_upper := by decide +kernel
  accepted := by decide +kernel

def leaf0436 : Leaf 80 where
  rectangle := ⟨(129/512),(1619/6400),(289/400),(29/40)⟩
  data := momentData0002
  roots := ![1109487279802465970455,17090724652361913394,64816404193685613,693743649778729222524,48374789638943368133]
  phase_lower := by decide +kernel
  phase_upper := by decide +kernel
  accepted := by decide +kernel

def leaf0437 : Leaf 80 where
  rectangle := ⟨(6463/25600),(1619/6400),(577/800),(289/400)⟩
  data := momentData0002
  roots := ![1004552633336521881190,14044186138031790405,56241996564850542,693743587281617113066,48374789596350008530]
  phase_lower := by decide +kernel
  phase_upper := by decide +kernel
  accepted := by decide +kernel

def leaf0438 : Leaf 80 where
  rectangle := ⟨(6463/25600),(1619/6400),(18/25),(577/800)⟩
  data := momentData0002
  roots := ![1075129666635729724195,14041954376808008714,56188414167063419,693743587281617113066,48374789596350008530]
  phase_lower := by decide +kernel
  phase_upper := by decide +kernel
  accepted := by decide +kernel

def leaf0439 : Leaf 80 where
  rectangle := ⟨(129/512),(6463/25600),(577/800),(289/400)⟩
  data := momentData0002
  roots := ![971145696120632385671,16780567400865371342,60320377278314822,693743581479364462860,48374789593094066619]
  phase_lower := by decide +kernel
  phase_upper := by decide +kernel
  accepted := by decide +kernel

def leaf0440 : Leaf 80 where
  rectangle := ⟨(129/512),(6463/25600),(18/25),(577/800)⟩
  data := momentData0002
  roots := ![1041447660599560112046,16778325249114379941,60257497631938565,693743581479364462860,48374789593094066619]
  phase_lower := by decide +kernel
  phase_upper := by decide +kernel
  accepted := by decide +kernel

def leaf0441 : Leaf 80 where
  rectangle := ⟨(803/3200),(129/512),(289/400),(29/40)⟩
  data := momentData0002
  roots := ![1043187038134858409260,22542749602712332784,76417023654705328,693743637219142094857,48374789631612485056]
  phase_lower := by decide +kernel
  phase_upper := by decide +kernel
  accepted := by decide +kernel

def leaf0442 : Leaf 80 where
  rectangle := ⟨(6437/25600),(129/512),(577/800),(289/400)⟩
  data := momentData0002
  roots := ![937805734262678372247,19506722199200600750,66545840787366049,693743575722627636299,48374789589869850558]
  phase_lower := by decide +kernel
  phase_upper := by decide +kernel
  accepted := by decide +kernel

def leaf0443 : Leaf 80 where
  rectangle := ⟨(6437/25600),(129/512),(18/25),(577/800)⟩
  data := momentData0002
  roots := ![1007833183031247174798,19504477361895604904,66476875086767032,693743575722627636299,48374789589869850558]
  phase_lower := by decide +kernel
  phase_upper := by decide +kernel
  accepted := by decide +kernel

def leaf0444 : Leaf 80 where
  rectangle := ⟨(803/3200),(6437/25600),(577/800),(289/400)⟩
  data := momentData0002
  roots := ![904532747762659840921,22222377295479166755,75699799036177627,693743570011138160753,48374789586677110439]
  phase_lower := by decide +kernel
  phase_upper := by decide +kernel
  accepted := by decide +kernel

def leaf0445 : Leaf 80 where
  rectangle := ⟨(803/3200),(6437/25600),(18/25),(577/800)⟩
  data := momentData0002
  roots := ![974286233930790912449,22220134565893604833,75706086988142042,693743570011138160753,48374789586677110439]
  phase_lower := by decide +kernel
  phase_upper := by decide +kernel
  accepted := by decide +kernel

def leaf0446 : Leaf 80 where
  rectangle := ⟨(79/320),(803/3200),(73/100),(147/200)⟩
  data := momentData0002
  roots := ![1085726955418224973451,45827148533599472853,172663761038779936,693743977718954076455,48374789861288084444]
  phase_lower := by decide +kernel
  phase_upper := by decide +kernel
  accepted := by decide +kernel

def leaf0447 : Leaf 80 where
  rectangle := ⟨(79/320),(803/3200),(147/200),(37/50)⟩
  data := momentData0002
  roots := ![1137367880169438780359,45873911484152685851,172799455682158081,693743977718954076455,48374789861288084444]
  phase_lower := by decide +kernel
  phase_upper := by decide +kernel
  accepted := by decide +kernel

end Erdos513.Certificates.ArithmeticA8Data
