import Erdos513.Certificates.ArithmeticA2Moments11
import Erdos513.Certificates.ArithmeticA2Moments12

/- Original A2 integer rows with proposed endpoint enclosures. All proof
fields below are checked in the Lean kernel; no external computation is trusted. -/
set_option maxHeartbeats 0
set_option maxRecDepth 300000
set_option Elab.async false

namespace Erdos513.Certificates.ArithmeticA2Data
open ArithmeticA2Certificate ArithmeticRows EndpointInterval

def leaf1152 : Leaf 80 where
  rectangle := ⟨(11/32),(69/200),(11/16),(177/256)⟩
  data := momentData0374
  roots := ![311592606039171766894,37275146195120604617043,27308266269009725275699,14812621573752306425590,1838686346011031382838]
  phase_lower := by decide +kernel
  phase_upper := by decide +kernel
  accepted := by decide +kernel

def leaf1153 : Leaf 80 where
  rectangle := ⟨(137/400),(11/32),(177/256),(89/128)⟩
  data := momentData0374
  roots := ![309070854352382556961,37027470491021369624845,27016905750846158201997,14599655177011713934749,1805685016590746015380]
  phase_lower := by decide +kernel
  phase_upper := by decide +kernel
  accepted := by decide +kernel

def leaf1154 : Leaf 80 where
  rectangle := ⟨(137/400),(11/32),(11/16),(177/256)⟩
  data := momentData0374
  roots := ![309070854352382556961,37027470491021369624845,27016905750846158201997,14599655177011713934749,1805685016590746015380]
  phase_lower := by decide +kernel
  phase_upper := by decide +kernel
  accepted := by decide +kernel

def leaf1155 : Leaf 80 where
  rectangle := ⟨(273/800),(137/400),(179/256),(45/64)⟩
  data := momentData0372
  roots := ![329986564173943439886,44707739998344236647583,25550299966078692155550,13782177478772568310183,1601727869124126876606]
  phase_lower := by decide +kernel
  phase_upper := by decide +kernel
  accepted := by decide +kernel

def leaf1156 : Leaf 80 where
  rectangle := ⟨(273/800),(137/400),(89/128),(179/256)⟩
  data := momentData0372
  roots := ![329986564173943439886,44707739998344236647583,25550299966078692155550,13782177478772568310183,1601727869124126876606]
  phase_lower := by decide +kernel
  phase_upper := by decide +kernel
  accepted := by decide +kernel

def leaf1157 : Leaf 80 where
  rectangle := ⟨(17/50),(273/800),(179/256),(45/64)⟩
  data := momentData0375
  roots := ![327310797133721131069,44985440502764079536201,25219641883476114543378,13550220325441491273924,1555891336556293442898]
  phase_lower := by decide +kernel
  phase_upper := by decide +kernel
  accepted := by decide +kernel

def leaf1158 : Leaf 80 where
  rectangle := ⟨(17/50),(273/800),(89/128),(179/256)⟩
  data := momentData0375
  roots := ![327310797133721131069,44985440502764079536201,25219641883476114543378,13550220325441491273924,1555891336556293442898]
  phase_lower := by decide +kernel
  phase_upper := by decide +kernel
  accepted := by decide +kernel

def leaf1159 : Leaf 80 where
  rectangle := ⟨(273/800),(137/400),(177/256),(89/128)⟩
  data := momentData0376
  roots := ![306885179344284509389,37077803424124444242469,26712669417094896453768,14377031262017394325920,1765368411336029470094]
  phase_lower := by decide +kernel
  phase_upper := by decide +kernel
  accepted := by decide +kernel

def leaf1160 : Leaf 80 where
  rectangle := ⟨(273/800),(137/400),(11/16),(177/256)⟩
  data := momentData0376
  roots := ![306885179344284509389,37077803424124444242469,26712669417094896453768,14377031262017394325920,1765368411336029470094]
  phase_lower := by decide +kernel
  phase_upper := by decide +kernel
  accepted := by decide +kernel

def leaf1161 : Leaf 80 where
  rectangle := ⟨(17/50),(273/800),(177/256),(89/128)⟩
  data := momentData0376
  roots := ![303943171788169965301,36828975515069824174325,26425475014208151824951,14168806444734380489704,1733451286986384058517]
  phase_lower := by decide +kernel
  phase_upper := by decide +kernel
  accepted := by decide +kernel

def leaf1162 : Leaf 80 where
  rectangle := ⟨(17/50),(273/800),(11/16),(177/256)⟩
  data := momentData0376
  roots := ![303943171788169965301,36828975515069824174325,26425475014208151824951,14168806444734380489704,1733451286986384058517]
  phase_lower := by decide +kernel
  phase_upper := by decide +kernel
  accepted := by decide +kernel

def leaf1163 : Leaf 80 where
  rectangle := ⟨(143/400),(9/25),(87/128),(11/16)⟩
  data := momentData0379
  roots := ![514573052202830166357,10178210655110111696857,38408736957198284446663,18284878063608548523758,2429511015982455713424]
  phase_lower := by decide +kernel
  phase_upper := by decide +kernel
  accepted := by decide +kernel

def leaf1164 : Leaf 80 where
  rectangle := ⟨(143/400),(9/25),(43/64),(87/128)⟩
  data := momentData0379
  roots := ![514573052202830166357,10178210655110111696857,38408736957198284446663,18284878063608548523758,2429511015982455713424]
  phase_lower := by decide +kernel
  phase_upper := by decide +kernel
  accepted := by decide +kernel

def leaf1165 : Leaf 80 where
  rectangle := ⟨(71/200),(143/400),(87/128),(11/16)⟩
  data := momentData0379
  roots := ![507720705137476945300,10097195792564066697229,37627598989450840555529,17784365278616281958474,2346568468069365402117]
  phase_lower := by decide +kernel
  phase_upper := by decide +kernel
  accepted := by decide +kernel

def leaf1166 : Leaf 80 where
  rectangle := ⟨(71/200),(143/400),(43/64),(87/128)⟩
  data := momentData0379
  roots := ![507720705137476945300,10097195792564066697229,37627598989450840555529,17784365278616281958474,2346568468069365402117]
  phase_lower := by decide +kernel
  phase_upper := by decide +kernel
  accepted := by decide +kernel

def leaf1167 : Leaf 80 where
  rectangle := ⟨(71/200),(9/25),(21/32),(43/64)⟩
  data := momentData0378
  roots := ![932518101975861055362,829618775592276571484,41908685111781480755504,17730703489407802329928,2466899763628499849106]
  phase_lower := by decide +kernel
  phase_upper := by decide +kernel
  accepted := by decide +kernel

def leaf1168 : Leaf 80 where
  rectangle := ⟨(141/400),(71/200),(87/128),(11/16)⟩
  data := momentData0380
  roots := ![492886122109322611634,9960588165712438147801,36951193281098685507364,17303837965425206284263,2244634050010920465756]
  phase_lower := by decide +kernel
  phase_upper := by decide +kernel
  accepted := by decide +kernel

def leaf1169 : Leaf 80 where
  rectangle := ⟨(141/400),(71/200),(43/64),(87/128)⟩
  data := momentData0380
  roots := ![492886122109322611634,9960588165712438147801,36951193281098685507364,17303837965425206284263,2244634050010920465756]
  phase_lower := by decide +kernel
  phase_upper := by decide +kernel
  accepted := by decide +kernel

def leaf1170 : Leaf 80 where
  rectangle := ⟨(7/20),(141/400),(87/128),(11/16)⟩
  data := momentData0380
  roots := ![486481077925876540560,9877323471799699226340,36188729079944114190548,16823405040283693698645,2166912271152501032119]
  phase_lower := by decide +kernel
  phase_upper := by decide +kernel
  accepted := by decide +kernel

def leaf1171 : Leaf 80 where
  rectangle := ⟨(7/20),(141/400),(43/64),(87/128)⟩
  data := momentData0380
  roots := ![486481077925876540560,9877323471799699226340,36188729079944114190548,16823405040283693698645,2166912271152501032119]
  phase_lower := by decide +kernel
  phase_upper := by decide +kernel
  accepted := by decide +kernel

def leaf1172 : Leaf 80 where
  rectangle := ⟨(141/400),(71/200),(21/32),(43/64)⟩
  data := momentData0381
  roots := ![454114238480152584873,417267443504028345383,40378054935459649112469,16712508561232710401451,2303052567963339513575]
  phase_lower := by decide +kernel
  phase_upper := by decide +kernel
  accepted := by decide +kernel

def leaf1173 : Leaf 80 where
  rectangle := ⟨(7/20),(141/400),(85/128),(43/64)⟩
  data := momentData0381
  roots := ![447629039350713318235,474966876328099547630,39542891592201108052583,16248855493965293021933,2223333295652710581384]
  phase_lower := by decide +kernel
  phase_upper := by decide +kernel
  accepted := by decide +kernel

def leaf1174 : Leaf 80 where
  rectangle := ⟨(7/20),(141/400),(21/32),(85/128)⟩
  data := momentData0381
  roots := ![447629039350713318235,474966876328099547630,39542891592201108052583,16248855493965293021933,2223333295652710581384]
  phase_lower := by decide +kernel
  phase_upper := by decide +kernel
  accepted := by decide +kernel

def leaf1175 : Leaf 80 where
  rectangle := ⟨(71/200),(9/25),(41/64),(21/32)⟩
  data := momentData0382
  roots := ![975548845806495788909,291153655232214799018,42078365149259561683213,17573465205258825869039,2577188629556241199461]
  phase_lower := by decide +kernel
  phase_upper := by decide +kernel
  accepted := by decide +kernel

def leaf1176 : Leaf 80 where
  rectangle := ⟨(71/200),(9/25),(5/8),(41/64)⟩
  data := momentData0382
  roots := ![975548845806495788909,291153655232214799018,42078365149259561683213,17573465205258825869039,2577188629556241199461]
  phase_lower := by decide +kernel
  phase_upper := by decide +kernel
  accepted := by decide +kernel

def leaf1177 : Leaf 80 where
  rectangle := ⟨(7/20),(71/200),(41/64),(21/32)⟩
  data := momentData0381
  roots := ![604401937766868382032,531883522996752852450,40401302612706428472464,16716452264791554264962,2303564490427104119078]
  phase_lower := by decide +kernel
  phase_upper := by decide +kernel
  accepted := by decide +kernel

def leaf1178 : Leaf 80 where
  rectangle := ⟨(7/20),(71/200),(5/8),(41/64)⟩
  data := momentData0381
  roots := ![604401937766868382032,531883522996752852450,40401302612706428472464,16716452264791554264962,2303564490427104119078]
  phase_lower := by decide +kernel
  phase_upper := by decide +kernel
  accepted := by decide +kernel

def leaf1179 : Leaf 80 where
  rectangle := ⟨(139/400),(7/20),(87/128),(11/16)⟩
  data := momentData0384
  roots := ![504354021539366564954,15986341514701215592976,33499465452559849265918,16491990126101266942019,2121281382767680745687]
  phase_lower := by decide +kernel
  phase_upper := by decide +kernel
  accepted := by decide +kernel

def leaf1180 : Leaf 80 where
  rectangle := ⟨(139/400),(7/20),(43/64),(87/128)⟩
  data := momentData0384
  roots := ![504354021539366564954,15986341514701215592976,33499465452559849265918,16491990126101266942019,2121281382767680745687]
  phase_lower := by decide +kernel
  phase_upper := by decide +kernel
  accepted := by decide +kernel

def leaf1181 : Leaf 80 where
  rectangle := ⟨(69/200),(139/400),(87/128),(11/16)⟩
  data := momentData0384
  roots := ![497877558188663932385,15804250580684398333106,32799128461696018171431,16027307271320636227648,2046707754713689553332]
  phase_lower := by decide +kernel
  phase_upper := by decide +kernel
  accepted := by decide +kernel

def leaf1182 : Leaf 80 where
  rectangle := ⟨(69/200),(139/400),(43/64),(87/128)⟩
  data := momentData0384
  roots := ![497877558188663932385,15804250580684398333106,32799128461696018171431,16027307271320636227648,2046707754713689553332]
  phase_lower := by decide +kernel
  phase_upper := by decide +kernel
  accepted := by decide +kernel

def leaf1183 : Leaf 80 where
  rectangle := ⟨(139/400),(7/20),(85/128),(43/64)⟩
  data := momentData0385
  roots := ![463208733950501069397,5224168779613484136532,37220873784291929493900,16042320727766604672096,2080513250646523618039]
  phase_lower := by decide +kernel
  phase_upper := by decide +kernel
  accepted := by decide +kernel

def leaf1184 : Leaf 80 where
  rectangle := ⟨(139/400),(7/20),(21/32),(85/128)⟩
  data := momentData0385
  roots := ![463208733950501069397,5224168779613484136532,37220873784291929493900,16042320727766604672096,2080513250646523618039]
  phase_lower := by decide +kernel
  phase_upper := by decide +kernel
  accepted := by decide +kernel

def leaf1185 : Leaf 80 where
  rectangle := ⟨(69/200),(139/400),(85/128),(43/64)⟩
  data := momentData0385
  roots := ![455785038018753326663,5205810667339107568200,36439227615744284105541,15590654130368096209098,2007514242015784982988]
  phase_lower := by decide +kernel
  phase_upper := by decide +kernel
  accepted := by decide +kernel

def leaf1186 : Leaf 80 where
  rectangle := ⟨(69/200),(139/400),(21/32),(85/128)⟩
  data := momentData0385
  roots := ![455785038018753326663,5205810667339107568200,36439227615744284105541,15590654130368096209098,2007514242015784982988]
  phase_lower := by decide +kernel
  phase_upper := by decide +kernel
  accepted := by decide +kernel

def leaf1187 : Leaf 80 where
  rectangle := ⟨(11/32),(69/200),(87/128),(11/16)⟩
  data := momentData0387
  roots := ![279311724695138691608,27142522188454686020375,28741440910690555796891,15500648129291958046636,1965062220794709483577]
  phase_lower := by decide +kernel
  phase_upper := by decide +kernel
  accepted := by decide +kernel

def leaf1188 : Leaf 80 where
  rectangle := ⟨(137/400),(11/32),(87/128),(11/16)⟩
  data := momentData0387
  roots := ![276368752054234617032,26969068125638001702331,28435428962056807530980,15277809026392342958538,1929776302759818626388]
  phase_lower := by decide +kernel
  phase_upper := by decide +kernel
  accepted := by decide +kernel

def leaf1189 : Leaf 80 where
  rectangle := ⟨(137/400),(69/200),(43/64),(87/128)⟩
  data := momentData0386
  roots := ![518199741300227212803,20559304721302768779450,30274986841773551540682,15702531806633417637822,1959798857790164340565]
  phase_lower := by decide +kernel
  phase_upper := by decide +kernel
  accepted := by decide +kernel

def leaf1190 : Leaf 80 where
  rectangle := ⟨(273/800),(137/400),(175/256),(11/16)⟩
  data := momentData0388
  roots := ![275817382691157499039,27216921655052947027311,27730559987195828095397,15119879450483838085731,1906289925550552423533]
  phase_lower := by decide +kernel
  phase_upper := by decide +kernel
  accepted := by decide +kernel

def leaf1191 : Leaf 80 where
  rectangle := ⟨(273/800),(137/400),(87/128),(175/256)⟩
  data := momentData0388
  roots := ![275817382691157499039,27216921655052947027311,27730559987195828095397,15119879450483838085731,1906289925550552423533]
  phase_lower := by decide +kernel
  phase_upper := by decide +kernel
  accepted := by decide +kernel

def leaf1192 : Leaf 80 where
  rectangle := ⟨(17/50),(273/800),(175/256),(11/16)⟩
  data := momentData0388
  roots := ![273229690301712631414,27041574352708664501859,27433112343718456324300,14900921644619541392580,1871806665620340089430]
  phase_lower := by decide +kernel
  phase_upper := by decide +kernel
  accepted := by decide +kernel

def leaf1193 : Leaf 80 where
  rectangle := ⟨(17/50),(273/800),(87/128),(175/256)⟩
  data := momentData0388
  roots := ![273229690301712631414,27041574352708664501859,27433112343718456324300,14900921644619541392580,1871806665620340089430]
  phase_lower := by decide +kernel
  phase_upper := by decide +kernel
  accepted := by decide +kernel

def leaf1194 : Leaf 80 where
  rectangle := ⟨(273/800),(137/400),(43/64),(87/128)⟩
  data := momentData0388
  roots := ![275817382691157499039,27216921655052947027311,27730559987195828095397,15119879450483838085731,1906289925550552423533]
  phase_lower := by decide +kernel
  phase_upper := by decide +kernel
  accepted := by decide +kernel

def leaf1195 : Leaf 80 where
  rectangle := ⟨(17/50),(273/800),(43/64),(87/128)⟩
  data := momentData0388
  roots := ![273229690301712631414,27041574352708664501859,27433112343718456324300,14900921644619541392580,1871806665620340089430]
  phase_lower := by decide +kernel
  phase_upper := by decide +kernel
  accepted := by decide +kernel

def leaf1196 : Leaf 80 where
  rectangle := ⟨(137/400),(69/200),(85/128),(43/64)⟩
  data := momentData0389
  roots := ![477086975801114546946,10266838697455365787768,33881064589591136372746,15373592503493997003558,1973080085843334349101]
  phase_lower := by decide +kernel
  phase_upper := by decide +kernel
  accepted := by decide +kernel

def leaf1197 : Leaf 80 where
  rectangle := ⟨(137/400),(69/200),(21/32),(85/128)⟩
  data := momentData0389
  roots := ![477086975801114546946,10266838697455365787768,33881064589591136372746,15373592503493997003558,1973080085843334349101]
  phase_lower := by decide +kernel
  phase_upper := by decide +kernel
  accepted := by decide +kernel

def leaf1198 : Leaf 80 where
  rectangle := ⟨(17/50),(137/400),(85/128),(43/64)⟩
  data := momentData0389
  roots := ![470133903941334832772,10168503793892441618300,33160151920702042018172,14934317174380463926650,1902796005714024182506]
  phase_lower := by decide +kernel
  phase_upper := by decide +kernel
  accepted := by decide +kernel

def leaf1199 : Leaf 80 where
  rectangle := ⟨(17/50),(137/400),(21/32),(85/128)⟩
  data := momentData0389
  roots := ![470133903941334832772,10168503793892441618300,33160151920702042018172,14934317174380463926650,1902796005714024182506]
  phase_lower := by decide +kernel
  phase_upper := by decide +kernel
  accepted := by decide +kernel

def leaf1200 : Leaf 80 where
  rectangle := ⟨(69/200),(7/20),(41/64),(21/32)⟩
  data := momentData0391
  roots := ![607610415434214769009,184850371051365456126,38794426531672114107371,15739726640076212928300,2208666380703672208675]
  phase_lower := by decide +kernel
  phase_upper := by decide +kernel
  accepted := by decide +kernel

def leaf1201 : Leaf 80 where
  rectangle := ⟨(69/200),(7/20),(5/8),(41/64)⟩
  data := momentData0390
  roots := ![897897477609950186183,264921856882716116596,38906280207934896073824,15769106408722869733563,2111691241690276093755]
  phase_lower := by decide +kernel
  phase_upper := by decide +kernel
  accepted := by decide +kernel

def leaf1202 : Leaf 80 where
  rectangle := ⟨(137/400),(69/200),(83/128),(21/32)⟩
  data := momentData0392
  roots := ![450590540152532979198,123351135514159869853,33814463607738569174026,15782799400522209991893,4968528670207003756990]
  phase_lower := by decide +kernel
  phase_upper := by decide +kernel
  accepted := by decide +kernel

def leaf1203 : Leaf 80 where
  rectangle := ⟨(137/400),(69/200),(41/64),(83/128)⟩
  data := momentData0392
  roots := ![450590540152532979198,123351135514159869853,33814463607738569174026,15782799400522209991893,4968528670207003756990]
  phase_lower := by decide +kernel
  phase_upper := by decide +kernel
  accepted := by decide +kernel

def leaf1204 : Leaf 80 where
  rectangle := ⟨(17/50),(137/400),(83/128),(21/32)⟩
  data := momentData0392
  roots := ![444298056982063309122,120023633834052931002,33053156894203205051698,15357620751461341485012,4897297033398726498932]
  phase_lower := by decide +kernel
  phase_upper := by decide +kernel
  accepted := by decide +kernel

def leaf1205 : Leaf 80 where
  rectangle := ⟨(17/50),(137/400),(41/64),(83/128)⟩
  data := momentData0392
  roots := ![444298056982063309122,120023633834052931002,33053156894203205051698,15357620751461341485012,4897297033398726498932]
  phase_lower := by decide +kernel
  phase_upper := by decide +kernel
  accepted := by decide +kernel

def leaf1206 : Leaf 80 where
  rectangle := ⟨(17/50),(69/200),(5/8),(41/64)⟩
  data := momentData0390
  roots := ![871256337965331375049,249755906468149788980,37278856383754382855195,14890522774713637131331,1965614243532393313229]
  phase_lower := by decide +kernel
  phase_upper := by decide +kernel
  accepted := by decide +kernel

def leaf1207 : Leaf 80 where
  rectangle := ⟨(7/20),(9/25),(19/32),(5/8)⟩
  data := momentData0394
  roots := ![1468698270504899695515,2118849863107459253237,86716779016764760029802,4464099339880680035135,43671371367619647288880]
  phase_lower := by decide +kernel
  phase_upper := by decide +kernel
  accepted := by decide +kernel

def leaf1208 : Leaf 80 where
  rectangle := ⟨(7/20),(9/25),(9/16),(19/32)⟩
  data := momentData0393
  roots := ![2757187323422791350727,3912710692768591886186,77254378286169353241151,1885212401865451065942,51301088565073809931327]
  phase_lower := by decide +kernel
  phase_upper := by decide +kernel
  accepted := by decide +kernel

def leaf1209 : Leaf 80 where
  rectangle := ⟨(69/200),(7/20),(19/32),(5/8)⟩
  data := momentData0395
  roots := ![1452771085420691509835,1804538296323263052039,63867444332453709504601,890272296360816285657,60681637864912847890712]
  phase_lower := by decide +kernel
  phase_upper := by decide +kernel
  accepted := by decide +kernel

def leaf1210 : Leaf 80 where
  rectangle := ⟨(17/50),(69/200),(39/64),(5/8)⟩
  data := momentData0395
  roots := ![1453554004799160264792,1773553230300891218985,62175143715183625379719,852285882409135021565,60471214309156206165046]
  phase_lower := by decide +kernel
  phase_upper := by decide +kernel
  accepted := by decide +kernel

def leaf1211 : Leaf 80 where
  rectangle := ⟨(17/50),(69/200),(19/32),(39/64)⟩
  data := momentData0395
  roots := ![1453554004799160264792,1773553230300891218985,62175143715183625379719,852285882409135021565,60471214309156206165046]
  phase_lower := by decide +kernel
  phase_upper := by decide +kernel
  accepted := by decide +kernel

def leaf1212 : Leaf 80 where
  rectangle := ⟨(17/50),(7/20),(9/16),(19/32)⟩
  data := momentData0393
  roots := ![2753000531575359009800,3781079098154238266017,73562274690836302363471,1730399561109333514950,50882406188470007916006]
  phase_lower := by decide +kernel
  phase_upper := by decide +kernel
  accepted := by decide +kernel

def leaf1213 : Leaf 80 where
  rectangle := ⟨(17/50),(9/25),(1/2),(9/16)⟩
  data := momentData0393
  roots := ![3115391995160700430541,4031810809380755600504,77329981556502543544628,1902549667575761087760,51301714257095800876780]
  phase_lower := by decide +kernel
  phase_upper := by decide +kernel
  accepted := by decide +kernel

def leaf1214 : Leaf 80 where
  rectangle := ⟨(17/50),(9/25),(7/16),(1/2)⟩
  data := momentData0396
  roots := ![204477597171732477272469,1025913219469893586706,33851616814447148620587,33617339042053884250783,11598437289099470477347]
  phase_lower := by decide +kernel
  phase_upper := by decide +kernel
  accepted := by decide +kernel

def leaf1215 : Leaf 80 where
  rectangle := ⟨(17/50),(9/25),(3/8),(7/16)⟩
  data := momentData0396
  roots := ![204477597171732477272469,1025913219469893586706,33851616814447148620587,33617339042053884250783,11598437289099470477347]
  phase_lower := by decide +kernel
  phase_upper := by decide +kernel
  accepted := by decide +kernel

end Erdos513.Certificates.ArithmeticA2Data
