import Erdos513.Certificates.ArithmeticA8Moments00
import Erdos513.Certificates.ArithmeticA8Moments08
import Erdos513.Certificates.ArithmeticA8Moments09
import Erdos513.Certificates.ArithmeticA8Moments10

/- Original A8 rows, Howe--Huffman--Kohlmeyer--Kruer, Hexagon 2611.00583v1.
AI-assisted certificate generation. Every proof field is kernel checked;
the external arithmetic only proposes witnesses. -/
set_option maxHeartbeats 0
set_option maxRecDepth 300000
set_option Elab.async false

namespace Erdos513.Certificates.ArithmeticA8Data
open ArithmeticA6Certificate ArithmeticRows EndpointInterval
open ArithmeticGroupedMoments

def leaf1216 : Leaf 80 where
  rectangle := ⟨(5/16),(1001/3200),(2109/3200),(4223/6400)⟩
  data := momentData0005
  roots := ![187374153069969237473,12173033405146897121,627573213279731782217,22383147852957719642,12091139448155223339]
  phase_lower := by decide +kernel
  phase_upper := by decide +kernel
  accepted := by decide +kernel

def leaf1217 : Leaf 80 where
  rectangle := ⟨(1001/3200),(501/1600),(4213/6400),(2109/3200)⟩
  data := momentData0005
  roots := ![208094545970216150072,10672894589373075685,627606762628996019869,22383119486620690429,12091139633853224794]
  phase_lower := by decide +kernel
  phase_upper := by decide +kernel
  accepted := by decide +kernel

def leaf1218 : Leaf 80 where
  rectangle := ⟨(1001/3200),(501/1600),(263/400),(4213/6400)⟩
  data := momentData0005
  roots := ![222229220915080288757,10680915085927925601,627611823315188485256,22383119486620690429,12091139633853224794]
  phase_lower := by decide +kernel
  phase_upper := by decide +kernel
  accepted := by decide +kernel

def leaf1219 : Leaf 80 where
  rectangle := ⟨(5/16),(1001/3200),(263/400),(2109/3200)⟩
  data := momentData0068
  roots := ![62646447276862111052,946936160548954984,973434119330771876414,6532743557162186502,5404845606575580044]
  phase_lower := by decide +kernel
  phase_upper := by decide +kernel
  accepted := by decide +kernel

def leaf1220 : Leaf 80 where
  rectangle := ⟨(999/3200),(5/16),(4283/6400),(67/100)⟩
  data := momentData0065
  roots := ![105854960669800109440,659465424155836147,595535303934565816157,23041123268537049685,12215205362682050876]
  phase_lower := by decide +kernel
  phase_upper := by decide +kernel
  accepted := by decide +kernel

def leaf1221 : Leaf 80 where
  rectangle := ⟨(999/3200),(5/16),(2139/3200),(4283/6400)⟩
  data := momentData0065
  roots := ![119445397966232372701,624001142519481208,595540957496873438209,23041123268537049685,12215205362682050876]
  phase_lower := by decide +kernel
  phase_upper := by decide +kernel
  accepted := by decide +kernel

def leaf1222 : Leaf 80 where
  rectangle := ⟨(499/1600),(999/3200),(4283/6400),(67/100)⟩
  data := momentData0065
  roots := ![100223666313242417226,629387427171193501,595507013682532802084,23041150714676537588,12215205179440578467]
  phase_lower := by decide +kernel
  phase_upper := by decide +kernel
  accepted := by decide +kernel

def leaf1223 : Leaf 80 where
  rectangle := ⟨(499/1600),(999/3200),(2139/3200),(4283/6400)⟩
  data := momentData0065
  roots := ![113726688944060766097,598921571438227366,595512666730899328940,23041150714676537588,12215205179440578467]
  phase_lower := by decide +kernel
  phase_upper := by decide +kernel
  accepted := by decide +kernel

def leaf1224 : Leaf 80 where
  rectangle := ⟨(999/3200),(5/16),(4273/6400),(2139/3200)⟩
  data := momentData0065
  roots := ![133169007042194481783,588504869158878676,595546634478371353024,23041123268537049685,12215205362682050876]
  phase_lower := by decide +kernel
  phase_upper := by decide +kernel
  accepted := by decide +kernel

def leaf1225 : Leaf 80 where
  rectangle := ⟨(999/3200),(5/16),(1067/1600),(4273/6400)⟩
  data := momentData0065
  roots := ![147025993642822147228,552976956216440728,595552271347360121577,23041123268537049685,12215205362682050876]
  phase_lower := by decide +kernel
  phase_upper := by decide +kernel
  accepted := by decide +kernel

def leaf1226 : Leaf 80 where
  rectangle := ⟨(499/1600),(999/3200),(4273/6400),(2139/3200)⟩
  data := momentData0065
  roots := ![127362846666762644366,568427572362536371,595518342929677123780,23041150714676537588,12215205179440578467]
  phase_lower := by decide +kernel
  phase_upper := by decide +kernel
  accepted := by decide +kernel

def leaf1227 : Leaf 80 where
  rectangle := ⟨(499/1600),(999/3200),(1067/1600),(4273/6400)⟩
  data := momentData0065
  roots := ![141132345674943848318,537905731030141855,595523978933038598040,23041150714676537588,12215205179440578467]
  phase_lower := by decide +kernel
  phase_upper := by decide +kernel
  accepted := by decide +kernel

def leaf1228 : Leaf 80 where
  rectangle := ⟨(997/3200),(499/1600),(4283/6400),(67/100)⟩
  data := momentData0065
  roots := ![94597987759760833583,599368505003531586,595478809268441748636,23041178051086321648,12215204997114021622]
  phase_lower := by decide +kernel
  phase_upper := by decide +kernel
  accepted := by decide +kernel

def leaf1229 : Leaf 80 where
  rectangle := ⟨(997/3200),(499/1600),(2139/3200),(4283/6400)⟩
  data := momentData0065
  roots := ![108013683218954026669,573891077049840206,595484461804763625436,23041178051086321648,12215204997114021622]
  phase_lower := by decide +kernel
  phase_upper := by decide +kernel
  accepted := by decide +kernel

def leaf1230 : Leaf 80 where
  rectangle := ⟨(249/800),(997/3200),(4283/6400),(67/100)⟩
  data := momentData0065
  roots := ![88977925009355358508,569408599603308166,595450690513610918606,23041205278095268296,12215204815698570077]
  phase_lower := by decide +kernel
  phase_upper := by decide +kernel
  accepted := by decide +kernel

def leaf1231 : Leaf 80 where
  rectangle := ⟨(249/800),(997/3200),(2139/3200),(4283/6400)⟩
  data := momentData0065
  roots := ![102306380790912154417,548909611314189220,595456342539780059292,23041205278095268296,12215204815698570077]
  phase_lower := by decide +kernel
  phase_upper := by decide +kernel
  accepted := by decide +kernel

def leaf1232 : Leaf 80 where
  rectangle := ⟨(997/3200),(499/1600),(4273/6400),(2139/3200)⟩
  data := momentData0069
  roots := ![45519426782250892322,627983480654374756,1517151318590567366684,8380364204527431787,6683445633123323026]
  phase_lower := by decide +kernel
  phase_upper := by decide +kernel
  accepted := by decide +kernel

def leaf1233 : Leaf 80 where
  rectangle := ⟨(997/3200),(499/1600),(1067/1600),(4273/6400)⟩
  data := momentData0069
  roots := ![51935896040127580816,623207902868165505,1517166201979859199325,8380364204527431787,6683445633123323026]
  phase_lower := by decide +kernel
  phase_upper := by decide +kernel
  accepted := by decide +kernel

def leaf1234 : Leaf 80 where
  rectangle := ⟨(249/800),(997/3200),(4273/6400),(2139/3200)⟩
  data := momentData0069
  roots := ![56158490565911810840,1567854107258049323,1517119784529832075213,8380420114502373866,6683445475893764399]
  phase_lower := by decide +kernel
  phase_upper := by decide +kernel
  accepted := by decide +kernel

def leaf1235 : Leaf 80 where
  rectangle := ⟨(249/800),(997/3200),(1067/1600),(4273/6400)⟩
  data := momentData0069
  roots := ![47949584463071918096,1569017523469927943,1517134667017765474419,8380420114502373866,6683445475893764399]
  phase_lower := by decide +kernel
  phase_upper := by decide +kernel
  accepted := by decide +kernel

def leaf1236 : Leaf 80 where
  rectangle := ⟨(999/3200),(5/16),(4263/6400),(1067/1600)⟩
  data := momentData0069
  roots := ![71705953119778229230,1178268249842000426,1517244277811840237422,8380251710024714158,6683445949954627267]
  phase_lower := by decide +kernel
  phase_upper := by decide +kernel
  accepted := by decide +kernel

def leaf1237 : Leaf 80 where
  rectangle := ⟨(999/3200),(5/16),(2129/3200),(4263/6400)⟩
  data := momentData0069
  roots := ![81744691114554507338,1163195878632865600,1517258823689662701714,8380251710024714158,6683445949954627267]
  phase_lower := by decide +kernel
  phase_upper := by decide +kernel
  accepted := by decide +kernel

def leaf1238 : Leaf 80 where
  rectangle := ⟨(499/1600),(999/3200),(4263/6400),(1067/1600)⟩
  data := momentData0069
  roots := ![66710475136870352625,898035941624270187,1517212551074509781099,8380308069926579013,6683445791142525366]
  phase_lower := by decide +kernel
  phase_upper := by decide +kernel
  accepted := by decide +kernel

def leaf1239 : Leaf 80 where
  rectangle := ⟨(499/1600),(999/3200),(2129/3200),(4263/6400)⟩
  data := momentData0069
  roots := ![76671988798226446564,888107104555098127,1517227096026714870284,8380308069926579013,6683445791142525366]
  phase_lower := by decide +kernel
  phase_upper := by decide +kernel
  accepted := by decide +kernel

def leaf1240 : Leaf 80 where
  rectangle := ⟨(999/3200),(5/16),(4253/6400),(2129/3200)⟩
  data := momentData0069
  roots := ![91883934188609096230,1148100422687797215,1517273194275666978684,8380251710024714158,6683445949954627267]
  phase_lower := by decide +kernel
  phase_upper := by decide +kernel
  accepted := by decide +kernel

def leaf1241 : Leaf 80 where
  rectangle := ⟨(999/3200),(5/16),(531/800),(4253/6400)⟩
  data := momentData0069
  roots := ![102123838261487765634,1132982012223358516,1517287388133900154486,8380251710024714158,6683445949954627267]
  phase_lower := by decide +kernel
  phase_upper := by decide +kernel
  accepted := by decide +kernel

def leaf1242 : Leaf 80 where
  rectangle := ⟨(499/1600),(999/3200),(4253/6400),(2129/3200)⟩
  data := momentData0069
  roots := ![86733975460089097015,878161772652857509,1517241465688206425991,8380308069926579013,6683445791142525366]
  phase_lower := by decide +kernel
  phase_upper := by decide +kernel
  accepted := by decide +kernel

def leaf1243 : Leaf 80 where
  rectangle := ⟨(499/1600),(999/3200),(531/800),(4253/6400)⟩
  data := momentData0069
  roots := ![96896591441161560550,868200028924871242,1517255658623083265420,8380308069926579013,6683445791142525366]
  phase_lower := by decide +kernel
  phase_upper := by decide +kernel
  accepted := by decide +kernel

def leaf1244 : Leaf 80 where
  rectangle := ⟨(997/3200),(499/1600),(4263/6400),(1067/1600)⟩
  data := momentData0069
  roots := ![61719978862452706973,618422336075791988,1517180919861117712728,8380364204527431787,6683445633123323026]
  phase_lower := by decide +kernel
  phase_upper := by decide +kernel
  accepted := by decide +kernel

def leaf1245 : Leaf 80 where
  rectangle := ⟨(997/3200),(499/1600),(2129/3200),(4263/6400)⟩
  data := momentData0069
  roots := ![71604345485208931753,613626815611901685,1517195463890432525173,8380364204527431787,6683445633123323026]
  phase_lower := by decide +kernel
  phase_upper := by decide +kernel
  accepted := by decide +kernel

def leaf1246 : Leaf 80 where
  rectangle := ⟨(249/800),(997/3200),(4263/6400),(1067/1600)⟩
  data := momentData0069
  roots := ![56734464296525292269,1570165300699853674,1517149383977807800637,8380420114502373866,6683445475893764399]
  phase_lower := by decide +kernel
  phase_upper := by decide +kernel
  accepted := by decide +kernel

def leaf1247 : Leaf 80 where
  rectangle := ⟨(249/800),(997/3200),(2129/3200),(4263/6400)⟩
  data := momentData0069
  roots := ![66541761175501962900,1571297391412159412,1517163927086954097727,8380420114502373866,6683445475893764399]
  phase_lower := by decide +kernel
  phase_upper := by decide +kernel
  accepted := by decide +kernel

def leaf1248 : Leaf 80 where
  rectangle := ⟨(997/3200),(499/1600),(4253/6400),(2129/3200)⟩
  data := momentData0069
  roots := ![81589153061893957571,608821377089490380,1517209832630135581946,8380364204527431787,6683445633123323026]
  phase_lower := by decide +kernel
  phase_upper := by decide +kernel
  accepted := by decide +kernel

def leaf1249 : Leaf 80 where
  rectangle := ⟨(997/3200),(499/1600),(531/800),(4253/6400)⟩
  data := momentData0069
  roots := ![91674558309969191375,604006056400414881,1517224024644377280694,8380364204527431787,6683445633123323026]
  phase_lower := by decide +kernel
  phase_upper := by decide +kernel
  accepted := by decide +kernel

def leaf1250 : Leaf 80 where
  rectangle := ⟨(249/800),(997/3200),(4253/6400),(2129/3200)⟩
  data := momentData0069
  roots := ![76449466994023677895,1572413748152840138,1517178294907587545457,8380420114502373866,6683445475893764399]
  phase_lower := by decide +kernel
  phase_upper := by decide +kernel
  accepted := by decide +kernel

def leaf1251 : Leaf 80 where
  rectangle := ⟨(249/800),(997/3200),(531/800),(4253/6400)⟩
  data := momentData0069
  roots := ![86457738867910658106,1573514323550905530,1517192486003909971622,8380420114502373866,6683445475893764399]
  phase_lower := by decide +kernel
  phase_upper := by decide +kernel
  accepted := by decide +kernel

def leaf1252 : Leaf 80 where
  rectangle := ⟨(199/640),(249/800),(4283/6400),(67/100)⟩
  data := momentData0065
  roots := ![83363478062025992001,539507652920981010,595422657239577504134,23041232396031532531,12215204635190710475]
  phase_lower := by decide +kernel
  phase_upper := by decide +kernel
  accepted := by decide +kernel

def leaf1253 : Leaf 80 where
  rectangle := ⟨(199/640),(249/800),(2139/3200),(4283/6400)⟩
  data := momentData0070
  roots := ![53677863541461754499,757668160902190017,974881652130195296920,5721832824851539271,10769656550684315379]
  phase_lower := by decide +kernel
  phase_upper := by decide +kernel
  accepted := by decide +kernel

def leaf1254 : Leaf 80 where
  rectangle := ⟨(1989/6400),(199/640),(4283/6400),(67/100)⟩
  data := momentData0071
  roots := ![45776669950657699589,167754665432111813,597456395775796712361,22984130710025986881,12185098667315911039]
  phase_lower := by decide +kernel
  phase_upper := by decide +kernel
  accepted := by decide +kernel

def leaf1255 : Leaf 80 where
  rectangle := ⟨(497/1600),(1989/6400),(8571/12800),(67/100)⟩
  data := momentData0072
  roots := ![31551708170732816545,388510883178533141,595601362150273384167,23004612289526387347,12186276361906832201]
  phase_lower := by decide +kernel
  phase_upper := by decide +kernel
  accepted := by decide +kernel

def leaf1256 : Leaf 80 where
  rectangle := ⟨(497/1600),(1989/6400),(4283/6400),(8571/12800)⟩
  data := momentData0072
  roots := ![30550325907051415181,388535438823664453,595602801952738331529,23004612289526387347,12186276361906832201]
  phase_lower := by decide +kernel
  phase_upper := by decide +kernel
  accepted := by decide +kernel

def leaf1257 : Leaf 80 where
  rectangle := ⟨(1989/6400),(199/640),(2139/3200),(4283/6400)⟩
  data := momentData0073
  roots := ![41980462978862616257,187697702444457143,1279228536290990920284,7835253546707664223,9529610723827430468]
  phase_lower := by decide +kernel
  phase_upper := by decide +kernel
  accepted := by decide +kernel

def leaf1258 : Leaf 80 where
  rectangle := ⟨(497/1600),(1989/6400),(8561/12800),(4283/6400)⟩
  data := momentData0074
  roots := ![28538645278135884724,360917684794764890,1275385688803429589231,7864545853828965535,9530830557331928109]
  phase_lower := by decide +kernel
  phase_upper := by decide +kernel
  accepted := by decide +kernel

def leaf1259 : Leaf 80 where
  rectangle := ⟨(497/1600),(1989/6400),(2139/3200),(8561/12800)⟩
  data := momentData0074
  roots := ![27428533930106206489,361255848445500024,1275388798043855136998,7864545853828965535,9530830557331928109]
  phase_lower := by decide +kernel
  phase_upper := by decide +kernel
  accepted := by decide +kernel

def leaf1260 : Leaf 80 where
  rectangle := ⟨(199/640),(249/800),(4273/6400),(2139/3200)⟩
  data := momentData0076
  roots := ![50504388086932120678,872433312353401510,1516828945349855254251,9853821294606907486,6695243684776010341]
  phase_lower := by decide +kernel
  phase_upper := by decide +kernel
  accepted := by decide +kernel

def leaf1261 : Leaf 80 where
  rectangle := ⟨(199/640),(249/800),(1067/1600),(4273/6400)⟩
  data := momentData0076
  roots := ![49165102380236419524,871833807575089097,1516843825255432559747,9853821294606907486,6695243684776010341]
  phase_lower := by decide +kernel
  phase_upper := by decide +kernel
  accepted := by decide +kernel

def leaf1262 : Leaf 80 where
  rectangle := ⟨(1989/6400),(199/640),(4273/6400),(2139/3200)⟩
  data := momentData0077
  roots := ![38854237779419702106,313917381033575247,1515608242378986502468,11699929420309520288,6705813842751180455]
  phase_lower := by decide +kernel
  phase_upper := by decide +kernel
  accepted := by decide +kernel

def leaf1263 : Leaf 80 where
  rectangle := ⟨(497/1600),(1989/6400),(8551/12800),(2139/3200)⟩
  data := momentData0077
  roots := ![32851654263541088237,774386612004982000,1511537772552997212123,11699957095576369608,6705813767409357883]
  phase_lower := by decide +kernel
  phase_upper := by decide +kernel
  accepted := by decide +kernel

def leaf1264 : Leaf 80 where
  rectangle := ⟨(497/1600),(1989/6400),(4273/6400),(8551/12800)⟩
  data := momentData0077
  roots := ![28035241558952761574,774672243165930345,1511541507650512457259,11699957095576369608,6705813767409357883]
  phase_lower := by decide +kernel
  phase_upper := by decide +kernel
  accepted := by decide +kernel

def leaf1265 : Leaf 80 where
  rectangle := ⟨(497/1600),(199/640),(1067/1600),(4273/6400)⟩
  data := momentData0077
  roots := ![49329379257569394630,877535856496948444,1515623110383318608103,11699959398752151740,6705813844609329028]
  phase_lower := by decide +kernel
  phase_upper := by decide +kernel
  accepted := by decide +kernel

def leaf1266 : Leaf 80 where
  rectangle := ⟨(1987/6400),(497/1600),(8571/12800),(67/100)⟩
  data := momentData0079
  roots := ![30801929646470537957,341854319479785181,595067311258423092597,23045775641863315519,12188652223079768034]
  phase_lower := by decide +kernel
  phase_upper := by decide +kernel
  accepted := by decide +kernel

def leaf1267 : Leaf 80 where
  rectangle := ⟨(1987/6400),(497/1600),(4283/6400),(8571/12800)⟩
  data := momentData0079
  roots := ![29793978793362153965,342010562636623820,595068749785086187483,23045775641863315519,12188652223079768034]
  phase_lower := by decide +kernel
  phase_upper := by decide +kernel
  accepted := by decide +kernel

def leaf1268 : Leaf 80 where
  rectangle := ⟨(993/3200),(1987/6400),(8571/12800),(67/100)⟩
  data := momentData0080
  roots := ![31354551589886198886,382460762929261630,591948727037848122586,23276913118079305438,12194933237770479501]
  phase_lower := by decide +kernel
  phase_upper := by decide +kernel
  accepted := by decide +kernel

def leaf1269 : Leaf 80 where
  rectangle := ⟨(993/3200),(1987/6400),(4283/6400),(8571/12800)⟩
  data := momentData0080
  roots := ![30334518043007544436,382558955530946308,591950157880598086971,23276913118079305438,12194933237770479501]
  phase_lower := by decide +kernel
  phase_upper := by decide +kernel
  accepted := by decide +kernel

def leaf1270 : Leaf 80 where
  rectangle := ⟨(1987/6400),(497/1600),(8561/12800),(4283/6400)⟩
  data := momentData0081
  roots := ![28213696008944169827,360725127612680577,1274545440652736098719,7922866538128093061,9533285282113505855]
  phase_lower := by decide +kernel
  phase_upper := by decide +kernel
  accepted := by decide +kernel

def leaf1271 : Leaf 80 where
  rectangle := ⟨(1987/6400),(497/1600),(2139/3200),(8561/12800)⟩
  data := momentData0081
  roots := ![27381014520860549791,361031016346663660,1274548547827118189664,7922866538128093061,9533285282113505855]
  phase_lower := by decide +kernel
  phase_upper := by decide +kernel
  accepted := by decide +kernel

def leaf1272 : Leaf 80 where
  rectangle := ⟨(993/3200),(1987/6400),(8561/12800),(4283/6400)⟩
  data := momentData0081
  roots := ![33826548505099559131,1059135596656214199,1274531096561433553232,7922885618244482840,9533285203976790962]
  phase_lower := by decide +kernel
  phase_upper := by decide +kernel
  accepted := by decide +kernel

def leaf1273 : Leaf 80 where
  rectangle := ⟨(993/3200),(1987/6400),(2139/3200),(8561/12800)⟩
  data := momentData0081
  roots := ![28058980790739201932,1059892820905190418,1274534203668674213084,7922885618244482840,9533285203976790962]
  phase_lower := by decide +kernel
  phase_upper := by decide +kernel
  accepted := by decide +kernel

def leaf1274 : Leaf 80 where
  rectangle := ⟨(397/1280),(993/3200),(8571/12800),(67/100)⟩
  data := momentData0083
  roots := ![31414384393712751805,392113751561842061,588540630462216681578,23529475807200471877,12201669329340452122]
  phase_lower := by decide +kernel
  phase_upper := by decide +kernel
  accepted := by decide +kernel

def leaf1275 : Leaf 80 where
  rectangle := ⟨(397/1280),(993/3200),(4283/6400),(8571/12800)⟩
  data := momentData0083
  roots := ![30464127161005878755,392095628179158754,588542052947579610673,23529475807200471877,12201669329340452122]
  phase_lower := by decide +kernel
  phase_upper := by decide +kernel
  accepted := by decide +kernel

def leaf1276 : Leaf 80 where
  rectangle := ⟨(31/100),(397/1280),(8571/12800),(67/100)⟩
  data := momentData0084
  roots := ![30589333520977327400,349266644310551925,585127919297168471633,23782248344877782331,12208429444198865675]
  phase_lower := by decide +kernel
  phase_upper := by decide +kernel
  accepted := by decide +kernel

def leaf1277 : Leaf 80 where
  rectangle := ⟨(31/100),(397/1280),(4283/6400),(8571/12800)⟩
  data := momentData0084
  roots := ![29808421367662166771,349339820184362149,585129333400598499177,23782248344877782331,12208429444198865675]
  phase_lower := by decide +kernel
  phase_upper := by decide +kernel
  accepted := by decide +kernel

def leaf1278 : Leaf 80 where
  rectangle := ⟨(397/1280),(993/3200),(8561/12800),(4283/6400)⟩
  data := momentData0079
  roots := ![31148551926856217374,1812811761282137629,595042399451063993064,23045802830208240193,12188652045309487304]
  phase_lower := by decide +kernel
  phase_upper := by decide +kernel
  accepted := by decide +kernel

def leaf1279 : Leaf 80 where
  rectangle := ⟨(397/1280),(993/3200),(2139/3200),(8561/12800)⟩
  data := momentData0079
  roots := ![37020950935155185592,1813667554023251249,595043820771790027838,23045802830208240193,12188652045309487304]
  phase_lower := by decide +kernel
  phase_upper := by decide +kernel
  accepted := by decide +kernel

end Erdos513.Certificates.ArithmeticA8Data
