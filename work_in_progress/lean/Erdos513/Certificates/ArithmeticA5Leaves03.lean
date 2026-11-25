import Erdos513.Certificates.ArithmeticA5Moments03
import Erdos513.Certificates.ArithmeticA5Moments04

/- Original A5 integer rows with proposed endpoint enclosures. All proof
fields below are checked in the Lean kernel; no external computation is trusted. -/
set_option maxHeartbeats 0
set_option maxRecDepth 300000
set_option Elab.async false

namespace Erdos513.Certificates.ArithmeticA5Data
open ArithmeticA5Certificate ArithmeticRows EndpointInterval
open ArithmeticGroupedMoments

def leaf0192 : Leaf 80 where
  rectangle := ⟨(27/200),(7/50),(49/80),(5/8)⟩
  data := momentData0055
  roots := ![648244296074002019529,6197018233536007608,32462004350804375,374919724538813418226,11525053712069293334]
  phase_lower := by decide +kernel
  phase_upper := by decide +kernel
  accepted := by decide +kernel

def leaf0193 : Leaf 80 where
  rectangle := ⟨(27/200),(7/50),(3/5),(49/80)⟩
  data := momentData0055
  roots := ![774065602809234149073,5975602738385751849,32462004350804375,374919724538813418226,11525053712069293334]
  phase_lower := by decide +kernel
  phase_upper := by decide +kernel
  accepted := by decide +kernel

def leaf0194 : Leaf 80 where
  rectangle := ⟨(13/100),(27/200),(49/80),(5/8)⟩
  data := momentData0056
  roots := ![643566487262274110597,5827513051354210834,42810504907509650,374831284585903855235,11531900522618832449]
  phase_lower := by decide +kernel
  phase_upper := by decide +kernel
  accepted := by decide +kernel

def leaf0195 : Leaf 80 where
  rectangle := ⟨(13/100),(27/200),(3/5),(49/80)⟩
  data := momentData0056
  roots := ![767941177248542583913,5632403364920720506,42810504907509650,374831284585903855235,11531900522618832449]
  phase_lower := by decide +kernel
  phase_upper := by decide +kernel
  accepted := by decide +kernel

def leaf0196 : Leaf 80 where
  rectangle := ⟨(1/8),(13/100),(51/80),(13/20)⟩
  data := momentData0054
  roots := ![167030993300806172175,14003970442943865345,328445092006721152627,359545105767066151926,11372133348921853927]
  phase_lower := by decide +kernel
  phase_upper := by decide +kernel
  accepted := by decide +kernel

def leaf0197 : Leaf 80 where
  rectangle := ⟨(1/8),(13/100),(5/8),(51/80)⟩
  data := momentData0054
  roots := ![485799815228986783948,10287431036370625089,328445092006721152627,359545105767066151926,11372133348921853927]
  phase_lower := by decide +kernel
  phase_upper := by decide +kernel
  accepted := by decide +kernel

def leaf0198 : Leaf 80 where
  rectangle := ⟨(3/25),(1/8),(51/80),(13/20)⟩
  data := momentData0058
  roots := ![618261753386146066431,4992908882283702887,693332734096030424620,335778932706660877128,10969652128906216572]
  phase_lower := by decide +kernel
  phase_upper := by decide +kernel
  accepted := by decide +kernel

def leaf0199 : Leaf 80 where
  rectangle := ⟨(3/25),(1/8),(5/8),(51/80)⟩
  data := momentData0058
  roots := ![743283876296501335432,4884130787577507580,693332734096030424620,335778932706660877128,10969652128906216572]
  phase_lower := by decide +kernel
  phase_upper := by decide +kernel
  accepted := by decide +kernel

def leaf0200 : Leaf 80 where
  rectangle := ⟨(1/8),(13/100),(49/80),(5/8)⟩
  data := momentData0059
  roots := ![634512655039381472749,5429000082936169245,167592085556197911466,366099984867798585502,11434061792249498657]
  phase_lower := by decide +kernel
  phase_upper := by decide +kernel
  accepted := by decide +kernel

def leaf0201 : Leaf 80 where
  rectangle := ⟨(1/8),(13/100),(3/5),(49/80)⟩
  data := momentData0059
  roots := ![757366463205735859748,5238097215929496578,167592085556197911466,366099984867798585502,11434061792249498657]
  phase_lower := by decide +kernel
  phase_upper := by decide +kernel
  accepted := by decide +kernel

def leaf0202 : Leaf 80 where
  rectangle := ⟨(3/25),(1/8),(49/80),(5/8)⟩
  data := momentData0059
  roots := ![481357775041380308863,11666658599878827608,167589813514580288382,366099995664912054924,11434061766951535649]
  phase_lower := by decide +kernel
  phase_upper := by decide +kernel
  accepted := by decide +kernel

def leaf0203 : Leaf 80 where
  rectangle := ⟨(3/25),(1/8),(3/5),(49/80)⟩
  data := momentData0059
  roots := ![580062845156401557019,11394780533467862246,167589813514580288382,366099995664912054924,11434061766951535649]
  phase_lower := by decide +kernel
  phase_upper := by decide +kernel
  accepted := by decide +kernel

def leaf0204 : Leaf 80 where
  rectangle := ⟨(119/800),(3/20),(21/32),(33/50)⟩
  data := momentData0063
  roots := ![279479729329585984878,20917830869491198505,1604997160819064171154,312043323703369817721,12227391513205128493]
  phase_lower := by decide +kernel
  phase_upper := by decide +kernel
  accepted := by decide +kernel

def leaf0205 : Leaf 80 where
  rectangle := ⟨(119/800),(3/20),(261/400),(21/32)⟩
  data := momentData0063
  roots := ![332652920692413947917,74932183002064026726,1604997160819064171154,312043323703369817721,12227391513205128493]
  phase_lower := by decide +kernel
  phase_upper := by decide +kernel
  accepted := by decide +kernel

def leaf0206 : Leaf 80 where
  rectangle := ⟨(59/400),(119/800),(21/32),(33/50)⟩
  data := momentData0063
  roots := ![234196460387202964391,17854841007664488631,1605008432124493927370,312043318860489973145,12227391495641116986]
  phase_lower := by decide +kernel
  phase_upper := by decide +kernel
  accepted := by decide +kernel

def leaf0207 : Leaf 80 where
  rectangle := ⟨(59/400),(119/800),(261/400),(21/32)⟩
  data := momentData0063
  roots := ![259183381362214873489,71860254839512198082,1605008432124493927370,312043318860489973145,12227391495641116986]
  phase_lower := by decide +kernel
  phase_upper := by decide +kernel
  accepted := by decide +kernel

def leaf0208 : Leaf 80 where
  rectangle := ⟨(59/400),(3/20),(129/200),(261/400)⟩
  data := momentData0062
  roots := ![566194215078002766696,91434766746927825120,1046939636814084421751,342274006588446709106,11975863727908523940]
  phase_lower := by decide +kernel
  phase_upper := by decide +kernel
  accepted := by decide +kernel

def leaf0209 : Leaf 80 where
  rectangle := ⟨(29/200),(59/400),(261/400),(21/32)⟩
  data := momentData0063
  roots := ![192084961202647442402,69016986625256555582,1605030133696559581854,312043314179639632680,12227391478799847321]
  phase_lower := by decide +kernel
  phase_upper := by decide +kernel
  accepted := by decide +kernel

def leaf0210 : Leaf 80 where
  rectangle := ⟨(29/200),(59/400),(21/32),(33/50)⟩
  data := momentData0063
  roots := ![202716995261143014920,15028605456279558136,1605030133696559581854,312043314179639632680,12227391478799847321]
  phase_lower := by decide +kernel
  phase_upper := by decide +kernel
  accepted := by decide +kernel

def leaf0211 : Leaf 80 where
  rectangle := ⟨(29/200),(59/400),(129/200),(261/400)⟩
  data := momentData0062
  roots := ![431220247186320086730,85303894530967230960,1046961173557600922705,342274002784685771566,11975863692239456216]
  phase_lower := by decide +kernel
  phase_upper := by decide +kernel
  accepted := by decide +kernel

def leaf0212 : Leaf 80 where
  rectangle := ⟨(59/400),(3/20),(51/80),(129/200)⟩
  data := momentData0064
  roots := ![386276701161937959248,3818398453169112967,62203707542126234625,374531819316053053959,11581133603746459693]
  phase_lower := by decide +kernel
  phase_upper := by decide +kernel
  accepted := by decide +kernel

def leaf0213 : Leaf 80 where
  rectangle := ⟨(59/400),(3/20),(63/100),(51/80)⟩
  data := momentData0064
  roots := ![459861911657269541512,3757574055470249280,62203707542126234625,374531819316053053959,11581133603746459693]
  phase_lower := by decide +kernel
  phase_upper := by decide +kernel
  accepted := by decide +kernel

def leaf0214 : Leaf 80 where
  rectangle := ⟨(29/200),(59/400),(51/80),(129/200)⟩
  data := momentData0065
  roots := ![383565900814277366258,3744192131429172461,305969202621472383103,362398082312824018686,11465970442492048853]
  phase_lower := by decide +kernel
  phase_upper := by decide +kernel
  accepted := by decide +kernel

def leaf0215 : Leaf 80 where
  rectangle := ⟨(29/200),(59/400),(63/100),(51/80)⟩
  data := momentData0065
  roots := ![456865872748620518705,3686324247803047100,305969202621472383103,362398082312824018686,11465970442492048853]
  phase_lower := by decide +kernel
  phase_upper := by decide +kernel
  accepted := by decide +kernel

def leaf0216 : Leaf 80 where
  rectangle := ⟨(57/400),(29/200),(261/400),(33/50)⟩
  data := momentData0067
  roots := ![470096468116755234447,30532660847741982534,1016723699690665716967,342655949562855888427,12138173133466327638]
  phase_lower := by decide +kernel
  phase_upper := by decide +kernel
  accepted := by decide +kernel

def leaf0217 : Leaf 80 where
  rectangle := ⟨(57/400),(29/200),(129/200),(261/400)⟩
  data := momentData0067
  roots := ![562554917173267136519,107684632867128051615,1016723699690665716967,342655949562855888427,12138173133466327638]
  phase_lower := by decide +kernel
  phase_upper := by decide +kernel
  accepted := by decide +kernel

def leaf0218 : Leaf 80 where
  rectangle := ⟨(7/50),(57/400),(261/400),(33/50)⟩
  data := momentData0067
  roots := ![384852941156202979180,24824572877824340140,1016743173983505592811,342655946273477283438,12138173103566656121]
  phase_lower := by decide +kernel
  phase_upper := by decide +kernel
  accepted := by decide +kernel

def leaf0219 : Leaf 80 where
  rectangle := ⟨(7/50),(57/400),(129/200),(261/400)⟩
  data := momentData0067
  roots := ![432333857508085129682,101956985093805832897,1016743173983505592811,342655946273477283438,12138173103566656121]
  phase_lower := by decide +kernel
  phase_upper := by decide +kernel
  accepted := by decide +kernel

def leaf0220 : Leaf 80 where
  rectangle := ⟨(57/400),(29/200),(51/80),(129/200)⟩
  data := momentData0065
  roots := ![295289673911835475817,8454365908671807090,305974694414800595404,362398087969015248375,11465970413314064993]
  phase_lower := by decide +kernel
  phase_upper := by decide +kernel
  accepted := by decide +kernel

def leaf0221 : Leaf 80 where
  rectangle := ⟨(57/400),(29/200),(63/100),(51/80)⟩
  data := momentData0065
  roots := ![342806415503841657002,8364310777469653727,305974694414800595404,362398087969015248375,11465970413314064993]
  phase_lower := by decide +kernel
  phase_upper := by decide +kernel
  accepted := by decide +kernel

def leaf0222 : Leaf 80 where
  rectangle := ⟨(7/50),(57/400),(51/80),(129/200)⟩
  data := momentData0065
  roots := ![212698072906154214792,13703719788634342556,305979903150799019019,362398093241906858015,11465970386545925809]
  phase_lower := by decide +kernel
  phase_upper := by decide +kernel
  accepted := by decide +kernel

def leaf0223 : Leaf 80 where
  rectangle := ⟨(7/50),(57/400),(63/100),(51/80)⟩
  data := momentData0065
  roots := ![230695768447840041909,13582924079576592016,305979903150799019019,362398093241906858015,11465970386545925809]
  phase_lower := by decide +kernel
  phase_upper := by decide +kernel
  accepted := by decide +kernel

def leaf0224 : Leaf 80 where
  rectangle := ⟨(59/400),(3/20),(249/400),(63/100)⟩
  data := momentData0069
  roots := ![384213845833541056922,3710028095461275219,30111923374760166,375816378854921391946,11573921037558627260]
  phase_lower := by decide +kernel
  phase_upper := by decide +kernel
  accepted := by decide +kernel

def leaf0225 : Leaf 80 where
  rectangle := ⟨(59/400),(3/20),(123/200),(249/400)⟩
  data := momentData0069
  roots := ![456776800629332680493,3636752072320771151,30111923374760166,375816378854921391946,11573921037558627260]
  phase_lower := by decide +kernel
  phase_upper := by decide +kernel
  accepted := by decide +kernel

def leaf0226 : Leaf 80 where
  rectangle := ⟨(29/200),(59/400),(249/400),(63/100)⟩
  data := momentData0070
  roots := ![381265193924814009320,3685602728253214850,216448775512662507647,365900253400276222411,11494895757812838582]
  phase_lower := by decide +kernel
  phase_upper := by decide +kernel
  accepted := by decide +kernel

def leaf0227 : Leaf 80 where
  rectangle := ⟨(29/200),(59/400),(123/200),(249/400)⟩
  data := momentData0070
  roots := ![452369691756869380388,3620139116319888621,216448775512662507647,365900253400276222411,11494895757812838582]
  phase_lower := by decide +kernel
  phase_upper := by decide +kernel
  accepted := by decide +kernel

def leaf0228 : Leaf 80 where
  rectangle := ⟨(29/200),(3/20),(3/5),(123/200)⟩
  data := momentData0068
  roots := ![921441085328300088505,6995192280708894381,35947624867975756,375511574402603490587,11576026577716152079]
  phase_lower := by decide +kernel
  phase_upper := by decide +kernel
  accepted := by decide +kernel

def leaf0229 : Leaf 80 where
  rectangle := ⟨(57/400),(29/200),(123/200),(63/100)⟩
  data := momentData0070
  roots := ![563955479538780565559,8077765943288253143,216448543389852239866,365900262851978384161,11494895732738311767]
  phase_lower := by decide +kernel
  phase_upper := by decide +kernel
  accepted := by decide +kernel

def leaf0230 : Leaf 80 where
  rectangle := ⟨(7/50),(57/400),(123/200),(63/100)⟩
  data := momentData0070
  roots := ![456887362442628493618,13155868792880254943,216448320707641435147,365900271663172842762,11494895709734647867]
  phase_lower := by decide +kernel
  phase_upper := by decide +kernel
  accepted := by decide +kernel

def leaf0231 : Leaf 80 where
  rectangle := ⟨(7/50),(29/200),(3/5),(123/200)⟩
  data := momentData0071
  roots := ![913707146046846841653,6573699791041363943,40834427047651889,375129110419299161327,11543902999398092282]
  phase_lower := by decide +kernel
  phase_upper := by decide +kernel
  accepted := by decide +kernel

def leaf0232 : Leaf 80 where
  rectangle := ⟨(119/800),(3/20),(147/200),(37/50)⟩
  data := momentData0074
  roots := ![1252365658689940936423,0,6811440441795252515093,3661652707755125294,20001050381935496096]
  phase_lower := by decide +kernel
  phase_upper := by decide +kernel
  accepted := by decide +kernel

def leaf0233 : Leaf 80 where
  rectangle := ⟨(119/800),(3/20),(73/100),(147/200)⟩
  data := momentData0074
  roots := ![823511943298637566032,73140649344289765661,6811440441795252515093,3661652707755125294,20001050381935496096]
  phase_lower := by decide +kernel
  phase_upper := by decide +kernel
  accepted := by decide +kernel

def leaf0234 : Leaf 80 where
  rectangle := ⟨(59/400),(119/800),(147/200),(37/50)⟩
  data := momentData0075
  roots := ![820061595178847744491,69444963482865828382,6842020385071107629561,1296148958329910189,20032652365659460237]
  phase_lower := by decide +kernel
  phase_upper := by decide +kernel
  accepted := by decide +kernel

def leaf0235 : Leaf 80 where
  rectangle := ⟨(59/400),(119/800),(73/100),(147/200)⟩
  data := momentData0075
  roots := ![981104169002467104795,305668350442558857534,6842020385071107629561,1296148958329910189,20032652365659460237]
  phase_lower := by decide +kernel
  phase_upper := by decide +kernel
  accepted := by decide +kernel

def leaf0236 : Leaf 80 where
  rectangle := ⟨(119/800),(3/20),(29/40),(73/100)⟩
  data := momentData0073
  roots := ![1247462790241550628433,0,6739395587747799142923,846643944272008,19743695537045904318]
  phase_lower := by decide +kernel
  phase_upper := by decide +kernel
  accepted := by decide +kernel

def leaf0237 : Leaf 80 where
  rectangle := ⟨(119/800),(3/20),(18/25),(29/40)⟩
  data := momentData0073
  roots := ![850113702180100109749,83260562853960069700,6739395587747799142923,846643944272008,19743695537045904318]
  phase_lower := by decide +kernel
  phase_upper := by decide +kernel
  accepted := by decide +kernel

def leaf0238 : Leaf 80 where
  rectangle := ⟨(59/400),(119/800),(29/40),(73/100)⟩
  data := momentData0073
  roots := ![1257385171342316466876,0,6739395354892172163258,813045543630195,19743695558039802913]
  phase_lower := by decide +kernel
  phase_upper := by decide +kernel
  accepted := by decide +kernel

def leaf0239 : Leaf 80 where
  rectangle := ⟨(59/400),(119/800),(18/25),(29/40)⟩
  data := momentData0073
  roots := ![828553921051541075327,82258746323953321860,6739395354892172163258,813045543630195,19743695558039802913]
  phase_lower := by decide +kernel
  phase_upper := by decide +kernel
  accepted := by decide +kernel

def leaf0240 : Leaf 80 where
  rectangle := ⟨(117/800),(59/400),(147/200),(37/50)⟩
  data := momentData0075
  roots := ![835863873674064038539,68926121181164163957,6842019535753779263330,1296175468048870487,20032652384708021385]
  phase_lower := by decide +kernel
  phase_upper := by decide +kernel
  accepted := by decide +kernel

def leaf0241 : Leaf 80 where
  rectangle := ⟨(117/800),(59/400),(73/100),(147/200)⟩
  data := momentData0075
  roots := ![896712623235243227737,305095495219042455693,6842019535753779263330,1296175468048870487,20032652384708021385]
  phase_lower := by decide +kernel
  phase_upper := by decide +kernel
  accepted := by decide +kernel

def leaf0242 : Leaf 80 where
  rectangle := ⟨(29/200),(117/800),(73/100),(147/200)⟩
  data := momentData0075
  roots := ![813030576965407250299,304532077658787975583,6842018707663398927996,1296201086203054321,20032652402959690265]
  phase_lower := by decide +kernel
  phase_upper := by decide +kernel
  accepted := by decide +kernel

def leaf0243 : Leaf 80 where
  rectangle := ⟨(29/200),(117/800),(147/200),(37/50)⟩
  data := momentData0075
  roots := ![857028317189459260784,68415805148978912314,6842018707663398927996,1296201086203054321,20032652402959690265]
  phase_lower := by decide +kernel
  phase_upper := by decide +kernel
  accepted := by decide +kernel

def leaf0244 : Leaf 80 where
  rectangle := ⟨(117/800),(59/400),(29/40),(73/100)⟩
  data := momentData0073
  roots := ![1267220201940434313224,0,6739395127654043905487,780633897881872,19743695578162752033]
  phase_lower := by decide +kernel
  phase_upper := by decide +kernel
  accepted := by decide +kernel

def leaf0245 : Leaf 80 where
  rectangle := ⟨(117/800),(59/400),(18/25),(29/40)⟩
  data := momentData0073
  roots := ![823198434777422774323,81273468895482916248,6739395127654043905487,780633897881872,19743695578162752033]
  phase_lower := by decide +kernel
  phase_upper := by decide +kernel
  accepted := by decide +kernel

def leaf0246 : Leaf 80 where
  rectangle := ⟨(29/200),(117/800),(29/40),(73/100)⟩
  data := momentData0073
  roots := ![1276967882035904167481,0,6739394905942428675700,749380698078892,19743695597443867012]
  phase_lower := by decide +kernel
  phase_upper := by decide +kernel
  accepted := by decide +kernel

def leaf0247 : Leaf 80 where
  rectangle := ⟨(29/200),(117/800),(18/25),(29/40)⟩
  data := momentData0073
  roots := ![830514013640787409614,80304592930108095403,6739394905942428675700,749380698078892,19743695597443867012]
  phase_lower := by decide +kernel
  phase_upper := by decide +kernel
  accepted := by decide +kernel

def leaf0248 : Leaf 80 where
  rectangle := ⟨(119/800),(3/20),(143/200),(18/25)⟩
  data := momentData0076
  roots := ![826858858625260930573,84409718675018917157,6727296499941933103739,386154056330329,19715448713461827330]
  phase_lower := by decide +kernel
  phase_upper := by decide +kernel
  accepted := by decide +kernel

def leaf0249 : Leaf 80 where
  rectangle := ⟨(119/800),(3/20),(71/100),(143/200)⟩
  data := momentData0076
  roots := ![988420701896731428586,350169493639734764448,6727296499941933103739,386154056330329,19715448713461827330]
  phase_lower := by decide +kernel
  phase_upper := by decide +kernel
  accepted := by decide +kernel

def leaf0250 : Leaf 80 where
  rectangle := ⟨(59/400),(119/800),(143/200),(18/25)⟩
  data := momentData0076
  roots := ![825759823472695554488,83283501534324119051,6727296358084938279477,418495271673876,19715448734380274922]
  phase_lower := by decide +kernel
  phase_upper := by decide +kernel
  accepted := by decide +kernel

def leaf0251 : Leaf 80 where
  rectangle := ⟨(59/400),(119/800),(71/100),(143/200)⟩
  data := momentData0076
  roots := ![893010681888385855360,348990458111181305525,6727296358084938279477,418495271673876,19715448734380274922]
  phase_lower := by decide +kernel
  phase_upper := by decide +kernel
  accepted := by decide +kernel

def leaf0252 : Leaf 80 where
  rectangle := ⟨(119/800),(3/20),(141/200),(71/100)⟩
  data := momentData0072
  roots := ![1289446561381593320313,0,6663053961249638077400,1032633646415918492,19582972134184632283]
  phase_lower := by decide +kernel
  phase_upper := by decide +kernel
  accepted := by decide +kernel

def leaf0253 : Leaf 80 where
  rectangle := ⟨(119/800),(3/20),(7/10),(141/200)⟩
  data := momentData0072
  roots := ![982004448075301963628,98973248268931277407,6663053961249638077400,1032633646415918492,19582972134184632283]
  phase_lower := by decide +kernel
  phase_upper := by decide +kernel
  accepted := by decide +kernel

def leaf0254 : Leaf 80 where
  rectangle := ⟨(59/400),(119/800),(141/200),(71/100)⟩
  data := momentData0072
  roots := ![1284127707907956869166,0,6663054819849476815864,1032644779126368699,19582972154175057545]
  phase_lower := by decide +kernel
  phase_upper := by decide +kernel
  accepted := by decide +kernel

def leaf0255 : Leaf 80 where
  rectangle := ⟨(59/400),(119/800),(7/10),(141/200)⟩
  data := momentData0072
  roots := ![922861771391050852753,97436092362075539094,6663054819849476815864,1032644779126368699,19582972154175057545]
  phase_lower := by decide +kernel
  phase_upper := by decide +kernel
  accepted := by decide +kernel

end Erdos513.Certificates.ArithmeticA5Data
