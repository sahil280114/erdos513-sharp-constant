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

def leaf0192 : Leaf 80 where
  rectangle := ⟨(8179/25600),(8/25),(577/800),(289/400)⟩
  data := momentData0002
  roots := ![6002178037791597135683,-22431247729431143531,1128316924126198010,693744872843513282481,48374790423060731417]
  phase_lower := by decide +kernel
  phase_upper := by decide +kernel
  accepted := by decide +kernel

def leaf0193 : Leaf 80 where
  rectangle := ⟨(8179/25600),(8/25),(18/25),(577/800)⟩
  data := momentData0003
  roots := ![212434671621261574544,2015380906816609880,60851345692493984,251388099955872660409,32886049755123831849]
  phase_lower := by decide +kernel
  phase_upper := by decide +kernel
  accepted := by decide +kernel

def leaf0194 : Leaf 80 where
  rectangle := ⟨(4083/12800),(8179/25600),(18/25),(289/400)⟩
  data := momentData0003
  roots := ![430575216000801830515,5631450301162553436,86233880131733122,251388342858002367173,32886049610700958127]
  phase_lower := by decide +kernel
  phase_upper := by decide +kernel
  accepted := by decide +kernel

def leaf0195 : Leaf 80 where
  rectangle := ⟨(407/1280),(4083/12800),(18/25),(29/40)⟩
  data := momentData0003
  roots := ![906386438763339088435,13100585080813876901,161662916130800919,251388863629249516549,32886049467657266591]
  phase_lower := by decide +kernel
  phase_upper := by decide +kernel
  accepted := by decide +kernel

def leaf0196 : Leaf 80 where
  rectangle := ⟨(1011/3200),(407/1280),(18/25),(73/100)⟩
  data := momentData0003
  roots := ![1854957973530704723322,28206149487845783994,324065450347870108,251389884648268071451,32886049184953773404]
  phase_lower := by decide +kernel
  phase_upper := by decide +kernel
  accepted := by decide +kernel

def leaf0197 : Leaf 80 where
  rectangle := ⟨(499/1600),(1011/3200),(18/25),(37/50)⟩
  data := momentData0003
  roots := ![3739802052839212488999,59017682822015091046,665554426490661292,251391846446339632749,32886048632883671863]
  phase_lower := by decide +kernel
  phase_upper := by decide +kernel
  accepted := by decide +kernel

def leaf0198 : Leaf 80 where
  rectangle := ⟨(243/800),(499/1600),(37/50),(19/25)⟩
  data := momentData0003
  roots := ![5689796025249754477814,116507765878786901916,1301068258964537223,251395463556769240179,32886047580530724970]
  phase_lower := by decide +kernel
  phase_upper := by decide +kernel
  accepted := by decide +kernel

def leaf0199 : Leaf 80 where
  rectangle := ⟨(197/640),(499/1600),(18/25),(37/50)⟩
  data := momentData0003
  roots := ![4064927435956872390923,87684707720002475033,971786385787820886,251393557674234613790,32886047578983764614]
  phase_lower := by decide +kernel
  phase_upper := by decide +kernel
  accepted := by decide +kernel

def leaf0200 : Leaf 80 where
  rectangle := ⟨(243/800),(197/640),(73/100),(37/50)⟩
  data := momentData0003
  roots := ![3482911565086818809508,112476313823242087745,1222630874367013924,251395180726016808336,32886046591533017639]
  phase_lower := by decide +kernel
  phase_upper := by decide +kernel
  accepted := by decide +kernel

def leaf0201 : Leaf 80 where
  rectangle := ⟨(243/800),(197/640),(18/25),(73/100)⟩
  data := momentData0003
  roots := ![2988805570238067022365,112542121827151664446,1224903222406944104,251395180726016808336,32886046591533017639]
  phase_lower := by decide +kernel
  phase_upper := by decide +kernel
  accepted := by decide +kernel

def leaf0202 : Leaf 80 where
  rectangle := ⟨(473/1600),(243/800),(37/50),(19/25)⟩
  data := momentData0003
  roots := ![6398680826979976193564,169893630542706430449,1857586857595490333,251398430323075301583,32886045668488716853]
  phase_lower := by decide +kernel
  phase_upper := by decide +kernel
  accepted := by decide +kernel

def leaf0203 : Leaf 80 where
  rectangle := ⟨(959/3200),(243/800),(73/100),(37/50)⟩
  data := momentData0003
  roots := ![3822423567441905143393,138904733610390118325,1498314903381661074,251396719053130698099,32886045667136626774]
  phase_lower := by decide +kernel
  phase_upper := by decide +kernel
  accepted := by decide +kernel

def leaf0204 : Leaf 80 where
  rectangle := ⟨(959/3200),(243/800),(18/25),(73/100)⟩
  data := momentData0003
  roots := ![3306139714700649643335,138993150969918421354,1503148422426939816,251396719053130698099,32886045667136626774]
  phase_lower := by decide +kernel
  phase_upper := by decide +kernel
  accepted := by decide +kernel

def leaf0205 : Leaf 80 where
  rectangle := ⟨(473/1600),(959/3200),(73/100),(37/50)⟩
  data := momentData0003
  roots := ![4157312566874763999412,164626377108904348472,1763515431625135118,251398176015859062101,32886044802531465210]
  phase_lower := by decide +kernel
  phase_upper := by decide +kernel
  accepted := by decide +kernel

def leaf0206 : Leaf 80 where
  rectangle := ⟨(473/1600),(959/3200),(18/25),(29/40)⟩
  data := momentData0003
  roots := ![2918535256165570967467,162423024422559597193,1735503851767624921,251398176015859062101,32886044802531465210]
  phase_lower := by decide +kernel
  phase_upper := by decide +kernel
  accepted := by decide +kernel

def leaf0207 : Leaf 80 where
  rectangle := ⟨(473/1600),(959/3200),(29/40),(73/100)⟩
  data := momentData0003
  roots := ![3183255397505831997424,162403608691124591069,1733193987166650936,251398176015859062101,32886044802531465210]
  phase_lower := by decide +kernel
  phase_upper := by decide +kernel
  accepted := by decide +kernel

def leaf0208 : Leaf 80 where
  rectangle := ⟨(23/80),(473/1600),(37/50),(19/25)⟩
  data := momentData0002
  roots := ![5387681978670516729474,-9658013040258339358,705960974164791012,693745936151223261413,48374791326109618453]
  phase_lower := by decide +kernel
  phase_upper := by decide +kernel
  accepted := by decide +kernel

def leaf0209 : Leaf 80 where
  rectangle := ⟨(933/3200),(473/1600),(73/100),(37/50)⟩
  data := momentData0003
  roots := ![4487578563385395377567,189650588604132681141,2018919569666153990,251399554884532640591,32886043994582756696]
  phase_lower := by decide +kernel
  phase_upper := by decide +kernel
  accepted := by decide +kernel

def leaf0210 : Leaf 80 where
  rectangle := ⟨(1879/6400),(473/1600),(29/40),(73/100)⟩
  data := momentData0003
  roots := ![3201487365528697796932,174265779733648568021,1856942425515712466,251398756212754603274,32886043993962524101]
  phase_lower := by decide +kernel
  phase_upper := by decide +kernel
  accepted := by decide +kernel

def leaf0211 : Leaf 80 where
  rectangle := ⟨(1879/6400),(473/1600),(18/25),(29/40)⟩
  data := momentData0003
  roots := ![2928877843365847214707,174294245640829806373,1858835133213894725,251398756212754603274,32886043993962524101]
  phase_lower := by decide +kernel
  phase_upper := by decide +kernel
  accepted := by decide +kernel

def leaf0212 : Leaf 80 where
  rectangle := ⟨(933/3200),(1879/6400),(29/40),(73/100)⟩
  data := momentData0003
  roots := ![3361867312121732515259,186530066841232310445,1981275523248289296,251399439307324793970,32886043610310209357]
  phase_lower := by decide +kernel
  phase_upper := by decide +kernel
  accepted := by decide +kernel

def leaf0213 : Leaf 80 where
  rectangle := ⟨(933/3200),(1879/6400),(18/25),(29/40)⟩
  data := momentData0003
  roots := ![3083883101361796658269,186561074171628335935,1983243928753962880,251399439307324793970,32886043610310209357]
  phase_lower := by decide +kernel
  phase_upper := by decide +kernel
  accepted := by decide +kernel

def leaf0214 : Leaf 80 where
  rectangle := ⟨(23/80),(933/3200),(73/100),(37/50)⟩
  data := momentData0002
  roots := ![4358671106487116672714,-9844363812143296813,605030555886009712,693744940703347044115,48374790549735813708]
  phase_lower := by decide +kernel
  phase_upper := by decide +kernel
  accepted := by decide +kernel

def leaf0215 : Leaf 80 where
  rectangle := ⟨(1853/6400),(933/3200),(29/40),(73/100)⟩
  data := momentData0003
  roots := ![3521127041909412788108,198624614370269045337,2103036650654835147,251400103609176215847,32886043239702313452]
  phase_lower := by decide +kernel
  phase_upper := by decide +kernel
  accepted := by decide +kernel

def leaf0216 : Leaf 80 where
  rectangle := ⟨(3719/12800),(933/3200),(18/25),(29/40)⟩
  data := momentData0003
  roots := ![3089717465778965766010,192360517783606322122,2042959774839697572,251399717961934944133,32886043239405431129]
  phase_lower := by decide +kernel
  phase_upper := by decide +kernel
  accepted := by decide +kernel

def leaf0217 : Leaf 80 where
  rectangle := ⟨(1853/6400),(3719/12800),(289/400),(29/40)⟩
  data := momentData0003
  roots := ![2957389494811107065018,196938969454969916518,2081546663081704849,251400048560797287737,32886043058886365579]
  phase_lower := by decide +kernel
  phase_upper := by decide +kernel
  accepted := by decide +kernel

def leaf0218 : Leaf 80 where
  rectangle := ⟨(1853/6400),(3719/12800),(18/25),(289/400)⟩
  data := momentData0003
  roots := ![2816248482654423003296,196947082938897146314,2082057796628737410,251400048560797287737,32886043058886365579]
  phase_lower := by decide +kernel
  phase_upper := by decide +kernel
  accepted := by decide +kernel

def leaf0219 : Leaf 80 where
  rectangle := ⟨(23/80),(1853/6400),(29/40),(73/100)⟩
  data := momentData0002
  roots := ![3849923410330836512155,-9938758328541086132,554333537240424323,693744463355626191895,48374790181321677072]
  phase_lower := by decide +kernel
  phase_upper := by decide +kernel
  accepted := by decide +kernel

def leaf0220 : Leaf 80 where
  rectangle := ⟨(3693/12800),(1853/6400),(289/400),(29/40)⟩
  data := momentData0003
  roots := ![3035572865661750938956,202882102694942784221,2140887603377508744,251400374551109919367,32886042881494966848]
  phase_lower := by decide +kernel
  phase_upper := by decide +kernel
  accepted := by decide +kernel

def leaf0221 : Leaf 80 where
  rectangle := ⟨(3693/12800),(1853/6400),(18/25),(289/400)⟩
  data := momentData0003
  roots := ![2893104876457511615869,202890519634880552070,2141407673533778794,251400374551109919367,32886042881494966848]
  phase_lower := by decide +kernel
  phase_upper := by decide +kernel
  accepted := by decide +kernel

def leaf0222 : Leaf 80 where
  rectangle := ⟨(23/80),(3693/12800),(289/400),(29/40)⟩
  data := momentData0003
  roots := ![3113480638314080089484,208783535431017411585,2199605251499273785,251400695981214768872,32886042707187673127]
  phase_lower := by decide +kernel
  phase_upper := by decide +kernel
  accepted := by decide +kernel

def leaf0223 : Leaf 80 where
  rectangle := ⟨(7373/25600),(3693/12800),(18/25),(289/400)⟩
  data := momentData0003
  roots := ![2896229767118150761210,205714046593926810049,2170160957797348733,251400509163477387787,32886042707044985069]
  phase_lower := by decide +kernel
  phase_upper := by decide +kernel
  accepted := by decide +kernel

def leaf0224 : Leaf 80 where
  rectangle := ⟨(23/80),(7373/25600),(577/800),(289/400)⟩
  data := momentData0003
  roots := ![2830929447281147224882,207888512154991865534,2187860693016139505,251400669498642547321,32886042621035682120]
  phase_lower := by decide +kernel
  phase_upper := by decide +kernel
  accepted := by decide +kernel

def leaf0225 : Leaf 80 where
  rectangle := ⟨(23/80),(7373/25600),(18/25),(577/800)⟩
  data := momentData0003
  roots := ![2759170376786711336712,207890656026146332184,2187992932641820129,251400669498642547321,32886042621035682120]
  phase_lower := by decide +kernel
  phase_upper := by decide +kernel
  accepted := by decide +kernel

def leaf0226 : Leaf 80 where
  rectangle := ⟨(447/1600),(23/80),(37/50),(19/25)⟩
  data := momentData0002
  roots := ![4836445100334368977405,-6721725317310831860,573155911672411735,693745594911746677113,48374791048132888781]
  phase_lower := by decide +kernel
  phase_upper := by decide +kernel
  accepted := by decide +kernel

def leaf0227 : Leaf 80 where
  rectangle := ⟨(907/3200),(23/80),(73/100),(37/50)⟩
  data := momentData0002
  roots := ![4067599009860320716257,-8405521243516336699,538748510045670954,693744819927922066775,48374790458762321089]
  phase_lower := by decide +kernel
  phase_upper := by decide +kernel
  accepted := by decide +kernel

def leaf0228 : Leaf 80 where
  rectangle := ⟨(1827/6400),(23/80),(29/40),(73/100)⟩
  data := momentData0002
  roots := ![3700606970355239473028,-9227042875075800655,521324088506137182,693744415411815628153,48374790147815343568]
  phase_lower := by decide +kernel
  phase_upper := by decide +kernel
  accepted := by decide +kernel

def leaf0229 : Leaf 80 where
  rectangle := ⟨(3667/12800),(23/80),(289/400),(29/40)⟩
  data := momentData0002
  roots := ![3521660212390109756822,-9632030171606493623,512568551610204302,693744208790013134026,48374789988138803711]
  phase_lower := by decide +kernel
  phase_upper := by decide +kernel
  accepted := by decide +kernel

def leaf0230 : Leaf 80 where
  rectangle := ⟨(7347/25600),(23/80),(577/800),(289/400)⟩
  data := momentData0002
  roots := ![3433348553733648575677,-9832994597268242810,508181341908753738,693744104374530885007,48374789907232225877]
  phase_lower := by decide +kernel
  phase_upper := by decide +kernel
  accepted := by decide +kernel

def leaf0231 : Leaf 80 where
  rectangle := ⟨(7347/25600),(23/80),(18/25),(577/800)⟩
  data := momentData0002
  roots := ![3523927862687022666668,-9744121332934131048,514154946978893319,693744104374530885007,48374789907232225877]
  phase_lower := by decide +kernel
  phase_upper := by decide +kernel
  accepted := by decide +kernel

def leaf0232 : Leaf 80 where
  rectangle := ⟨(3667/12800),(7347/25600),(577/800),(289/400)⟩
  data := momentData0002
  roots := ![3395387292178146297573,-9657175977539078410,500008265597379043,693744094787046547415,48374789901152808292]
  phase_lower := by decide +kernel
  phase_upper := by decide +kernel
  accepted := by decide +kernel

def leaf0233 : Leaf 80 where
  rectangle := ⟨(3667/12800),(7347/25600),(18/25),(577/800)⟩
  data := momentData0002
  roots := ![3485653920836599161293,-9569875425323597834,505872531866750313,693744094787046547415,48374789901152808292]
  phase_lower := by decide +kernel
  phase_upper := by decide +kernel
  accepted := by decide +kernel

def leaf0234 : Leaf 80 where
  rectangle := ⟨(1827/6400),(3667/12800),(289/400),(29/40)⟩
  data := momentData0002
  roots := ![3446333415528845812442,-9280651015713026592,496282577659508559,693744188209994969976,48374789974609534297]
  phase_lower := by decide +kernel
  phase_upper := by decide +kernel
  accepted := by decide +kernel

def leaf0235 : Leaf 80 where
  rectangle := ⟨(7321/25600),(3667/12800),(577/800),(289/400)⟩
  data := momentData0002
  roots := ![3357493005980579501567,-9481980100542064124,491878396678309324,693744085265948502301,48374789895125684003]
  phase_lower := by decide +kernel
  phase_upper := by decide +kernel
  accepted := by decide +kernel

def leaf0236 : Leaf 80 where
  rectangle := ⟨(7321/25600),(3667/12800),(18/25),(577/800)⟩
  data := momentData0002
  roots := ![3447447507454032330817,-9396246696716949334,497633903764191562,693744085265948502301,48374789895125684003]
  phase_lower := by decide +kernel
  phase_upper := by decide +kernel
  accepted := by decide +kernel

def leaf0237 : Leaf 80 where
  rectangle := ⟨(1827/6400),(7321/25600),(577/800),(289/400)⟩
  data := momentData0002
  roots := ![3319665695140948187656,-9307405861456688060,483791582604496708,693744075810890794518,48374789889150490644]
  phase_lower := by decide +kernel
  phase_upper := by decide +kernel
  accepted := by decide +kernel

def leaf0238 : Leaf 80 where
  rectangle := ⟨(1827/6400),(7321/25600),(18/25),(577/800)⟩
  data := momentData0002
  roots := ![3409308622539322175239,-9223234052152429955,489438908072128321,693744075810890794518,48374789889150490644]
  phase_lower := by decide +kernel
  phase_upper := by decide +kernel
  accepted := by decide +kernel

def leaf0239 : Leaf 80 where
  rectangle := ⟨(907/3200),(1827/6400),(29/40),(73/100)⟩
  data := momentData0002
  roots := ![3552333101589650884944,-8525418832880021914,489002880769595777,693744368723694326726,48374790115393824182]
  phase_lower := by decide +kernel
  phase_upper := by decide +kernel
  accepted := by decide +kernel

def leaf0240 : Leaf 80 where
  rectangle := ⟨(3641/12800),(1827/6400),(289/400),(29/40)⟩
  data := momentData0002
  roots := ![3371272105585042349920,-8931767579952136909,480168391498417693,693744167909744559479,48374789961308068728]
  phase_lower := by decide +kernel
  phase_upper := by decide +kernel
  accepted := by decide +kernel

def leaf0241 : Leaf 80 where
  rectangle := ⟨(1459/5120),(1827/6400),(577/800),(289/400)⟩
  data := momentData0002
  roots := ![3281905359659252355843,-9133452155462438327,475747671098658194,693744066421528686096,48374789883226865848]
  phase_lower := by decide +kernel
  phase_upper := by decide +kernel
  accepted := by decide +kernel

def leaf0242 : Leaf 80 where
  rectangle := ⟨(1459/5120),(1827/6400),(18/25),(577/800)⟩
  data := momentData0002
  roots := ![3371237266092468694564,-9050836396668284102,481287390464875618,693744066421528686096,48374789883226865848]
  phase_lower := by decide +kernel
  phase_upper := by decide +kernel
  accepted := by decide +kernel

def leaf0243 : Leaf 80 where
  rectangle := ⟨(3641/12800),(1459/5120),(577/800),(289/400)⟩
  data := momentData0002
  roots := ![3244211999535492006129,-8960117877738803034,467746510153275664,693744057097518651883,48374789877354472239]
  phase_lower := by decide +kernel
  phase_upper := by decide +kernel
  accepted := by decide +kernel

def leaf0244 : Leaf 80 where
  rectangle := ⟨(3641/12800),(1459/5120),(18/25),(577/800)⟩
  data := momentData0002
  roots := ![3333233438113471888791,-8879052635302756183,473179196890152278,693744057097518651883,48374789877354472239]
  phase_lower := by decide +kernel
  phase_upper := by decide +kernel
  accepted := by decide +kernel

def leaf0245 : Leaf 80 where
  rectangle := ⟨(907/3200),(3641/12800),(289/400),(29/40)⟩
  data := momentData0002
  roots := ![3296476282558699369255,-8585370969678237552,464224780846012798,693744147886398169832,48374789948231358122]
  phase_lower := by decide +kernel
  phase_upper := by decide +kernel
  accepted := by decide +kernel

def leaf0246 : Leaf 80 where
  rectangle := ⟨(7269/25600),(3641/12800),(577/800),(289/400)⟩
  data := momentData0002
  roots := ![3206585614769667138507,-8787401923465270289,459787948030595878,693744047838518378679,48374789871532934954]
  phase_lower := by decide +kernel
  phase_upper := by decide +kernel
  accepted := by decide +kernel

def leaf0247 : Leaf 80 where
  rectangle := ⟨(7269/25600),(3641/12800),(18/25),(577/800)⟩
  data := momentData0002
  roots := ![3295297138602331757914,-8707881673094090604,465114173569080908,693744047838518378679,48374789871532934954]
  phase_lower := by decide +kernel
  phase_upper := by decide +kernel
  accepted := by decide +kernel

def leaf0248 : Leaf 80 where
  rectangle := ⟨(907/3200),(7269/25600),(577/800),(289/400)⟩
  data := momentData0002
  roots := ![3169026205361777752985,-8615303187821328201,451871833262630474,693744038644186758258,48374789865761904122]
  phase_lower := by decide +kernel
  phase_upper := by decide +kernel
  accepted := by decide +kernel

def leaf0249 : Leaf 80 where
  rectangle := ⟨(907/3200),(7269/25600),(18/25),(577/800)⟩
  data := momentData0002
  roots := ![3257428367559048301940,-8537322415080531770,457092166996187901,693744038644186758258,48374789865761904122]
  phase_lower := by decide +kernel
  phase_upper := by decide +kernel
  accepted := by decide +kernel

def leaf0250 : Leaf 80 where
  rectangle := ⟨(447/1600),(907/3200),(73/100),(37/50)⟩
  data := momentData0002
  roots := ![3780541274054757333167,-7007614198402494403,475184804349191209,693744705165499196001,48374790373397193803]
  phase_lower := by decide +kernel
  phase_upper := by decide +kernel
  accepted := by decide +kernel

def leaf0251 : Leaf 80 where
  rectangle := ⟨(1801/6400),(907/3200),(29/40),(73/100)⟩
  data := momentData0002
  roots := ![3405101804034070747901,-7833814149482718221,457360281161751551,693744323266503742508,48374790084029004241]
  phase_lower := by decide +kernel
  phase_upper := by decide +kernel
  accepted := by decide +kernel

def leaf0252 : Leaf 80 where
  rectangle := ⟨(723/2560),(907/3200),(289/400),(29/40)⟩
  data := momentData0002
  roots := ![3221945946449816870449,-8241452290245741500,448450537713903554,693744128137111832357,48374789935376328610]
  phase_lower := by decide +kernel
  phase_upper := by decide +kernel
  accepted := by decide +kernel

def leaf0253 : Leaf 80 where
  rectangle := ⟨(7243/25600),(907/3200),(577/800),(289/400)⟩
  data := momentData0002
  roots := ![3131533771311823849559,-8443820565986464879,443998014651155967,693744029514183890862,48374789860041029872]
  phase_lower := by decide +kernel
  phase_upper := by decide +kernel
  accepted := by decide +kernel

def leaf0254 : Leaf 80 where
  rectangle := ⟨(7243/25600),(907/3200),(18/25),(577/800)⟩
  data := momentData0002
  roots := ![3219627124983621520866,-8367373766300324089,449113023939403434,693744029514183890862,48374789860041029872]
  phase_lower := by decide +kernel
  phase_upper := by decide +kernel
  accepted := by decide +kernel

def leaf0255 : Leaf 80 where
  rectangle := ⟨(723/2560),(7243/25600),(577/800),(289/400)⟩
  data := momentData0002
  roots := ![3094108312619805428230,-8272952953140168432,436166341267713756,693744020448171080839,48374789854369949836]
  phase_lower := by decide +kernel
  phase_upper := by decide +kernel
  accepted := by decide +kernel

end Erdos513.Certificates.ArithmeticA8Data
