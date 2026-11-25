import Erdos513.Certificates.ArithmeticA5Moments04
import Erdos513.Certificates.ArithmeticA5Moments05

/- Original A5 integer rows with proposed endpoint enclosures. All proof
fields below are checked in the Lean kernel; no external computation is trusted. -/
set_option maxHeartbeats 0
set_option maxRecDepth 300000
set_option Elab.async false

namespace Erdos513.Certificates.ArithmeticA5Data
open ArithmeticA5Certificate ArithmeticRows EndpointInterval
open ArithmeticGroupedMoments

def leaf0256 : Leaf 80 where
  rectangle := ⟨(117/800),(59/400),(143/200),(18/25)⟩
  data := momentData0076
  roots := ![830475947370170576432,82175906674108724606,6727296219570561026222,449907206662858,19715448754430848176]
  phase_lower := by decide +kernel
  phase_upper := by decide +kernel
  accepted := by decide +kernel

def leaf0257 : Leaf 80 where
  rectangle := ⟨(117/800),(59/400),(71/100),(143/200)⟩
  data := momentData0076
  roots := ![798396786416466173431,347830928548337226711,6727296219570561026222,449907206662858,19715448754430848176]
  phase_lower := by decide +kernel
  phase_upper := by decide +kernel
  accepted := by decide +kernel

def leaf0258 : Leaf 80 where
  rectangle := ⟨(29/200),(117/800),(143/200),(18/25)⟩
  data := momentData0076
  roots := ![835148092019641456169,81086778865757466755,6727296084346048906679,480377120916140,19715448773642642822]
  phase_lower := by decide +kernel
  phase_upper := by decide +kernel
  accepted := by decide +kernel

def leaf0259 : Leaf 80 where
  rectangle := ⟨(29/200),(117/800),(71/100),(143/200)⟩
  data := momentData0076
  roots := ![704581451708352897410,346690742267609764172,6727296084346048906679,480377120916140,19715448773642642822]
  phase_lower := by decide +kernel
  phase_upper := by decide +kernel
  accepted := by decide +kernel

def leaf0260 : Leaf 80 where
  rectangle := ⟨(117/800),(59/400),(141/200),(71/100)⟩
  data := momentData0072
  roots := ![1278849658485986354538,0,6663055656739219001077,1032655538671626912,19582972173336123802]
  phase_lower := by decide +kernel
  phase_upper := by decide +kernel
  accepted := by decide +kernel

def leaf0261 : Leaf 80 where
  rectangle := ⟨(117/800),(59/400),(7/10),(141/200)⟩
  data := momentData0072
  roots := ![875387047680351305032,95924438156665525416,6663055656739219001077,1032655538671626912,19582972173336123802]
  phase_lower := by decide +kernel
  phase_upper := by decide +kernel
  accepted := by decide +kernel

def leaf0262 : Leaf 80 where
  rectangle := ⟨(29/200),(117/800),(141/200),(71/100)⟩
  data := momentData0072
  roots := ![1273612413115681776431,0,6663056472287882178111,1032665934468635262,19582972191695611140]
  phase_lower := by decide +kernel
  phase_upper := by decide +kernel
  accepted := by decide +kernel

def leaf0263 : Leaf 80 where
  rectangle := ⟨(29/200),(117/800),(7/10),(141/200)⟩
  data := momentData0072
  roots := ![841162575802346459682,94438072352300260395,6663056472287882178111,1032665934468635262,19582972191695611140]
  phase_lower := by decide +kernel
  phase_upper := by decide +kernel
  accepted := by decide +kernel

def leaf0264 : Leaf 80 where
  rectangle := ⟨(57/400),(29/200),(73/100),(147/200)⟩
  data := momentData0075
  roots := ![771772457979297905984,305244365817457539660,6842018311190327920500,1296252444736408876,20032652437179347817]
  phase_lower := by decide +kernel
  phase_upper := by decide +kernel
  accepted := by decide +kernel

def leaf0265 : Leaf 80 where
  rectangle := ⟨(57/400),(29/200),(147/200),(37/50)⟩
  data := momentData0075
  roots := ![943522173934451882593,69204528342454207878,6842018311190327920500,1296252444736408876,20032652437179347817]
  phase_lower := by decide +kernel
  phase_upper := by decide +kernel
  accepted := by decide +kernel

def leaf0266 : Leaf 80 where
  rectangle := ⟨(23/160),(29/200),(29/40),(73/100)⟩
  data := momentData0077
  roots := ![812348296128362963555,84263730198398685880,6671663626394681725075,479467761020403,19580577711698760988]
  phase_lower := by decide +kernel
  phase_upper := by decide +kernel
  accepted := by decide +kernel

def leaf0267 : Leaf 80 where
  rectangle := ⟨(23/160),(29/200),(18/25),(29/40)⟩
  data := momentData0077
  roots := ![971503868048339233337,360391531559646154984,6671663626394681725075,479467761020403,19580577711698760988]
  phase_lower := by decide +kernel
  phase_upper := by decide +kernel
  accepted := by decide +kernel

def leaf0268 : Leaf 80 where
  rectangle := ⟨(57/400),(23/160),(29/40),(73/100)⟩
  data := momentData0077
  roots := ![815833501201820727105,83357631906210822408,6671663460362608540145,451428196379689,19580577729433852474]
  phase_lower := by decide +kernel
  phase_upper := by decide +kernel
  accepted := by decide +kernel

def leaf0269 : Leaf 80 where
  rectangle := ⟨(57/400),(23/160),(18/25),(29/40)⟩
  data := momentData0077
  roots := ![882165899780810919834,359435333452946046441,6671663460362608540145,451428196379689,19580577729433852474]
  phase_lower := by decide +kernel
  phase_upper := by decide +kernel
  accepted := by decide +kernel

def leaf0270 : Leaf 80 where
  rectangle := ⟨(7/50),(57/400),(73/100),(147/200)⟩
  data := momentData0074
  roots := ![973238059327775648747,70428716856040763794,6811437116236201985172,3661817434781161381,20001050508578784566]
  phase_lower := by decide +kernel
  phase_upper := by decide +kernel
  accepted := by decide +kernel

def leaf0271 : Leaf 80 where
  rectangle := ⟨(7/50),(57/400),(147/200),(37/50)⟩
  data := momentData0074
  roots := ![1426101206034543033515,0,6811437116236201985172,3661817434781161381,20001050508578784566]
  phase_lower := by decide +kernel
  phase_upper := by decide +kernel
  accepted := by decide +kernel

def leaf0272 : Leaf 80 where
  rectangle := ⟨(113/800),(57/400),(29/40),(73/100)⟩
  data := momentData0077
  roots := ![824784056798138400973,82466996260128402982,6671663298419927405085,424603716899593,19580577746407892646]
  phase_lower := by decide +kernel
  phase_upper := by decide +kernel
  accepted := by decide +kernel

def leaf0273 : Leaf 80 where
  rectangle := ⟨(113/800),(57/400),(18/25),(29/40)⟩
  data := momentData0077
  roots := ![793598973670971595686,358495465104601095240,6671663298419927405085,424603716899593,19580577746407892646]
  phase_lower := by decide +kernel
  phase_upper := by decide +kernel
  accepted := by decide +kernel

def leaf0274 : Leaf 80 where
  rectangle := ⟨(7/50),(113/800),(18/25),(29/40)⟩
  data := momentData0077
  roots := ![705837004964709833343,357571785897137557886,6671663140499081020244,398993969415746,19580577762647244942]
  phase_lower := by decide +kernel
  phase_upper := by decide +kernel
  accepted := by decide +kernel

def leaf0275 : Leaf 80 where
  rectangle := ⟨(7/50),(113/800),(29/40),(73/100)⟩
  data := momentData0077
  roots := ![833651967837498215962,81591690212373461492,6671663140499081020244,398993969415746,19580577762647244942]
  phase_lower := by decide +kernel
  phase_upper := by decide +kernel
  accepted := by decide +kernel

def leaf0276 : Leaf 80 where
  rectangle := ⟨(23/160),(29/200),(143/200),(18/25)⟩
  data := momentData0076
  roots := ![839776257421108193699,80015962880655078421,6727295952359068771918,509899628746110,19715448792043957445]
  phase_lower := by decide +kernel
  phase_upper := by decide +kernel
  accepted := by decide +kernel

def leaf0277 : Leaf 80 where
  rectangle := ⟨(23/160),(29/200),(71/100),(143/200)⟩
  data := momentData0076
  roots := ![615327768887625048271,345569736585406154066,6727295952359068771918,509899628746110,19715448792043957445]
  phase_lower := by decide +kernel
  phase_upper := by decide +kernel
  accepted := by decide +kernel

def leaf0278 : Leaf 80 where
  rectangle := ⟨(57/400),(23/160),(143/200),(18/25)⟩
  data := momentData0076
  roots := ![844360443574570789022,78963303490186292531,6727295823557706685738,538480136898818,19715448809662385465]
  phase_lower := by decide +kernel
  phase_upper := by decide +kernel
  accepted := by decide +kernel

def leaf0279 : Leaf 80 where
  rectangle := ⟨(57/400),(23/160),(71/100),(143/200)⟩
  data := momentData0076
  roots := ![536241837706958560694,344467748818133632558,6727295823557706685738,538480136898818,19715448809662385465]
  phase_lower := by decide +kernel
  phase_upper := by decide +kernel
  accepted := by decide +kernel

def leaf0280 : Leaf 80 where
  rectangle := ⟨(23/160),(29/200),(141/200),(71/100)⟩
  data := momentData0079
  roots := ![818367574359605128234,96663998378300319789,6596410410843365744671,438261252330791,19381479417366575999]
  phase_lower := by decide +kernel
  phase_upper := by decide +kernel
  accepted := by decide +kernel

def leaf0281 : Leaf 80 where
  rectangle := ⟨(23/160),(29/200),(7/10),(141/200)⟩
  data := momentData0079
  roots := ![977545117592325149430,392172976182523807408,6596410410843365744671,438261252330791,19381479417366575999]
  phase_lower := by decide +kernel
  phase_upper := by decide +kernel
  accepted := by decide +kernel

def leaf0282 : Leaf 80 where
  rectangle := ⟨(57/400),(23/160),(141/200),(71/100)⟩
  data := momentData0079
  roots := ![807464159264591234746,95269345016808594883,6596411138032285208882,464542036236022,19381479434485760973]
  phase_lower := by decide +kernel
  phase_upper := by decide +kernel
  accepted := by decide +kernel

def leaf0283 : Leaf 80 where
  rectangle := ⟨(57/400),(23/160),(7/10),(141/200)⟩
  data := momentData0079
  roots := ![881197612765657512889,390731137966466521446,6596411138032285208882,464542036236022,19381479434485760973]
  phase_lower := by decide +kernel
  phase_upper := by decide +kernel
  accepted := by decide +kernel

def leaf0284 : Leaf 80 where
  rectangle := ⟨(113/800),(57/400),(143/200),(18/25)⟩
  data := momentData0076
  roots := ![848900650480029242136,77928645465735842013,6727295697890467850926,566127849420671,19715448826524753819]
  phase_lower := by decide +kernel
  phase_upper := by decide +kernel
  accepted := by decide +kernel

def leaf0285 : Leaf 80 where
  rectangle := ⟨(113/800),(57/400),(71/100),(143/200)⟩
  data := momentData0076
  roots := ![471752853003750560074,343384616282199435809,6727295697890467850926,566127849420671,19715448826524753819]
  phase_lower := by decide +kernel
  phase_upper := by decide +kernel
  accepted := by decide +kernel

def leaf0286 : Leaf 80 where
  rectangle := ⟨(7/50),(113/800),(143/200),(18/25)⟩
  data := momentData0076
  roots := ![853396878137483553046,76911833578688459797,6727295575306276536484,592857036744356,19715448842657306914]
  phase_lower := by decide +kernel
  phase_upper := by decide +kernel
  accepted := by decide +kernel

def leaf0287 : Leaf 80 where
  rectangle := ⟨(7/50),(113/800),(71/100),(143/200)⟩
  data := momentData0076
  roots := ![427732344640287593659,342320176294010799985,6727295575306276536484,592857036744356,19715448842657306914]
  phase_lower := by decide +kernel
  phase_upper := by decide +kernel
  accepted := by decide +kernel

def leaf0288 : Leaf 80 where
  rectangle := ⟨(113/800),(57/400),(141/200),(71/100)⟩
  data := momentData0079
  roots := ![802218205295851399240,93898617338987487824,6596411846179156009141,490156561630541,19381479450870383075]
  phase_lower := by decide +kernel
  phase_upper := by decide +kernel
  accepted := by decide +kernel

def leaf0289 : Leaf 80 where
  rectangle := ⟨(113/800),(57/400),(7/10),(141/200)⟩
  data := momentData0079
  roots := ![785682176128783350367,389314042043359173997,6596411846179156009141,490156561630541,19381479450870383075]
  phase_lower := by decide +kernel
  phase_upper := by decide +kernel
  accepted := by decide +kernel

def leaf0290 : Leaf 80 where
  rectangle := ⟨(7/50),(113/800),(141/200),(71/100)⟩
  data := momentData0079
  roots := ![797014205536027779695,92551608352501475819,6596412535619266290059,515070443908997,19381479466545797871]
  phase_lower := by decide +kernel
  phase_upper := by decide +kernel
  accepted := by decide +kernel

def leaf0291 : Leaf 80 where
  rectangle := ⟨(7/50),(113/800),(7/10),(141/200)⟩
  data := momentData0079
  roots := ![690998807681702661865,387921474292506117731,6596412535619266290059,515070443908997,19381479466545797871]
  phase_lower := by decide +kernel
  phase_upper := by decide +kernel
  accepted := by decide +kernel

def leaf0292 : Leaf 80 where
  rectangle := ⟨(239/1600),(3/20),(139/200),(7/10)⟩
  data := momentData0082
  roots := ![757671493210963064985,230486493869446012997,6688990248301683390273,1088621459821644,19643415985661325382]
  phase_lower := by decide +kernel
  phase_upper := by decide +kernel
  accepted := by decide +kernel

def leaf0293 : Leaf 80 where
  rectangle := ⟨(119/800),(239/1600),(139/200),(7/10)⟩
  data := momentData0082
  roots := ![718267986099466290755,229692973338714558562,6688990601290242232099,1071489736077758,19643415995826475767]
  phase_lower := by decide +kernel
  phase_upper := by decide +kernel
  accepted := by decide +kernel

def leaf0294 : Leaf 80 where
  rectangle := ⟨(119/800),(3/20),(69/100),(277/400)⟩
  data := momentData0081
  roots := ![463274026519998902730,55711989443838629729,6491622763643654436011,537450911045653,19154842186105693062]
  phase_lower := by decide +kernel
  phase_upper := by decide +kernel
  accepted := by decide +kernel

def leaf0295 : Leaf 80 where
  rectangle := ⟨(119/800),(3/20),(277/400),(139/200)⟩
  data := momentData0081
  roots := ![662316039395095110861,0,6491622763643654436011,537450911045653,19154842186105693062]
  phase_lower := by decide +kernel
  phase_upper := by decide +kernel
  accepted := by decide +kernel

def leaf0296 : Leaf 80 where
  rectangle := ⟨(59/400),(119/800),(139/200),(7/10)⟩
  data := momentData0082
  roots := ![703321419038928344248,229306229591960870895,6688991668047400824478,1054644881992939,19643416015526385802]
  phase_lower := by decide +kernel
  phase_upper := by decide +kernel
  accepted := by decide +kernel

def leaf0297 : Leaf 80 where
  rectangle := ⟨(59/400),(119/800),(69/100),(139/200)⟩
  data := momentData0081
  roots := ![804917031115301396903,106597162265638213218,6491624210244939018784,561896701141620,19154842203649020566]
  phase_lower := by decide +kernel
  phase_upper := by decide +kernel
  accepted := by decide +kernel

def leaf0298 : Leaf 80 where
  rectangle := ⟨(239/1600),(3/20),(11/16),(69/100)⟩
  data := momentData0083
  roots := ![412878231078546897951,53182332210310666141,6526259983147443707406,1120885641140630,19237539479228696218]
  phase_lower := by decide +kernel
  phase_upper := by decide +kernel
  accepted := by decide +kernel

def leaf0299 : Leaf 80 where
  rectangle := ⟨(239/1600),(3/20),(137/200),(11/16)⟩
  data := momentData0083
  roots := ![490224621653481624307,207060005710527838848,6526259983147443707406,1120885641140630,19237539479228696218]
  phase_lower := by decide +kernel
  phase_upper := by decide +kernel
  accepted := by decide +kernel

def leaf0300 : Leaf 80 where
  rectangle := ⟨(119/800),(239/1600),(137/200),(11/16)⟩
  data := momentData0083
  roots := ![437531738405860425926,206090266805117285291,6526260743078545332115,1104093640983432,19237539488149403588]
  phase_lower := by decide +kernel
  phase_upper := by decide +kernel
  accepted := by decide +kernel

def leaf0301 : Leaf 80 where
  rectangle := ⟨(119/800),(239/1600),(11/16),(69/100)⟩
  data := momentData0083
  roots := ![400345094144358419165,52223969906480054757,6526260743078545332115,1104093640983432,19237539488149403588]
  phase_lower := by decide +kernel
  phase_upper := by decide +kernel
  accepted := by decide +kernel

def leaf0302 : Leaf 80 where
  rectangle := ⟨(239/1600),(3/20),(273/400),(137/200)⟩
  data := momentData0080
  roots := ![603615259864710108041,0,5503929410652156731041,56920728375572623687,17068107462061883455]
  phase_lower := by decide +kernel
  phase_upper := by decide +kernel
  accepted := by decide +kernel

def leaf0303 : Leaf 80 where
  rectangle := ⟨(239/1600),(3/20),(17/25),(273/400)⟩
  data := momentData0080
  roots := ![467037938060151016745,51223416697117100444,5503929410652156731041,56920728375572623687,17068107462061883455]
  phase_lower := by decide +kernel
  phase_upper := by decide +kernel
  accepted := by decide +kernel

def leaf0304 : Leaf 80 where
  rectangle := ⟨(119/800),(239/1600),(17/25),(273/400)⟩
  data := momentData0080
  roots := ![431749040930076969930,50060135482114098289,5503931840001275529240,56920726360798202598,17068107468881278589]
  phase_lower := by decide +kernel
  phase_upper := by decide +kernel
  accepted := by decide +kernel

def leaf0305 : Leaf 80 where
  rectangle := ⟨(119/800),(239/1600),(273/400),(137/200)⟩
  data := momentData0080
  roots := ![589927178917221542000,0,5503931840001275529240,56920726360798202598,17068107468881278589]
  phase_lower := by decide +kernel
  phase_upper := by decide +kernel
  accepted := by decide +kernel

def leaf0306 : Leaf 80 where
  rectangle := ⟨(59/400),(119/800),(137/200),(69/100)⟩
  data := momentData0084
  roots := ![775437204524400927293,101408145973019987621,6028481163757934306654,25757669965018285888,18159242993793681102]
  phase_lower := by decide +kernel
  phase_upper := by decide +kernel
  accepted := by decide +kernel

def leaf0307 : Leaf 80 where
  rectangle := ⟨(237/1600),(119/800),(17/25),(273/400)⟩
  data := momentData0085
  roots := ![465005628136078460869,193290783408854907238,6064264664474281062785,21664915341019057538,18162030588086627295]
  phase_lower := by decide +kernel
  phase_upper := by decide +kernel
  accepted := by decide +kernel

def leaf0308 : Leaf 80 where
  rectangle := ⟨(237/1600),(119/800),(273/400),(137/200)⟩
  data := momentData0085
  roots := ![392181873875778973883,50054351057273483892,6064264664474281062785,21664915341019057538,18162030588086627295]
  phase_lower := by decide +kernel
  phase_upper := by decide +kernel
  accepted := by decide +kernel

def leaf0309 : Leaf 80 where
  rectangle := ⟨(59/400),(237/1600),(17/25),(273/400)⟩
  data := momentData0084
  roots := ![646775473500923954425,343061428776401705330,6028481141545140729518,25757662497176771561,18159242993793647815]
  phase_lower := by decide +kernel
  phase_upper := by decide +kernel
  accepted := by decide +kernel

def leaf0310 : Leaf 80 where
  rectangle := ⟨(59/400),(237/1600),(273/400),(137/200)⟩
  data := momentData0084
  roots := ![435422266780533466533,196550685719920453435,6028481141545140729518,25757662497176771561,18159242993793647815]
  phase_lower := by decide +kernel
  phase_upper := by decide +kernel
  accepted := by decide +kernel

def leaf0311 : Leaf 80 where
  rectangle := ⟨(117/800),(59/400),(139/200),(7/10)⟩
  data := momentData0086
  roots := ![810101000255167564855,108476227314931011903,6432456580424042388393,6651430769048988353,19120329632535143190]
  phase_lower := by decide +kernel
  phase_upper := by decide +kernel
  accepted := by decide +kernel

def leaf0312 : Leaf 80 where
  rectangle := ⟨(117/800),(59/400),(69/100),(139/200)⟩
  data := momentData0086
  roots := ![967217399659145296181,431026751945927463487,6432456580424042388393,6651430769048988353,19120329632535143190]
  phase_lower := by decide +kernel
  phase_upper := by decide +kernel
  accepted := by decide +kernel

def leaf0313 : Leaf 80 where
  rectangle := ⟨(29/200),(117/800),(139/200),(7/10)⟩
  data := momentData0086
  roots := ![788382075821399157460,106687707284535512929,6432457974002619699524,6651435191800034437,19120329648978716744]
  phase_lower := by decide +kernel
  phase_upper := by decide +kernel
  accepted := by decide +kernel

def leaf0314 : Leaf 80 where
  rectangle := ⟨(29/200),(117/800),(69/100),(139/200)⟩
  data := momentData0086
  roots := ![864828918757197156756,429193372064034215243,6432457974002619699524,6651435191800034437,19120329648978716744]
  phase_lower := by decide +kernel
  phase_upper := by decide +kernel
  accepted := by decide +kernel

def leaf0315 : Leaf 80 where
  rectangle := ⟨(117/800),(59/400),(137/200),(69/100)⟩
  data := momentData0085
  roots := ![956587801746108011572,0,6064269284390302131121,21664921397031807556,18162030611215764829]
  phase_lower := by decide +kernel
  phase_upper := by decide +kernel
  accepted := by decide +kernel

def leaf0316 : Leaf 80 where
  rectangle := ⟨(117/800),(59/400),(17/25),(137/200)⟩
  data := momentData0085
  roots := ![642450363672063625893,240994989207414456151,6064269284390302131121,21664921397031807556,18162030611215764829]
  phase_lower := by decide +kernel
  phase_upper := by decide +kernel
  accepted := by decide +kernel

def leaf0317 : Leaf 80 where
  rectangle := ⟨(29/200),(117/800),(137/200),(69/100)⟩
  data := momentData0085
  roots := ![934033906865141404387,0,6064272250862718716480,21664920310004008591,18162030625832846164]
  phase_lower := by decide +kernel
  phase_upper := by decide +kernel
  accepted := by decide +kernel

def leaf0318 : Leaf 80 where
  rectangle := ⟨(29/200),(117/800),(17/25),(137/200)⟩
  data := momentData0085
  roots := ![569536063214475528846,238905416219552774319,6064272250862718716480,21664920310004008591,18162030625832846164]
  phase_lower := by decide +kernel
  phase_upper := by decide +kernel
  accepted := by decide +kernel

def leaf0319 : Leaf 80 where
  rectangle := ⟨(239/1600),(3/20),(271/400),(17/25)⟩
  data := momentData0088
  roots := ![525459545819888821898,0,4964246763835111207045,88644487052785709918,15947122484633537362]
  phase_lower := by decide +kernel
  phase_upper := by decide +kernel
  accepted := by decide +kernel

end Erdos513.Certificates.ArithmeticA5Data
