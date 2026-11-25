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

def leaf0256 : Leaf 80 where
  rectangle := ⟨(723/2560),(7243/25600),(18/25),(577/800)⟩
  data := momentData0002
  roots := ![3181893410876051414693,-8198034631791711967,441176591440061475,693744020448171080839,48374789854369949836]
  phase_lower := by decide +kernel
  phase_upper := by decide +kernel
  accepted := by decide +kernel

def leaf0257 : Leaf 80 where
  rectangle := ⟨(1801/6400),(723/2560),(289/400),(29/40)⟩
  data := momentData0002
  roots := ![3147681097258394853502,-7900002647009061732,432844458406228228,693744108659061265737,48374789922739981292]
  phase_lower := by decide +kernel
  phase_upper := by decide +kernel
  accepted := by decide +kernel

def leaf0258 : Leaf 80 where
  rectangle := ⟨(7217/25600),(723/2560),(577/800),(289/400)⟩
  data := momentData0002
  roots := ![3056749829285722488998,-8102699244461926969,428376662453610113,693744011445810831420,48374789848748351629]
  phase_lower := by decide +kernel
  phase_upper := by decide +kernel
  accepted := by decide +kernel

def leaf0259 : Leaf 80 where
  rectangle := ⟨(7217/25600),(723/2560),(18/25),(577/800)⟩
  data := momentData0002
  roots := ![3144227225236337983420,-8029303916592939811,433282716812899774,693744011445810831420,48374789848748351629]
  phase_lower := by decide +kernel
  phase_upper := by decide +kernel
  accepted := by decide +kernel

def leaf0260 : Leaf 80 where
  rectangle := ⟨(1801/6400),(7217/25600),(577/800),(289/400)⟩
  data := momentData0002
  roots := ![3019458321309575031863,-7933058335131228597,420628827819916192,693744002506766846458,48374789843175860389]
  phase_lower := by decide +kernel
  phase_upper := by decide +kernel
  accepted := by decide +kernel

def leaf0261 : Leaf 80 where
  rectangle := ⟨(1801/6400),(7217/25600),(18/25),(577/800)⟩
  data := momentData0002
  roots := ![3106628568064481227048,-7861180525742252026,425431247646059869,693744002506766846458,48374789843175860389]
  phase_lower := by decide +kernel
  phase_upper := by decide +kernel
  accepted := by decide +kernel

def leaf0262 : Leaf 80 where
  rectangle := ⟨(447/1600),(1801/6400),(29/40),(73/100)⟩
  data := momentData0002
  roots := ![3258913077688499061902,-7152156772412857887,426386724697172215,693744279015814082452,48374790053693306374]
  phase_lower := by decide +kernel
  phase_upper := by decide +kernel
  accepted := by decide +kernel

def leaf0263 : Leaf 80 where
  rectangle := ⟨(3589/12800),(1801/6400),(289/400),(29/40)⟩
  data := momentData0002
  roots := ![3073681734984433318413,-7561013145322611227,417405343519653681,693744089449441802845,48374789910319354757]
  phase_lower := by decide +kernel
  phase_upper := by decide +kernel
  accepted := by decide +kernel

def leaf0264 : Leaf 80 where
  rectangle := ⟨(7191/25600),(1801/6400),(577/800),(289/400)⟩
  data := momentData0002
  roots := ![2982233788691363056825,-7764029120327561427,412922687247468025,693743993630704027816,48374789837652138740]
  phase_lower := by decide +kernel
  phase_upper := by decide +kernel
  accepted := by decide +kernel

def leaf0265 : Leaf 80 where
  rectangle := ⟨(7191/25600),(1801/6400),(18/25),(577/800)⟩
  data := momentData0002
  roots := ![3069097439360481145576,-7693663364277893019,417622031801087081,693743993630704027816,48374789837652138740]
  phase_lower := by decide +kernel
  phase_upper := by decide +kernel
  accepted := by decide +kernel

def leaf0266 : Leaf 80 where
  rectangle := ⟨(3589/12800),(7191/25600),(577/800),(289/400)⟩
  data := momentData0002
  roots := ![2945076231431086563883,-7595610495230413567,405258090886866525,693743984817288469270,48374789832176861801]
  phase_lower := by decide +kernel
  phase_upper := by decide +kernel
  accepted := by decide +kernel

def leaf0267 : Leaf 80 where
  rectangle := ⟨(3589/12800),(7191/25600),(18/25),(577/800)⟩
  data := momentData0002
  roots := ![3031633839124337739004,-7526751337238107196,409854917412930520,693743984817288469270,48374789832176861801]
  phase_lower := by decide +kernel
  phase_upper := by decide +kernel
  accepted := by decide +kernel

def leaf0268 : Leaf 80 where
  rectangle := ⟨(447/1600),(3589/12800),(289/400),(29/40)⟩
  data := momentData0002
  roots := ![2999947859627932265182,-7224474890540802964,402131997943375357,693744070505468318435,48374789898111475095]
  phase_lower := by decide +kernel
  phase_upper := by decide +kernel
  accepted := by decide +kernel

def leaf0269 : Leaf 80 where
  rectangle := ⟨(1433/5120),(3589/12800),(577/800),(289/400)⟩
  data := momentData0002
  roots := ![2907985649528745553037,-7427801355019273125,397634889158477476,693743976066187459122,48374789826749654710]
  phase_lower := by decide +kernel
  phase_upper := by decide +kernel
  accepted := by decide +kernel

def leaf0270 : Leaf 80 where
  rectangle := ⟨(1433/5120),(3589/12800),(18/25),(577/800)⟩
  data := momentData0002
  roots := ![2994237767356051007331,-7360443349661138965,402129752889943084,693743976066187459122,48374789826749654710]
  phase_lower := by decide +kernel
  phase_upper := by decide +kernel
  accepted := by decide +kernel

def leaf0271 : Leaf 80 where
  rectangle := ⟨(447/1600),(1433/5120),(577/800),(289/400)⟩
  data := momentData0002
  roots := ![2870962042984340024289,-7260600594873628210,390052932752431552,693743967377069475840,48374789821370205081]
  phase_lower := by decide +kernel
  phase_upper := by decide +kernel
  accepted := by decide +kernel

def leaf0272 : Leaf 80 where
  rectangle := ⟨(447/1600),(1433/5120),(18/25),(577/800)⟩
  data := momentData0002
  roots := ![2956909224055620950561,-7194738306585232730,394446386913881449,693743967377069475840,48374789821370205081]
  phase_lower := by decide +kernel
  phase_upper := by decide +kernel
  accepted := by decide +kernel

def leaf0273 : Leaf 80 where
  rectangle := ⟨(217/800),(447/1600),(37/50),(3/4)⟩
  data := momentData0002
  roots := ![3238495722232803540511,-4055087512675811784,435214843690885856,693745285481523022245,48374790802429393412]
  phase_lower := by decide +kernel
  phase_upper := by decide +kernel
  accepted := by decide +kernel

def leaf0274 : Leaf 80 where
  rectangle := ⟨(217/800),(447/1600),(3/4),(19/25)⟩
  data := momentData0002
  roots := ![2713747342012122798701,-4409771853115926696,406126686637747641,693745285481523022245,48374790802429393412]
  phase_lower := by decide +kernel
  phase_upper := by decide +kernel
  accepted := by decide +kernel

def leaf0275 : Leaf 80 where
  rectangle := ⟨(881/3200),(447/1600),(73/100),(37/50)⟩
  data := momentData0002
  roots := ![3497497899070426523442,-5650052002566490634,414264104562372014,693744596191264514518,48374790293364083362]
  phase_lower := by decide +kernel
  phase_upper := by decide +kernel
  accepted := by decide +kernel

def leaf0276 : Leaf 80 where
  rectangle := ⟨(71/256),(447/1600),(29/40),(73/100)⟩
  data := momentData0002
  roots := ![3113766922552935826943,-6480374649199409226,396072714274041764,693744235947521949222,48374790024359690513]
  phase_lower := by decide +kernel
  phase_upper := by decide +kernel
  accepted := by decide +kernel

def leaf0277 : Leaf 80 where
  rectangle := ⟨(3563/12800),(447/1600),(289/400),(29/40)⟩
  data := momentData0002
  roots := ![2926479471188891693811,-6890378988018049921,387023230859117291,693744051824375156840,48374789886113430878]
  phase_lower := by decide +kernel
  phase_upper := by decide +kernel
  accepted := by decide +kernel

def leaf0278 : Leaf 80 where
  rectangle := ⟨(7139/25600),(447/1600),(577/800),(289/400)⟩
  data := momentData0002
  roots := ![2834005411797869977639,-7094007109972966931,382512072628624298,693743958749604181968,48374789816038175539]
  phase_lower := by decide +kernel
  phase_upper := by decide +kernel
  accepted := by decide +kernel

def leaf0279 : Leaf 80 where
  rectangle := ⟨(7139/25600),(447/1600),(18/25),(577/800)⟩
  data := momentData0002
  roots := ![2919648209223047568690,-7029635113048632900,386804668439906086,693743958749604181968,48374789816038175539]
  phase_lower := by decide +kernel
  phase_upper := by decide +kernel
  accepted := by decide +kernel

def leaf0280 : Leaf 80 where
  rectangle := ⟨(3563/12800),(7139/25600),(577/800),(289/400)⟩
  data := momentData0002
  roots := ![2797115755969335413083,-6928019795496777398,375012160016716137,693743950183462431088,48374789810753228707]
  phase_lower := by decide +kernel
  phase_upper := by decide +kernel
  accepted := by decide +kernel

def leaf0281 : Leaf 80 where
  rectangle := ⟨(3563/12800),(7139/25600),(18/25),(577/800)⟩
  data := momentData0002
  roots := ![2882454722858330861720,-6865132674089583879,379204446696581245,693743950183462431088,48374789810753228707]
  phase_lower := by decide +kernel
  phase_upper := by decide +kernel
  accepted := by decide +kernel

def leaf0282 : Leaf 80 where
  rectangle := ⟨(71/256),(3563/12800),(289/400),(29/40)⟩
  data := momentData0002
  roots := ![2853276569667311604297,-6558716543108765080,372077855741132106,693744033403416058795,48374789874322323168]
  phase_lower := by decide +kernel
  phase_upper := by decide +kernel
  accepted := by decide +kernel

def leaf0283 : Leaf 80 where
  rectangle := ⟨(7113/25600),(3563/12800),(577/800),(289/400)⟩
  data := momentData0002
  roots := ![2760293075498736330626,-6762637546624547717,367553046416132377,693743941678316254756,48374789805515027210]
  phase_lower := by decide +kernel
  phase_upper := by decide +kernel
  accepted := by decide +kernel

def leaf0284 : Leaf 80 where
  rectangle := ⟨(7113/25600),(3563/12800),(18/25),(577/800)⟩
  data := momentData0002
  roots := ![2845328764961470829650,-6701229894746330075,371645571185874967,693743941678316254756,48374789805515027210]
  phase_lower := by decide +kernel
  phase_upper := by decide +kernel
  accepted := by decide +kernel

def leaf0285 : Leaf 80 where
  rectangle := ⟨(71/256),(7113/25600),(577/800),(289/400)⟩
  data := momentData0002
  roots := ![2723537370386072730265,-6597859258535766000,360134583596063203,693743933233838867728,48374789800323233670]
  phase_lower := by decide +kernel
  phase_upper := by decide +kernel
  accepted := by decide +kernel

def leaf0286 : Leaf 80 where
  rectangle := ⟨(71/256),(7113/25600),(18/25),(577/800)⟩
  data := momentData0002
  roots := ![2808270335532467472481,-6537925680057115894,364127891683159079,693743933233838867728,48374789800323233670]
  phase_lower := by decide +kernel
  phase_upper := by decide +kernel
  accepted := by decide +kernel

def leaf0287 : Leaf 80 where
  rectangle := ⟨(881/3200),(71/256),(29/40),(73/100)⟩
  data := momentData0002
  roots := ![2969663338627381043025,-5818395727371340549,366408820674160466,693744194037848011846,48374789996001678881]
  phase_lower := by decide +kernel
  phase_upper := by decide +kernel
  accepted := by decide +kernel

def leaf0288 : Leaf 80 where
  rectangle := ⟨(3537/12800),(71/256),(289/400),(29/40)⟩
  data := momentData0002
  roots := ![2780339155063191996642,-6229478661167361417,357294690356201013,693744015239864086516,48374789862735328004]
  phase_lower := by decide +kernel
  phase_upper := by decide +kernel
  accepted := by decide +kernel

def leaf0289 : Leaf 80 where
  rectangle := ⟨(7087/25600),(71/256),(577/800),(289/400)⟩
  data := momentData0002
  roots := ![2686848640631344612002,-6433683826409920353,352756623595463671,693743924849704664476,48374789795177548199]
  phase_lower := by decide +kernel
  phase_upper := by decide +kernel
  accepted := by decide +kernel

def leaf0290 : Leaf 80 where
  rectangle := ⟨(7087/25600),(71/256),(18/25),(577/800)⟩
  data := momentData0002
  roots := ![2771279434571320790212,-6375218935060185742,356651258237209188,693743924849704664476,48374789795177548199]
  phase_lower := by decide +kernel
  phase_upper := by decide +kernel
  accepted := by decide +kernel

def leaf0291 : Leaf 80 where
  rectangle := ⟨(3537/12800),(7087/25600),(577/800),(289/400)⟩
  data := momentData0002
  roots := ![2650226886234551975834,-6270110145426498886,345419018723053728,693743916525589213960,48374789790077608429]
  phase_lower := by decide +kernel
  phase_upper := by decide +kernel
  accepted := by decide +kernel

def leaf0292 : Leaf 80 where
  rectangle := ⟨(3537/12800),(7087/25600),(18/25),(577/800)⟩
  data := momentData0002
  roots := ![2734356062078030782844,-6213108564793784025,349215521170204693,693743916525589213960,48374789790077608429]
  phase_lower := by decide +kernel
  phase_upper := by decide +kernel
  accepted := by decide +kernel

def leaf0293 : Leaf 80 where
  rectangle := ⟨(881/3200),(3537/12800),(289/400),(29/40)⟩
  data := momentData0002
  roots := ![2707667227376532870845,-5902656447548251912,342672556763633810,693743997331011551397,48374789851349583937]
  phase_lower := by decide +kernel
  phase_upper := by decide +kernel
  accepted := by decide +kernel

def leaf0294 : Leaf 80 where
  rectangle := ⟨(7061/25600),(3537/12800),(577/800),(289/400)⟩
  data := momentData0002
  roots := ![2613672107195694821764,-6107137110764989707,338121621557318189,693743908261169259630,48374789785023101975]
  phase_lower := by decide +kernel
  phase_upper := by decide +kernel
  accepted := by decide +kernel

def leaf0295 : Leaf 80 where
  rectangle := ⟨(7061/25600),(3537/12800),(18/25),(577/800)⟩
  data := momentData0002
  roots := ![2697500218052597450376,-6051593474296155151,341820531077728776,693743908261169259630,48374789785023101975]
  phase_lower := by decide +kernel
  phase_upper := by decide +kernel
  accepted := by decide +kernel

def leaf0296 : Leaf 80 where
  rectangle := ⟨(881/3200),(7061/25600),(577/800),(289/400)⟩
  data := momentData0002
  roots := ![2577184303514773149790,-5944763617604880926,330864284946506753,693743900056122716810,48374789780013703957]
  phase_lower := by decide +kernel
  phase_upper := by decide +kernel
  accepted := by decide +kernel

def leaf0297 : Leaf 80 where
  rectangle := ⟨(881/3200),(7061/25600),(18/25),(577/800)⟩
  data := momentData0002
  roots := ![2660711902495020792808,-5890672568605543525,334466138828768407,693743900056122716810,48374789780013703957]
  phase_lower := by decide +kernel
  phase_upper := by decide +kernel
  accepted := by decide +kernel

def leaf0298 : Leaf 80 where
  rectangle := ⟨(217/800),(881/3200),(73/100),(37/50)⟩
  data := momentData0002
  roots := ![3218468884907328287080,-4332243981773046097,355912134719680440,693744492786028526740,48374790218396812536]
  phase_lower := by decide +kernel
  phase_upper := by decide +kernel
  accepted := by decide +kernel

def leaf0299 : Leaf 80 where
  rectangle := ⟨(1749/6400),(881/3200),(29/40),(73/100)⟩
  data := momentData0002
  roots := ![2826602325911834710152,-5166147954457620169,337385682562944869,693744153263334667632,48374789968593281026]
  phase_lower := by decide +kernel
  phase_upper := by decide +kernel
  accepted := by decide +kernel

def leaf0300 : Leaf 80 where
  rectangle := ⟨(3511/12800),(881/3200),(289/400),(29/40)⟩
  data := momentData0002
  roots := ![2635260786607334226908,-5578241007605849544,328210281315268887,693743979674169946929,48374789840162291993]
  phase_lower := by decide +kernel
  phase_upper := by decide +kernel
  accepted := by decide +kernel

def leaf0301 : Leaf 80 where
  rectangle := ⟨(1407/5120),(881/3200),(577/800),(289/400)⟩
  data := momentData0002
  roots := ![2540763475191786959915,-5782988561125660651,323646862008633999,693743891910128670085,48374789775049089493]
  phase_lower := by decide +kernel
  phase_upper := by decide +kernel
  accepted := by decide +kernel

def leaf0302 : Leaf 80 where
  rectangle := ⟨(1407/5120),(881/3200),(18/25),(577/800)⟩
  data := momentData0002
  roots := ![2623991115405300810141,-5730344752760193553,327152195565714339,693743891910128670085,48374789775049089493]
  phase_lower := by decide +kernel
  phase_upper := by decide +kernel
  accepted := by decide +kernel

def leaf0303 : Leaf 80 where
  rectangle := ⟨(3511/12800),(1407/5120),(577/800),(289/400)⟩
  data := momentData0002
  roots := ![2504409622226736252135,-5621810836506816991,316469206131479383,693743883822867371560,48374789770128946199]
  phase_lower := by decide +kernel
  phase_upper := by decide +kernel
  accepted := by decide +kernel

def leaf0304 : Leaf 80 where
  rectangle := ⟨(3511/12800),(1407/5120),(18/25),(577/800)⟩
  data := momentData0002
  roots := ![2587337856783437502374,-5570608931798349643,319878552704361116,693743883822867371560,48374789770128946199]
  phase_lower := by decide +kernel
  phase_upper := by decide +kernel
  accepted := by decide +kernel

def leaf0305 : Leaf 80 where
  rectangle := ⟨(1749/6400),(3511/12800),(289/400),(29/40)⟩
  data := momentData0002
  roots := ![2563119832755596064829,-5256223446694567292,313906694655473219,693743962266669865941,48374789829170690688]
  phase_lower := by decide +kernel
  phase_upper := by decide +kernel
  accepted := by decide +kernel

def leaf0306 : Leaf 80 where
  rectangle := ⟨(7009/25600),(3511/12800),(577/800),(289/400)⟩
  data := momentData0002
  roots := ![2468122744619621026451,-5461229338927838054,309331170972587237,693743875794020239117,48374789765252949193]
  phase_lower := by decide +kernel
  phase_upper := by decide +kernel
  accepted := by decide +kernel

def leaf0307 : Leaf 80 where
  rectangle := ⟨(7009/25600),(3511/12800),(18/25),(577/800)⟩
  data := momentData0002
  roots := ![2550752126629430869508,-5411464010758256201,312645061933907064,693743875794020239117,48374789765252949193]
  phase_lower := by decide +kernel
  phase_upper := by decide +kernel
  accepted := by decide +kernel

def leaf0308 : Leaf 80 where
  rectangle := ⟨(1749/6400),(7009/25600),(577/800),(289/400)⟩
  data := momentData0002
  roots := ![2431902842370441282865,-5301242963568211950,302232610459266778,693743867823269852930,48374789760420786091]
  phase_lower := by decide +kernel
  phase_upper := by decide +kernel
  accepted := by decide +kernel

def leaf0309 : Leaf 80 where
  rectangle := ⟨(1749/6400),(7009/25600),(18/25),(577/800)⟩
  data := momentData0002
  roots := ![2514233924943280911542,-5252908894678157632,305451575216954294,693743867823269852930,48374789760420786091]
  phase_lower := by decide +kernel
  phase_upper := by decide +kernel
  accepted := by decide +kernel

def leaf0310 : Leaf 80 where
  rectangle := ⟨(217/800),(1749/6400),(29/40),(73/100)⟩
  data := momentData0002
  roots := ![2684583884406296828318,-4523559277987216399,308994006489427797,693744113600843724982,48374789942109043794]
  phase_lower := by decide +kernel
  phase_upper := by decide +kernel
  accepted := by decide +kernel

def leaf0311 : Leaf 80 where
  rectangle := ⟨(697/2560),(1749/6400),(289/400),(29/40)⟩
  data := momentData0002
  roots := ![2491244365821318384606,-4936594870168818135,299760631721142371,693743945105860937878,48374789818372031031]
  phase_lower := by decide +kernel
  phase_upper := by decide +kernel
  accepted := by decide +kernel

def leaf0312 : Leaf 80 where
  rectangle := ⟨(6983/25600),(1749/6400),(577/800),(289/400)⟩
  data := momentData0002
  roots := ![2395749915479197021376,-5141850605607426787,295173378788592093,693743859910299951110,48374789755632132012]
  phase_lower := by decide +kernel
  phase_upper := by decide +kernel
  accepted := by decide +kernel

def leaf0313 : Leaf 80 where
  rectangle := ⟨(6983/25600),(1749/6400),(18/25),(577/800)⟩
  data := momentData0002
  roots := ![2477783251724987628476,-5094942488596298344,298297944789508705,693743859910299951110,48374789755632132012]
  phase_lower := by decide +kernel
  phase_upper := by decide +kernel
  accepted := by decide +kernel

def leaf0314 : Leaf 80 where
  rectangle := ⟨(697/2560),(6983/25600),(577/800),(289/400)⟩
  data := momentData0002
  roots := ![2359663963945888241983,-4983051160224970674,288153330427402159,693743852054795434929,48374789750886674570]
  phase_lower := by decide +kernel
  phase_upper := by decide +kernel
  accepted := by decide +kernel

def leaf0315 : Leaf 80 where
  rectangle := ⟨(697/2560),(6983/25600),(18/25),(577/800)⟩
  data := momentData0002
  roots := ![2441400106974551020311,-4937563697550922743,291184023160979986,693743852054795434929,48374789750886674570]
  phase_lower := by decide +kernel
  phase_upper := by decide +kernel
  accepted := by decide +kernel

def leaf0316 : Leaf 80 where
  rectangle := ⟨(217/800),(697/2560),(289/400),(29/40)⟩
  data := momentData0002
  roots := ![2419634385804501186244,-4619346383383015053,285770931741700496,693743928189111752135,48374789807763601518]
  phase_lower := by decide +kernel
  phase_upper := by decide +kernel
  accepted := by decide +kernel

def leaf0317 : Leaf 80 where
  rectangle := ⟨(6957/25600),(697/2560),(577/800),(289/400)⟩
  data := momentData0002
  roots := ![2323644987770514944688,-4824843522600331719,281172320112300820,693743844256442358370,48374789746184113875]
  phase_lower := by decide +kernel
  phase_upper := by decide +kernel
  accepted := by decide +kernel

def leaf0318 : Leaf 80 where
  rectangle := ⟨(6957/25600),(697/2560),(18/25),(577/800)⟩
  data := momentData0002
  roots := ![2405084490691971087047,-4780771426580275235,284109663114181602,693743844256442358370,48374789746184113875]
  phase_lower := by decide +kernel
  phase_upper := by decide +kernel
  accepted := by decide +kernel

def leaf0319 : Leaf 80 where
  rectangle := ⟨(217/800),(6957/25600),(577/800),(289/400)⟩
  data := momentData0002
  roots := ![2287692986953077129487,-4667226587912998032,274230202849656807,693743836514927928127,48374789741524137543]
  phase_lower := by decide +kernel
  phase_upper := by decide +kernel
  accepted := by decide +kernel

end Erdos513.Certificates.ArithmeticA8Data
