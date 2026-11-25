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

def leaf0448 : Leaf 80 where
  rectangle := ⟨(1593/6400),(803/3200),(29/40),(73/100)⟩
  data := momentData0002
  roots := ![1191190727705937896926,34076687326773578136,122675436189557212,693743744402205664651,48374789704995176157]
  phase_lower := by decide +kernel
  phase_upper := by decide +kernel
  accepted := by decide +kernel

def leaf0449 : Leaf 80 where
  rectangle := ⟨(3199/12800),(803/3200),(289/400),(29/40)⟩
  data := momentData0002
  roots := ![977152283384711329925,27955653817110524049,97514362213911418,693743624852608046548,48374789624421150735]
  phase_lower := by decide +kernel
  phase_upper := by decide +kernel
  accepted := by decide +kernel

def leaf0450 : Leaf 80 where
  rectangle := ⟨(6411/25600),(803/3200),(577/800),(289/400)⟩
  data := momentData0002
  roots := ![871326736620576791692,24927389746357870606,85812461348971630,693743564344628624824,48374789583515596353]
  phase_lower := by decide +kernel
  phase_upper := by decide +kernel
  accepted := by decide +kernel

def leaf0451 : Leaf 80 where
  rectangle := ⟨(6411/25600),(803/3200),(18/25),(577/800)⟩
  data := momentData0002
  roots := ![940806813298191325003,24925152301412594668,85816163434529757,693743564344628624824,48374789583515596353]
  phase_lower := by decide +kernel
  phase_upper := by decide +kernel
  accepted := by decide +kernel

def leaf0452 : Leaf 80 where
  rectangle := ⟨(3199/12800),(6411/25600),(577/800),(289/400)⟩
  data := momentData0002
  roots := ![838187700836429224559,27621682220645000635,96385236583710603,693743558722832678346,48374789580385083384]
  phase_lower := by decide +kernel
  phase_upper := by decide +kernel
  accepted := by decide +kernel

def leaf0453 : Leaf 80 where
  rectangle := ⟨(3199/12800),(6411/25600),(18/25),(577/800)⟩
  data := momentData0002
  roots := ![907394921133448412456,27619452268259353670,96386996672326218,693743558722832678346,48374789580385083384]
  phase_lower := by decide +kernel
  phase_upper := by decide +kernel
  accepted := by decide +kernel

def leaf0454 : Leaf 80 where
  rectangle := ⟨(1593/6400),(3199/12800),(289/400),(29/40)⟩
  data := momentData0002
  roots := ![911383015552024732447,33327174543332650646,119760702033081263,693743612676894715919,48374789617367265941]
  phase_lower := by decide +kernel
  phase_upper := by decide +kernel
  accepted := by decide +kernel

def leaf0455 : Leaf 80 where
  rectangle := ⟨(1277/5120),(3199/12800),(577/800),(289/400)⟩
  data := momentData0002
  roots := ![805115640410217139523,30305213364836113646,107256678172025953,693743553145485030646,48374789577285309127]
  phase_lower := by decide +kernel
  phase_upper := by decide +kernel
  accepted := by decide +kernel

def leaf0456 : Leaf 80 where
  rectangle := ⟨(1277/5120),(3199/12800),(18/25),(577/800)⟩
  data := momentData0002
  roots := ![874050557436562174809,30302992496791288603,107256973909203524,693743553145485030646,48374789577285309127]
  phase_lower := by decide +kernel
  phase_upper := by decide +kernel
  accepted := by decide +kernel

def leaf0457 : Leaf 80 where
  rectangle := ⟨(1593/6400),(1277/5120),(577/800),(289/400)⟩
  data := momentData0002
  roots := ![772110555341940536584,32977962898089018997,118321657780306821,693743547612321445313,48374789574216036169]
  phase_lower := by decide +kernel
  phase_upper := by decide +kernel
  accepted := by decide +kernel

def leaf0458 : Leaf 80 where
  rectangle := ⟨(1593/6400),(1277/5120),(18/25),(577/800)⟩
  data := momentData0002
  roots := ![840773722207532612064,32975752295719489329,118320844263591529,693743547612321445313,48374789574216036169]
  phase_lower := by decide +kernel
  phase_upper := by decide +kernel
  accepted := by decide +kernel

def leaf0459 : Leaf 80 where
  rectangle := ⟨(79/320),(1593/6400),(29/40),(73/100)⟩
  data := momentData0002
  roots := ![1061683140720501427597,44749978911596161025,169165711309123601,693743716392328049747,48374789687794767221]
  phase_lower := by decide +kernel
  phase_upper := by decide +kernel
  accepted := by decide +kernel

def leaf0460 : Leaf 80 where
  rectangle := ⟨(3173/12800),(1593/6400),(289/400),(29/40)⟩
  data := momentData0002
  roots := ![845879234636798616829,38656427709105341826,142466586421287729,693743600689787069511,48374789610448718949]
  phase_lower := by decide +kernel
  phase_upper := by decide +kernel
  accepted := by decide +kernel

def leaf0461 : Leaf 80 where
  rectangle := ⟨(6359/25600),(1593/6400),(577/800),(289/400)⟩
  data := momentData0002
  roots := ![739172445631599415743,35639923549513374831,129509953749580840,693743542123078742813,48374789571177039594]
  phase_lower := by decide +kernel
  phase_upper := by decide +kernel
  accepted := by decide +kernel

def leaf0462 : Leaf 80 where
  rectangle := ⟨(6359/25600),(1593/6400),(18/25),(577/800)⟩
  data := momentData0002
  roots := ![807564415446359724218,35637724110199315499,129508297943491183,693743542123078742813,48374789571177039594]
  phase_lower := by decide +kernel
  phase_upper := by decide +kernel
  accepted := by decide +kernel

def leaf0463 : Leaf 80 where
  rectangle := ⟨(3173/12800),(6359/25600),(577/800),(289/400)⟩
  data := momentData0002
  roots := ![706301311279193776997,38291096433942764752,140773408601557622,693743536677494790034,48374789568168056998]
  phase_lower := by decide +kernel
  phase_upper := by decide +kernel
  accepted := by decide +kernel

def leaf0464 : Leaf 80 where
  rectangle := ⟨(3173/12800),(6359/25600),(18/25),(577/800)⟩
  data := momentData0002
  roots := ![774422637153043511272,38288908852374160681,140771114135671572,693743536677494790034,48374789568168056998]
  phase_lower := by decide +kernel
  phase_upper := by decide +kernel
  accepted := by decide +kernel

def leaf0465 : Leaf 80 where
  rectangle := ⟨(79/320),(3173/12800),(289/400),(29/40)⟩
  data := momentData0002
  roots := ![780640940639032983068,43943055239086247265,165314265628216385,693743588889087327156,48374789603663423027]
  phase_lower := by decide +kernel
  phase_upper := by decide +kernel
  accepted := by decide +kernel

def leaf0466 : Leaf 80 where
  rectangle := ⟨(6333/25600),(3173/12800),(577/800),(289/400)⟩
  data := momentData0002
  roots := ![673497152284723620348,40931488269027951043,152078160466529624,693743531275308508129,48374789565188863463]
  phase_lower := by decide +kernel
  phase_upper := by decide +kernel
  accepted := by decide +kernel

def leaf0467 : Leaf 80 where
  rectangle := ⟨(6333/25600),(3173/12800),(18/25),(577/800)⟩
  data := momentData0002
  roots := ![741348387327583973227,40929313091348345462,152075385026375462,693743531275308508129,48374789565188863463]
  phase_lower := by decide +kernel
  phase_upper := by decide +kernel
  accepted := by decide +kernel

def leaf0468 : Leaf 80 where
  rectangle := ⟨(79/320),(6333/25600),(577/800),(289/400)⟩
  data := momentData0002
  roots := ![640759968648188945796,43561109631539666387,163399849935149228,693743525916259862929,48374789562239221576]
  phase_lower := by decide +kernel
  phase_upper := by decide +kernel
  accepted := by decide +kernel

def leaf0469 : Leaf 80 where
  rectangle := ⟨(79/320),(6333/25600),(18/25),(577/800)⟩
  data := momentData0002
  roots := ![708341665969981110083,43558947292549582502,163396717423717876,693743525916259862929,48374789562239221576]
  phase_lower := by decide +kernel
  phase_upper := by decide +kernel
  accepted := by decide +kernel

def leaf0470 : Leaf 80 where
  rectangle := ⟨(777/3200),(79/320),(3/4),(19/25)⟩
  data := momentData0002
  roots := ![2785964858140611428016,67689868926051190443,271385129017825937,693743907616307559200,48374789815130946180]
  phase_lower := by decide +kernel
  phase_upper := by decide +kernel
  accepted := by decide +kernel

def leaf0471 : Leaf 80 where
  rectangle := ⟨(777/3200),(79/320),(37/50),(3/4)⟩
  data := momentData0002
  roots := ![2262787926238388765241,67643146214212626625,271609653701323513,693743907616307559200,48374789815130946180]
  phase_lower := by decide +kernel
  phase_upper := by decide +kernel
  accepted := by decide +kernel

def leaf0472 : Leaf 80 where
  rectangle := ⟨(191/800),(777/3200),(3/4),(19/25)⟩
  data := momentData0002
  roots := ![2874352953204597355450,88090519638797974281,361850794364651229,693743841522766738847,48374789772246993439]
  phase_lower := by decide +kernel
  phase_upper := by decide +kernel
  accepted := by decide +kernel

def leaf0473 : Leaf 80 where
  rectangle := ⟨(191/800),(777/3200),(37/50),(3/4)⟩
  data := momentData0002
  roots := ![2333430902403833183933,88051552320257340871,362199985863835224,693743841522766738847,48374789772246993439]
  phase_lower := by decide +kernel
  phase_upper := by decide +kernel
  accepted := by decide +kernel

def leaf0474 : Leaf 80 where
  rectangle := ⟨(1567/6400),(79/320),(73/100),(37/50)⟩
  data := momentData0002
  roots := ![1557675495972679313951,56114533096923156736,221132431289156925,693743689221697768272,48374789671231686750]
  phase_lower := by decide +kernel
  phase_upper := by decide +kernel
  accepted := by decide +kernel

def leaf0475 : Leaf 80 where
  rectangle := ⟨(777/3200),(1567/6400),(73/100),(147/200)⟩
  data := momentData0002
  roots := ![763451809324513842971,65622153926238620031,261086705630295050,693743662871408114322,48374789655287054177]
  phase_lower := by decide +kernel
  phase_upper := by decide +kernel
  accepted := by decide +kernel

def leaf0476 : Leaf 80 where
  rectangle := ⟨(777/3200),(1567/6400),(147/200),(37/50)⟩
  data := momentData0002
  roots := ![998726572101573823241,65644852753090905732,261084319850028579,693743662871408114322,48374789655287054177]
  phase_lower := by decide +kernel
  phase_upper := by decide +kernel
  accepted := by decide +kernel

def leaf0477 : Leaf 80 where
  rectangle := ⟨(1567/6400),(79/320),(29/40),(73/100)⟩
  data := momentData0002
  roots := ![933218124945073409309,55257677520632617770,215471406517877697,693743689221697768272,48374789671231686750]
  phase_lower := by decide +kernel
  phase_upper := by decide +kernel
  accepted := by decide +kernel

def leaf0478 : Leaf 80 where
  rectangle := ⟨(3147/12800),(79/320),(289/400),(29/40)⟩
  data := momentData0002
  roots := ![715668133558727831167,49186935451739730300,188141695594865329,693743577272614895765,48374789597009328926]
  phase_lower := by decide +kernel
  phase_upper := by decide +kernel
  accepted := by decide +kernel

def leaf0479 : Leaf 80 where
  rectangle := ⟨(6307/25600),(79/320),(577/800),(289/400)⟩
  data := momentData0002
  roots := ![608089760369589753342,46179973826684623032,174720591695490223,693743520600089867559,48374789559318893925]
  phase_lower := by decide +kernel
  phase_upper := by decide +kernel
  accepted := by decide +kernel

def leaf0480 : Leaf 80 where
  rectangle := ⟨(6307/25600),(79/320),(18/25),(577/800)⟩
  data := momentData0002
  roots := ![675402473080234921839,46177824676089610100,174717200803027354,693743520600089867559,48374789559318893925]
  phase_lower := by decide +kernel
  phase_upper := by decide +kernel
  accepted := by decide +kernel

def leaf0481 : Leaf 80 where
  rectangle := ⟨(3147/12800),(6307/25600),(577/800),(289/400)⟩
  data := momentData0002
  roots := ![575486527448926042984,48788096132933564102,186027013884650338,693743515326540576340,48374789556427643096]
  phase_lower := by decide +kernel
  phase_upper := by decide +kernel
  accepted := by decide +kernel

def leaf0482 : Leaf 80 where
  rectangle := ⟨(3147/12800),(6307/25600),(18/25),(577/800)⟩
  data := momentData0002
  roots := ![642530808658345408497,48785960454292394406,186023444201644508,693743515326540576340,48374789556427643096]
  phase_lower := by decide +kernel
  phase_upper := by decide +kernel
  accepted := by decide +kernel

def leaf0483 : Leaf 80 where
  rectangle := ⟨(1567/6400),(3147/12800),(289/400),(29/40)⟩
  data := momentData0002
  roots := ![650960813395883161123,54388065792221690988,210859222737009397,693743565838206297892,48374789590484399894]
  phase_lower := by decide +kernel
  phase_upper := by decide +kernel
  accepted := by decide +kernel

def leaf0484 : Leaf 80 where
  rectangle := ⟨(6281/25600),(3147/12800),(577/800),(289/400)⟩
  data := momentData0002
  roots := ![542950269886197814720,51385493284501560578,197308958349017690,693743510095355085657,48374789553565244173]
  phase_lower := by decide +kernel
  phase_upper := by decide +kernel
  accepted := by decide +kernel

def leaf0485 : Leaf 80 where
  rectangle := ⟨(6281/25600),(3147/12800),(18/25),(577/800)⟩
  data := momentData0002
  roots := ![609726672704312570052,51383371309182165334,197305274788109836,693743510095355085657,48374789553565244173]
  phase_lower := by decide +kernel
  phase_upper := by decide +kernel
  accepted := by decide +kernel

def leaf0486 : Leaf 80 where
  rectangle := ⟨(1567/6400),(6281/25600),(577/800),(289/400)⟩
  data := momentData0002
  roots := ![510480987681405068558,53972183108578226625,208558599657715990,693743504906277527865,48374789550731459742]
  phase_lower := by decide +kernel
  phase_upper := by decide +kernel
  accepted := by decide +kernel

def leaf0487 : Leaf 80 where
  rectangle := ⟨(1567/6400),(6281/25600),(18/25),(577/800)⟩
  data := momentData0002
  roots := ![576990065218136406510,53970075026220588964,208554855698699517,693743504906277527865,48374789550731459742]
  phase_lower := by decide +kernel
  phase_upper := by decide +kernel
  accepted := by decide +kernel

def leaf0488 : Leaf 80 where
  rectangle := ⟨(777/3200),(1567/6400),(29/40),(73/100)⟩
  data := momentData0002
  roots := ![805795680379653842063,65596738394053865481,261061333532173353,693743662871408114322,48374789655287054177]
  phase_lower := by decide +kernel
  phase_upper := by decide +kernel
  accepted := by decide +kernel

def leaf0489 : Leaf 80 where
  rectangle := ⟨(3121/12800),(1567/6400),(289/400),(29/40)⟩
  data := momentData0002
  roots := ![586518980150498972939,59546509064121580546,233414042295408812,693743554583715100290,48374789584086624171]
  phase_lower := by decide +kernel
  phase_upper := by decide +kernel
  accepted := by decide +kernel

def leaf0490 : Leaf 80 where
  rectangle := ⟨(1251/5120),(1567/6400),(577/800),(289/400)⟩
  data := momentData0002
  roots := ![478078680834547804490,56548184265886466560,219769835512490621,693743499759053075642,48374789547926077383]
  phase_lower := by decide +kernel
  phase_upper := by decide +kernel
  accepted := by decide +kernel

def leaf0491 : Leaf 80 where
  rectangle := ⟨(1251/5120),(1567/6400),(18/25),(577/800)⟩
  data := momentData0002
  roots := ![544320986199816917867,56546090232371503696,219766075617472779,693743499759053075642,48374789547926077383]
  phase_lower := by decide +kernel
  phase_upper := by decide +kernel
  accepted := by decide +kernel

def leaf0492 : Leaf 80 where
  rectangle := ⟨(3121/12800),(1251/5120),(577/800),(289/400)⟩
  data := momentData0002
  roots := ![445743349345626022518,59113516061790427729,230937856859834839,693743494653427932404,48374789545148847185]
  phase_lower := by decide +kernel
  phase_upper := by decide +kernel
  accepted := by decide +kernel

def leaf0493 : Leaf 80 where
  rectangle := ⟨(3121/12800),(1251/5120),(18/25),(577/800)⟩
  data := momentData0002
  roots := ![511719435649354104125,59111436205395735248,230934118295192830,693743494653427932404,48374789545148847185]
  phase_lower := by decide +kernel
  phase_upper := by decide +kernel
  accepted := by decide +kernel

def leaf0494 : Leaf 80 where
  rectangle := ⟨(777/3200),(3121/12800),(289/400),(29/40)⟩
  data := momentData0002
  roots := ![522342633822575266611,64662366369609329061,255773559420729669,693743543507011846828,48374789577814039976]
  phase_lower := by decide +kernel
  phase_upper := by decide +kernel
  accepted := by decide +kernel

def leaf0495 : Leaf 80 where
  rectangle := ⟨(6229/25600),(3121/12800),(577/800),(289/400)⟩
  data := momentData0002
  roots := ![413474993214639722645,61668198306542018662,242058839396787298,693743489589149336666,48374789542399569223]
  phase_lower := by decide +kernel
  phase_upper := by decide +kernel
  accepted := by decide +kernel

def leaf0496 : Leaf 80 where
  rectangle := ⟨(6229/25600),(3121/12800),(18/25),(577/800)⟩
  data := momentData0002
  roots := ![479185413566747965284,61666132732757941979,242055153625235876,693743489589149336666,48374789542399569223]
  phase_lower := by decide +kernel
  phase_upper := by decide +kernel
  accepted := by decide +kernel

def leaf0497 : Leaf 80 where
  rectangle := ⟨(777/3200),(6229/25600),(577/800),(289/400)⟩
  data := momentData0002
  roots := ![381273612441588904868,64212251210372655087,253129718619398571,693743484565965552456,48374789539677993589]
  phase_lower := by decide +kernel
  phase_upper := by decide +kernel
  accepted := by decide +kernel

def leaf0498 : Leaf 80 where
  rectangle := ⟨(777/3200),(6229/25600),(18/25),(577/800)⟩
  data := momentData0002
  roots := ![446718919951998501342,64210200005713936017,253126112376364805,693743484565965552456,48374789539677993589]
  phase_lower := by decide +kernel
  phase_upper := by decide +kernel
  accepted := by decide +kernel

def leaf0499 : Leaf 80 where
  rectangle := ⟨(1541/6400),(777/3200),(147/200),(37/50)⟩
  data := momentData0002
  roots := ![1030413627844509871742,75812945604548823590,305744543182870122,693743637322837703572,48374789639942376294]
  phase_lower := by decide +kernel
  phase_upper := by decide +kernel
  accepted := by decide +kernel

def leaf0500 : Leaf 80 where
  rectangle := ⟨(1541/6400),(777/3200),(73/100),(147/200)⟩
  data := momentData0002
  roots := ![790643173405884266635,75791192549030842777,305757861062896738,693743637322837703572,48374789639942376294]
  phase_lower := by decide +kernel
  phase_upper := by decide +kernel
  accepted := by decide +kernel

def leaf0501 : Leaf 80 where
  rectangle := ⟨(191/800),(1541/6400),(147/200),(37/50)⟩
  data := momentData0002
  roots := ![1061820641558639896170,85812227238879014218,349411905363652796,693743612557648243877,48374789625179584736]
  phase_lower := by decide +kernel
  phase_upper := by decide +kernel
  accepted := by decide +kernel

def leaf0502 : Leaf 80 where
  rectangle := ⟨(191/800),(1541/6400),(73/100),(147/200)⟩
  data := momentData0002
  roots := ![817592093920893393970,85791474218795675721,349439058277959650,693743612557648243877,48374789625179584736]
  phase_lower := by decide +kernel
  phase_upper := by decide +kernel
  accepted := by decide +kernel

def leaf0503 : Leaf 80 where
  rectangle := ⟨(1541/6400),(777/3200),(29/40),(73/100)⟩
  data := momentData0002
  roots := ![679415807024242725859,75766646944870276960,305743079841277170,693743637322837703572,48374789639942376294]
  phase_lower := by decide +kernel
  phase_upper := by decide +kernel
  accepted := by decide +kernel

def leaf0504 : Leaf 80 where
  rectangle := ⟨(619/2560),(777/3200),(289/400),(29/40)⟩
  data := momentData0002
  roots := ![458431774412112042144,69735762464527483384,277916961524744052,693743532605983986184,48374789571664660539]
  phase_lower := by decide +kernel
  phase_upper := by decide +kernel
  accepted := by decide +kernel

def leaf0505 : Leaf 80 where
  rectangle := ⟨(6203/25600),(777/3200),(577/800),(289/400)⟩
  data := momentData0002
  roots := ![349139207026473569188,66745695303698781255,264148023362099816,693743479583625877153,48374789536983907860]
  phase_lower := by decide +kernel
  phase_upper := by decide +kernel
  accepted := by decide +kernel

def leaf0506 : Leaf 80 where
  rectangle := ⟨(6203/25600),(777/3200),(18/25),(577/800)⟩
  data := momentData0002
  roots := ![414319954805105712302,66743658538753075220,264144519497312736,693743479583625877153,48374789536983907860]
  phase_lower := by decide +kernel
  phase_upper := by decide +kernel
  accepted := by decide +kernel

def leaf0507 : Leaf 80 where
  rectangle := ⟨(619/2560),(6203/25600),(577/800),(289/400)⟩
  data := momentData0002
  roots := ![317071776969293715604,69268551375696498964,275111750944540817,693743474641880627554,48374789534317087119]
  phase_lower := by decide +kernel
  phase_upper := by decide +kernel
  accepted := by decide +kernel

def leaf0508 : Leaf 80 where
  rectangle := ⟨(619/2560),(6203/25600),(18/25),(577/800)⟩
  data := momentData0002
  roots := ![381988518126069598162,69266529107586037301,275108369086904091,693743474641880627554,48374789534317087119]
  phase_lower := by decide +kernel
  phase_upper := by decide +kernel
  accepted := by decide +kernel

def leaf0509 : Leaf 80 where
  rectangle := ⟨(1541/6400),(619/2560),(289/400),(29/40)⟩
  data := momentData0002
  roots := ![394786401919109299534,74766837355661244885,299830659972022968,693743521878535804753,48374789565636536576]
  phase_lower := by decide +kernel
  phase_upper := by decide +kernel
  accepted := by decide +kernel

def leaf0510 : Leaf 80 where
  rectangle := ⟨(6177/25600),(619/2560),(577/800),(289/400)⟩
  data := momentData0002
  roots := ![285071322270049344117,71780840426494251696,286019272354017541,693743469740481150322,48374789531677293954]
  phase_lower := by decide +kernel
  phase_upper := by decide +kernel
  accepted := by decide +kernel

def leaf0511 : Leaf 80 where
  rectangle := ⟨(6177/25600),(619/2560),(18/25),(577/800)⟩
  data := momentData0002
  roots := ![349724609914890158921,71778832700881183266,286016029441963210,693743469740481150322,48374789531677293954]
  phase_lower := by decide +kernel
  phase_upper := by decide +kernel
  accepted := by decide +kernel

end Erdos513.Certificates.ArithmeticA8Data
