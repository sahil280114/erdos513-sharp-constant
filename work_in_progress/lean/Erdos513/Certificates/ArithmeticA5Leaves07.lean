import Erdos513.Certificates.ArithmeticA5Moments07
import Erdos513.Certificates.ArithmeticA5Moments08
import Erdos513.Certificates.ArithmeticA5Moments09

/- Original A5 integer rows with proposed endpoint enclosures. All proof
fields below are checked in the Lean kernel; no external computation is trusted. -/
set_option maxHeartbeats 0
set_option maxRecDepth 300000
set_option Elab.async false

namespace Erdos513.Certificates.ArithmeticA5Data
open ArithmeticA5Certificate ArithmeticRows EndpointInterval
open ArithmeticGroupedMoments

def leaf0448 : Leaf 80 where
  rectangle := ⟨(69/400),(7/40),(313/400),(79/100)⟩
  data := momentData0119
  roots := ![1857742911402756973148,44007550403845210117,4634289272817150606663,519137277159979605924,39395134155148562512]
  phase_lower := by decide +kernel
  phase_upper := by decide +kernel
  accepted := by decide +kernel

def leaf0449 : Leaf 80 where
  rectangle := ⟨(69/400),(7/40),(31/40),(313/400)⟩
  data := momentData0119
  roots := ![1382888437921867912182,184279191861730909454,4634289272817150606663,519137277159979605924,39395134155148562512]
  phase_lower := by decide +kernel
  phase_upper := by decide +kernel
  accepted := by decide +kernel

def leaf0450 : Leaf 80 where
  rectangle := ⟨(17/100),(69/400),(313/400),(79/100)⟩
  data := momentData0123
  roots := ![1335811361049451810273,52651552929618389191,4637664906165059365069,492902882164422450373,38137607109184256789]
  phase_lower := by decide +kernel
  phase_upper := by decide +kernel
  accepted := by decide +kernel

def leaf0451 : Leaf 80 where
  rectangle := ⟨(17/100),(69/400),(31/40),(313/400)⟩
  data := momentData0123
  roots := ![1619374772200322390486,276502018282855737702,4637664906165059365069,492902882164422450373,38137607109184256789]
  phase_lower := by decide +kernel
  phase_upper := by decide +kernel
  accepted := by decide +kernel

def leaf0452 : Leaf 80 where
  rectangle := ⟨(69/400),(7/40),(307/400),(31/40)⟩
  data := momentData0120
  roots := ![1774100938615648081919,51531312080029185795,5192971976652819362485,413745603255849929969,35910790176166573810]
  phase_lower := by decide +kernel
  phase_upper := by decide +kernel
  accepted := by decide +kernel

def leaf0453 : Leaf 80 where
  rectangle := ⟨(69/400),(7/40),(19/25),(307/400)⟩
  data := momentData0120
  roots := ![1292778001065786321793,222966290735115351778,5192971976652819362485,413745603255849929969,35910790176166573810]
  phase_lower := by decide +kernel
  phase_upper := by decide +kernel
  accepted := by decide +kernel

def leaf0454 : Leaf 80 where
  rectangle := ⟨(17/100),(69/400),(307/400),(31/40)⟩
  data := momentData0124
  roots := ![1312335129478225267502,51861238443175903625,6240534832441865101704,205850136209431724901,28568958061312081452]
  phase_lower := by decide +kernel
  phase_upper := by decide +kernel
  accepted := by decide +kernel

def leaf0455 : Leaf 80 where
  rectangle := ⟨(17/100),(69/400),(19/25),(307/400)⟩
  data := momentData0124
  roots := ![1583598513662450161749,251785154265350703729,6240534832441865101704,205850136209431724901,28568958061312081452]
  phase_lower := by decide +kernel
  phase_upper := by decide +kernel
  accepted := by decide +kernel

def leaf0456 : Leaf 80 where
  rectangle := ⟨(4/25),(17/100),(17/20),(22/25)⟩
  data := momentData0126
  roots := ![5363433544437313296887,86700948035726781219,85595515126468041,1237979502291415375134,54650552082032180393]
  phase_lower := by decide +kernel
  phase_upper := by decide +kernel
  accepted := by decide +kernel

def leaf0457 : Leaf 80 where
  rectangle := ⟨(4/25),(17/100),(41/50),(167/200)⟩
  data := momentData0125
  roots := ![2739163708865295199672,55036088955666225217,1959969743275525327983,959155124585478779697,49979767019604345176]
  phase_lower := by decide +kernel
  phase_upper := by decide +kernel
  accepted := by decide +kernel

def leaf0458 : Leaf 80 where
  rectangle := ⟨(4/25),(17/100),(167/200),(17/20)⟩
  data := momentData0125
  roots := ![4137561481713907852028,0,1959969743275525327983,959155124585478779697,49979767019604345176]
  phase_lower := by decide +kernel
  phase_upper := by decide +kernel
  accepted := by decide +kernel

def leaf0459 : Leaf 80 where
  rectangle := ⟨(3/20),(4/25),(17/20),(22/25)⟩
  data := momentData0127
  roots := ![5310492237192948553530,80756924541031911648,19949777121131177474,1239417547885835154515,54511048022615725392]
  phase_lower := by decide +kernel
  phase_upper := by decide +kernel
  accepted := by decide +kernel

def leaf0460 : Leaf 80 where
  rectangle := ⟨(31/200),(4/25),(41/50),(17/20)⟩
  data := momentData0125
  roots := ![5260360861356949107391,103748063211197528541,1959955417231363804086,959155017890508517506,49979766967788159416]
  phase_lower := by decide +kernel
  phase_upper := by decide +kernel
  accepted := by decide +kernel

def leaf0461 : Leaf 80 where
  rectangle := ⟨(3/20),(31/200),(41/50),(167/200)⟩
  data := momentData0128
  roots := ![3357161249268845926101,468171958937859213019,721043912268807667932,1128520130552895507346,52445097407274903885]
  phase_lower := by decide +kernel
  phase_upper := by decide +kernel
  accepted := by decide +kernel

def leaf0462 : Leaf 80 where
  rectangle := ⟨(3/20),(31/200),(167/200),(17/20)⟩
  data := momentData0128
  roots := ![2671701116834941482789,60584078729189951523,721043912268807667932,1128520130552895507346,52445097407274903885]
  phase_lower := by decide +kernel
  phase_upper := by decide +kernel
  accepted := by decide +kernel

def leaf0463 : Leaf 80 where
  rectangle := ⟨(33/200),(17/100),(161/200),(41/50)⟩
  data := momentData0130
  roots := ![2686792368319530242340,80129374496858571933,3053771346536577765036,770656319284082078565,45722590049174718457]
  phase_lower := by decide +kernel
  phase_upper := by decide +kernel
  accepted := by decide +kernel

def leaf0464 : Leaf 80 where
  rectangle := ⟨(33/200),(17/100),(79/100),(161/200)⟩
  data := momentData0130
  roots := ![3328095459991586460444,488072618304782459904,3053771346536577765036,770656319284082078565,45722590049174718457]
  phase_lower := by decide +kernel
  phase_upper := by decide +kernel
  accepted := by decide +kernel

def leaf0465 : Leaf 80 where
  rectangle := ⟨(4/25),(33/200),(161/200),(41/50)⟩
  data := momentData0130
  roots := ![2992432987472972106892,85908817501058734205,3053760967890070311635,770656374175756239513,45722590084510527971]
  phase_lower := by decide +kernel
  phase_upper := by decide +kernel
  accepted := by decide +kernel

def leaf0466 : Leaf 80 where
  rectangle := ⟨(4/25),(33/200),(79/100),(161/200)⟩
  data := momentData0130
  roots := ![3113919129854584271981,493223151859557668018,3053760967890070311635,770656374175756239513,45722590084510527971]
  phase_lower := by decide +kernel
  phase_upper := by decide +kernel
  accepted := by decide +kernel

def leaf0467 : Leaf 80 where
  rectangle := ⟨(67/400),(17/100),(313/400),(79/100)⟩
  data := momentData0132
  roots := ![1333026767243049993693,52200802874094066061,4668007146265629592331,488025090406042843982,37992445070090625389]
  phase_lower := by decide +kernel
  phase_upper := by decide +kernel
  accepted := by decide +kernel

def leaf0468 : Leaf 80 where
  rectangle := ⟨(67/400),(17/100),(31/40),(313/400)⟩
  data := momentData0132
  roots := ![1615663959615936766173,274393299207886367788,4668007146265629592331,488025090406042843982,37992445070090625389]
  phase_lower := by decide +kernel
  phase_upper := by decide +kernel
  accepted := by decide +kernel

def leaf0469 : Leaf 80 where
  rectangle := ⟨(33/200),(67/400),(313/400),(79/100)⟩
  data := momentData0132
  roots := ![1459421390021078876717,54277442771418068977,4668000442287424676156,488025153641418856801,37992445107997922687]
  phase_lower := by decide +kernel
  phase_upper := by decide +kernel
  accepted := by decide +kernel

def leaf0470 : Leaf 80 where
  rectangle := ⟨(33/200),(67/400),(31/40),(313/400)⟩
  data := momentData0132
  roots := ![1484693853047301721716,276291998474581178989,4668000442287424676156,488025153641418856801,37992445107997922687]
  phase_lower := by decide +kernel
  phase_upper := by decide +kernel
  accepted := by decide +kernel

def leaf0471 : Leaf 80 where
  rectangle := ⟨(67/400),(17/100),(307/400),(31/40)⟩
  data := momentData0133
  roots := ![1289827927758803132677,67953601415657948188,6107668406960967565822,206797471361471761521,28132227713693054258]
  phase_lower := by decide +kernel
  phase_upper := by decide +kernel
  accepted := by decide +kernel

def leaf0472 : Leaf 80 where
  rectangle := ⟨(67/400),(17/100),(19/25),(307/400)⟩
  data := momentData0133
  roots := ![1559480752126361724727,335070553301975430965,6107668406960967565822,206797471361471761521,28132227713693054258]
  phase_lower := by decide +kernel
  phase_upper := by decide +kernel
  accepted := by decide +kernel

def leaf0473 : Leaf 80 where
  rectangle := ⟨(33/200),(67/400),(307/400),(31/40)⟩
  data := momentData0133
  roots := ![1389738659975781905349,69007705441790614893,6107661083644573268011,206797568894918881475,28132227764854843163]
  phase_lower := by decide +kernel
  phase_upper := by decide +kernel
  accepted := by decide +kernel

def leaf0474 : Leaf 80 where
  rectangle := ⟨(33/200),(67/400),(19/25),(307/400)⟩
  data := momentData0133
  roots := ![1404311698604463687565,335935138117244221594,6107661083644573268011,206797568894918881475,28132227764854843163]
  phase_lower := by decide +kernel
  phase_upper := by decide +kernel
  accepted := by decide +kernel

def leaf0475 : Leaf 80 where
  rectangle := ⟨(13/80),(33/200),(31/40),(313/400)⟩
  data := momentData0132
  roots := ![1364373173965735986934,278132730341975521607,4667994031868330466374,488025213141723978938,37992445143133810979]
  phase_lower := by decide +kernel
  phase_upper := by decide +kernel
  accepted := by decide +kernel

def leaf0476 : Leaf 80 where
  rectangle := ⟨(13/80),(33/200),(313/400),(79/100)⟩
  data := momentData0132
  roots := ![1594731847774271597737,56290843301962893106,4667994031868330466374,488025213141723978938,37992445143133810979]
  phase_lower := by decide +kernel
  phase_upper := by decide +kernel
  accepted := by decide +kernel

def leaf0477 : Leaf 80 where
  rectangle := ⟨(4/25),(13/80),(31/40),(313/400)⟩
  data := momentData0132
  roots := ![1290301184307057945799,279916392714247203367,4667987906310343334654,488025269074903202445,37992445175662816428]
  phase_lower := by decide +kernel
  phase_upper := by decide +kernel
  accepted := by decide +kernel

def leaf0478 : Leaf 80 where
  rectangle := ⟨(4/25),(13/80),(313/400),(79/100)⟩
  data := momentData0132
  roots := ![1727961103178136017234,58241981652766705489,4667987906310343334654,488025269074903202445,37992445175662816428]
  phase_lower := by decide +kernel
  phase_upper := by decide +kernel
  accepted := by decide +kernel

def leaf0479 : Leaf 80 where
  rectangle := ⟨(13/80),(33/200),(307/400),(31/40)⟩
  data := momentData0133
  roots := ![1500416644246131255144,70028847950235053168,6107654081001937581652,206797660689312163978,28132227812284127368]
  phase_lower := by decide +kernel
  phase_upper := by decide +kernel
  accepted := by decide +kernel

def leaf0480 : Leaf 80 where
  rectangle := ⟨(13/80),(33/200),(19/25),(307/400)⟩
  data := momentData0133
  roots := ![1260731142059345599699,336772375756697372934,6107654081001937581652,206797660689312163978,28132227812284127368]
  phase_lower := by decide +kernel
  phase_upper := by decide +kernel
  accepted := by decide +kernel

def leaf0481 : Leaf 80 where
  rectangle := ⟨(4/25),(13/80),(307/400),(31/40)⟩
  data := momentData0134
  roots := ![1276149798629848608217,63893406339423445566,6397089794630661814531,167034132814024390867,26284754129777076289]
  phase_lower := by decide +kernel
  phase_upper := by decide +kernel
  accepted := by decide +kernel

def leaf0482 : Leaf 80 where
  rectangle := ⟨(4/25),(13/80),(19/25),(307/400)⟩
  data := momentData0134
  roots := ![1542831507466173262496,315156827510571860615,6397089794630661814531,167034132814024390867,26284754129777076289]
  phase_lower := by decide +kernel
  phase_upper := by decide +kernel
  accepted := by decide +kernel

def leaf0483 : Leaf 80 where
  rectangle := ⟨(31/200),(4/25),(161/200),(41/50)⟩
  data := momentData0135
  roots := ![2594175344682903261867,88390315089267817626,3691865185035143478729,656353758531237247619,42735853010356826393]
  phase_lower := by decide +kernel
  phase_upper := by decide +kernel
  accepted := by decide +kernel

def leaf0484 : Leaf 80 where
  rectangle := ⟨(31/200),(4/25),(79/100),(161/200)⟩
  data := momentData0135
  roots := ![3215976628769985567593,547044795832499101215,3691865185035143478729,656353758531237247619,42735853010356826393]
  phase_lower := by decide +kernel
  phase_upper := by decide +kernel
  accepted := by decide +kernel

def leaf0485 : Leaf 80 where
  rectangle := ⟨(3/20),(31/200),(161/200),(41/50)⟩
  data := momentData0135
  roots := ![2872036488717621218254,93279651422121377882,3691856243642892666757,656353805521547839906,42735853039397949038]
  phase_lower := by decide +kernel
  phase_upper := by decide +kernel
  accepted := by decide +kernel

def leaf0486 : Leaf 80 where
  rectangle := ⟨(3/20),(31/200),(79/100),(161/200)⟩
  data := momentData0135
  roots := ![3009375138591950974281,551360522623837549425,3691856243642892666757,656353805521547839906,42735853039397949038]
  phase_lower := by decide +kernel
  phase_upper := by decide +kernel
  accepted := by decide +kernel

def leaf0487 : Leaf 80 where
  rectangle := ⟨(63/400),(4/25),(31/40),(313/400)⟩
  data := momentData0132
  roots := ![1271098391841531501703,281643883495574031997,4667982057046324019548,488025321603790610519,37992445205741987459]
  phase_lower := by decide +kernel
  phase_upper := by decide +kernel
  accepted := by decide +kernel

def leaf0488 : Leaf 80 where
  rectangle := ⟨(63/400),(4/25),(313/400),(79/100)⟩
  data := momentData0132
  roots := ![1859109156232672135212,60131835010867673173,4667982057046324019548,488025321603790610519,37992445205741987459]
  phase_lower := by decide +kernel
  phase_upper := by decide +kernel
  accepted := by decide +kernel

def leaf0489 : Leaf 80 where
  rectangle := ⟨(31/200),(63/400),(31/40),(313/400)⟩
  data := momentData0132
  roots := ![1306617513715893532784,283316100590133815226,4667976475639992604395,488025370886188327360,37992445233521244778]
  phase_lower := by decide +kernel
  phase_upper := by decide +kernel
  accepted := by decide +kernel

def leaf0490 : Leaf 80 where
  rectangle := ⟨(31/200),(63/400),(313/400),(79/100)⟩
  data := momentData0132
  roots := ![1988176006937879951665,61961380563303963205,4667976475639992604395,488025370886188327360,37992445233521244778]
  phase_lower := by decide +kernel
  phase_upper := by decide +kernel
  accepted := by decide +kernel

def leaf0491 : Leaf 80 where
  rectangle := ⟨(63/400),(4/25),(307/400),(31/40)⟩
  data := momentData0136
  roots := ![1273359603528284113620,62174241458346656074,6445239092661253767008,159671178408271802767,26077755496589666502]
  phase_lower := by decide +kernel
  phase_upper := by decide +kernel
  accepted := by decide +kernel

def leaf0492 : Leaf 80 where
  rectangle := ⟨(63/400),(4/25),(19/25),(307/400)⟩
  data := momentData0136
  roots := ![1539101805915189350279,306790489587119556444,6445239092661253767008,159671178408271802767,26077755496589666502]
  phase_lower := by decide +kernel
  phase_upper := by decide +kernel
  accepted := by decide +kernel

def leaf0493 : Leaf 80 where
  rectangle := ⟨(31/200),(63/400),(307/400),(31/40)⟩
  data := momentData0136
  roots := ![1369126771452235776380,63249378626486133939,6445233690130443683668,159671259980023369422,26077755536941687449]
  phase_lower := by decide +kernel
  phase_upper := by decide +kernel
  accepted := by decide +kernel

def leaf0494 : Leaf 80 where
  rectangle := ⟨(31/200),(63/400),(19/25),(307/400)⟩
  data := momentData0136
  roots := ![1398715588678775368133,307694052062737006501,6445233690130443683668,159671259980023369422,26077755536941687449]
  phase_lower := by decide +kernel
  phase_upper := by decide +kernel
  accepted := by decide +kernel

def leaf0495 : Leaf 80 where
  rectangle := ⟨(61/400),(31/200),(31/40),(79/100)⟩
  data := momentData0137
  roots := ![2255661253066848246291,401429018335666990045,5659968503305978495786,291090773889018358288,30937411594358174937]
  phase_lower := by decide +kernel
  phase_upper := by decide +kernel
  accepted := by decide +kernel

def leaf0496 : Leaf 80 where
  rectangle := ⟨(3/20),(61/400),(31/40),(79/100)⟩
  data := momentData0137
  roots := ![2203103095953224369306,402601962090198911589,5659963822743525833757,291090832921991551429,30937411626367925823]
  phase_lower := by decide +kernel
  phase_upper := by decide +kernel
  accepted := by decide +kernel

def leaf0497 : Leaf 80 where
  rectangle := ⟨(61/400),(31/200),(307/400),(31/40)⟩
  data := momentData0136
  roots := ![1474305254896838717121,64288878121368946667,6445228538828827987277,159671336452784044856,26077755574167476042]
  phase_lower := by decide +kernel
  phase_upper := by decide +kernel
  accepted := by decide +kernel

def leaf0498 : Leaf 80 where
  rectangle := ⟨(61/400),(31/200),(19/25),(307/400)⟩
  data := momentData0136
  roots := ![1266173294694366348866,308567380377895536965,6445228538828827987277,159671336452784044856,26077755574167476042]
  phase_lower := by decide +kernel
  phase_upper := by decide +kernel
  accepted := by decide +kernel

def leaf0499 : Leaf 80 where
  rectangle := ⟨(3/20),(61/400),(307/400),(31/40)⟩
  data := momentData0136
  roots := ![1577754943132067174981,65293339091026346508,6445223630844483786583,159671408069427452351,26077755608463870516]
  phase_lower := by decide +kernel
  phase_upper := by decide +kernel
  accepted := by decide +kernel

def leaf0500 : Leaf 80 where
  rectangle := ⟨(3/20),(61/400),(19/25),(307/400)⟩
  data := momentData0136
  roots := ![1171978304856554875755,309410987218248452179,6445223630844483786583,159671408069427452351,26077755608463870516]
  phase_lower := by decide +kernel
  phase_upper := by decide +kernel
  accepted := by decide +kernel

def leaf0501 : Leaf 80 where
  rectangle := ⟨(21/100),(23/100),(47/50),1⟩
  data := momentData0138
  roots := ![15989544024383928890550,138180327828505386310,337753820551267688,1274827553399550410380,58025513396101686997]
  phase_lower := by decide +kernel
  phase_upper := by decide +kernel
  accepted := by decide +kernel

def leaf0502 : Leaf 80 where
  rectangle := ⟨(21/100),(23/100),(22/25),(47/50)⟩
  data := momentData0138
  roots := ![9403979534378474021042,75466859715120486795,337753820551267688,1274827553399550410380,58025513396101686997]
  phase_lower := by decide +kernel
  phase_upper := by decide +kernel
  accepted := by decide +kernel

def leaf0503 : Leaf 80 where
  rectangle := ⟨(19/100),(21/100),(47/50),1⟩
  data := momentData0139
  roots := ![8709538188849100390239,38834926248832005988,207852415438845711,1246688376385400388680,57469267112920219912]
  phase_lower := by decide +kernel
  phase_upper := by decide +kernel
  accepted := by decide +kernel

def leaf0504 : Leaf 80 where
  rectangle := ⟨(19/100),(21/100),(22/25),(47/50)⟩
  data := momentData0138
  roots := ![11845903910999362923783,66518059028056235583,336456617192972762,1274825395577871476812,58025512191410139132]
  phase_lower := by decide +kernel
  phase_upper := by decide +kernel
  accepted := by decide +kernel

def leaf0505 : Leaf 80 where
  rectangle := ⟨(11/50),(23/100),(17/20),(22/25)⟩
  data := momentData0141
  roots := ![5853810332688513565605,24122637436300745086,189853820422458669,1274194740463457246040,57464690614384966263]
  phase_lower := by decide +kernel
  phase_upper := by decide +kernel
  accepted := by decide +kernel

def leaf0506 : Leaf 80 where
  rectangle := ⟨(11/50),(23/100),(41/50),(17/20)⟩
  data := momentData0141
  roots := ![7526722118987226270850,24618901884388714120,189853820422458669,1274194740463457246040,57464690614384966263]
  phase_lower := by decide +kernel
  phase_upper := by decide +kernel
  accepted := by decide +kernel

def leaf0507 : Leaf 80 where
  rectangle := ⟨(21/100),(11/50),(17/20),(22/25)⟩
  data := momentData0142
  roots := ![5804514302528302227398,22914035266829432001,150742184052414991,1275635458137032693833,57357986182248231776]
  phase_lower := by decide +kernel
  phase_upper := by decide +kernel
  accepted := by decide +kernel

def leaf0508 : Leaf 80 where
  rectangle := ⟨(21/100),(11/50),(41/50),(17/20)⟩
  data := momentData0142
  roots := ![7482095694147928058754,23408324168384906316,150742184052414991,1275635458137032693833,57357986182248231776]
  phase_lower := by decide +kernel
  phase_upper := by decide +kernel
  accepted := by decide +kernel

def leaf0509 : Leaf 80 where
  rectangle := ⟨(9/40),(23/100),(161/200),(41/50)⟩
  data := momentData0144
  roots := ![3212216920290390336673,13268994155998521402,91694444856545289,1274795236247743928863,56343710392069805401]
  phase_lower := by decide +kernel
  phase_upper := by decide +kernel
  accepted := by decide +kernel

def leaf0510 : Leaf 80 where
  rectangle := ⟨(9/40),(23/100),(79/100),(161/200)⟩
  data := momentData0144
  roots := ![3940118162071810357638,13351869559872304751,91694444856545289,1274795236247743928863,56343710392069805401]
  phase_lower := by decide +kernel
  phase_upper := by decide +kernel
  accepted := by decide +kernel

def leaf0511 : Leaf 80 where
  rectangle := ⟨(11/50),(9/40),(161/200),(41/50)⟩
  data := momentData0145
  roots := ![3164519949204859107590,12873077389177648126,324237127857782359460,1229021768309163775202,55616551689294851413]
  phase_lower := by decide +kernel
  phase_upper := by decide +kernel
  accepted := by decide +kernel

end Erdos513.Certificates.ArithmeticA5Data
