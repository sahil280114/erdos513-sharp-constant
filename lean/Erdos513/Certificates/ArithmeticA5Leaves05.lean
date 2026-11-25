import Erdos513.Certificates.ArithmeticA5Moments05
import Erdos513.Certificates.ArithmeticA5Moments06

/- Original A5 integer rows with proposed endpoint enclosures. All proof
fields below are checked in the Lean kernel; no external computation is trusted. -/
set_option maxHeartbeats 0
set_option maxRecDepth 300000
set_option Elab.async false

namespace Erdos513.Certificates.ArithmeticA5Data
open ArithmeticA5Certificate ArithmeticRows EndpointInterval
open ArithmeticGroupedMoments

def leaf0320 : Leaf 80 where
  rectangle := ⟨(239/1600),(3/20),(27/40),(271/400)⟩
  data := momentData0088
  roots := ![351079092273233039925,43500537931662227614,4964246763835111207045,88644487052785709918,15947122484633537362]
  phase_lower := by decide +kernel
  phase_upper := by decide +kernel
  accepted := by decide +kernel

def leaf0321 : Leaf 80 where
  rectangle := ⟨(119/800),(239/1600),(27/40),(271/400)⟩
  data := momentData0088
  roots := ![329305017999853687526,42243354991762802449,4964249968753227940438,88644483624842033272,15947122489623701015]
  phase_lower := by decide +kernel
  phase_upper := by decide +kernel
  accepted := by decide +kernel

def leaf0322 : Leaf 80 where
  rectangle := ⟨(119/800),(239/1600),(271/400),(17/25)⟩
  data := momentData0088
  roots := ![509740927123086005212,0,4964249968753227940438,88644483624842033272,15947122489623701015]
  phase_lower := by decide +kernel
  phase_upper := by decide +kernel
  accepted := by decide +kernel

def leaf0323 : Leaf 80 where
  rectangle := ⟨(119/800),(3/20),(67/100),(269/400)⟩
  data := momentData0087
  roots := ![372159181730997008267,38945012071908453049,4391311904120850102479,148366926357236278642,15883864855943296014]
  phase_lower := by decide +kernel
  phase_upper := by decide +kernel
  accepted := by decide +kernel

def leaf0324 : Leaf 80 where
  rectangle := ⟨(119/800),(3/20),(269/400),(27/40)⟩
  data := momentData0087
  roots := ![525702108468837094851,0,4391311904120850102479,148366926357236278642,15883864855943296014]
  phase_lower := by decide +kernel
  phase_upper := by decide +kernel
  accepted := by decide +kernel

def leaf0325 : Leaf 80 where
  rectangle := ⟨(59/400),(119/800),(27/40),(271/400)⟩
  data := momentData0088
  roots := ![328662666498366350537,41122381166153098497,4964256259077486041051,88644484451794616327,15947122499294578433]
  phase_lower := by decide +kernel
  phase_upper := by decide +kernel
  accepted := by decide +kernel

def leaf0326 : Leaf 80 where
  rectangle := ⟨(59/400),(119/800),(271/400),(17/25)⟩
  data := momentData0088
  roots := ![509953165452520939939,0,4964256259077486041051,88644484451794616327,15947122499294578433]
  phase_lower := by decide +kernel
  phase_upper := by decide +kernel
  accepted := by decide +kernel

def leaf0327 : Leaf 80 where
  rectangle := ⟨(59/400),(119/800),(67/100),(269/400)⟩
  data := momentData0088
  roots := ![521305744183734940436,282512995796093500101,4964256259077486041051,88644484451794616327,15947122499294578433]
  phase_lower := by decide +kernel
  phase_upper := by decide +kernel
  accepted := by decide +kernel

def leaf0328 : Leaf 80 where
  rectangle := ⟨(59/400),(119/800),(269/400),(27/40)⟩
  data := momentData0088
  roots := ![337557078486696996251,161682185661983662354,4964256259077486041051,88644484451794616327,15947122499294578433]
  phase_lower := by decide +kernel
  phase_upper := by decide +kernel
  accepted := by decide +kernel

def leaf0329 : Leaf 80 where
  rectangle := ⟨(119/800),(3/20),(133/200),(67/100)⟩
  data := momentData0089
  roots := ![526713241188299066309,56138695944998422708,3275679728835221995783,215719181779811377879,14020304291080294414]
  phase_lower := by decide +kernel
  phase_upper := by decide +kernel
  accepted := by decide +kernel

def leaf0330 : Leaf 80 where
  rectangle := ⟨(119/800),(3/20),(33/50),(133/200)⟩
  data := momentData0089
  roots := ![627982880165186366250,211149255123486677122,3275679728835221995783,215719181779811377879,14020304291080294414]
  phase_lower := by decide +kernel
  phase_upper := by decide +kernel
  accepted := by decide +kernel

def leaf0331 : Leaf 80 where
  rectangle := ⟨(59/400),(119/800),(133/200),(67/100)⟩
  data := momentData0089
  roots := ![483568540321825368387,53229058519569044127,3275689551135492454597,215719171967264776416,14020304283726615167]
  phase_lower := by decide +kernel
  phase_upper := by decide +kernel
  accepted := by decide +kernel

def leaf0332 : Leaf 80 where
  rectangle := ⟨(59/400),(119/800),(33/50),(133/200)⟩
  data := momentData0089
  roots := ![540266704437954101439,208214160135685196194,3275689551135492454597,215719171967264776416,14020304283726615167]
  phase_lower := by decide +kernel
  phase_upper := by decide +kernel
  accepted := by decide +kernel

def leaf0333 : Leaf 80 where
  rectangle := ⟨(117/800),(59/400),(27/40),(17/25)⟩
  data := momentData0088
  roots := ![609445865218989045043,80486647323103175513,4964262390909927485871,88644477735853338212,15947122508564164086]
  phase_lower := by decide +kernel
  phase_upper := by decide +kernel
  accepted := by decide +kernel

def leaf0334 : Leaf 80 where
  rectangle := ⟨(117/800),(59/400),(67/100),(27/40)⟩
  data := momentData0088
  roots := ![610986439432697849904,322820800734386783012,4964262390909927485871,88644477735853338212,15947122508564164086]
  phase_lower := by decide +kernel
  phase_upper := by decide +kernel
  accepted := by decide +kernel

def leaf0335 : Leaf 80 where
  rectangle := ⟨(29/200),(117/800),(27/40),(17/25)⟩
  data := momentData0088
  roots := ![578344073610306827509,78053277460700712229,4964268367515235390469,88644471241466923585,15947122517445951872]
  phase_lower := by decide +kernel
  phase_upper := by decide +kernel
  accepted := by decide +kernel

def leaf0336 : Leaf 80 where
  rectangle := ⟨(29/200),(117/800),(67/100),(27/40)⟩
  data := momentData0088
  roots := ![513759223592743411615,320351421191872397632,4964268367515235390469,88644471241466923585,15947122517445951872]
  phase_lower := by decide +kernel
  phase_upper := by decide +kernel
  accepted := by decide +kernel

def leaf0337 : Leaf 80 where
  rectangle := ⟨(117/800),(59/400),(133/200),(67/100)⟩
  data := momentData0089
  roots := ![444745956968651041683,50367882449957897317,3275699126867704470241,215719162478534589198,14020304276675548832]
  phase_lower := by decide +kernel
  phase_upper := by decide +kernel
  accepted := by decide +kernel

def leaf0338 : Leaf 80 where
  rectangle := ⟨(117/800),(59/400),(33/50),(133/200)⟩
  data := momentData0089
  roots := ![453283775754428980250,205327952445193040024,3275699126867704470241,215719162478534589198,14020304276675548832]
  phase_lower := by decide +kernel
  phase_upper := by decide +kernel
  accepted := by decide +kernel

def leaf0339 : Leaf 80 where
  rectangle := ⟨(29/200),(117/800),(133/200),(67/100)⟩
  data := momentData0089
  roots := ![406249573724088902108,47554760766823697027,3275708460193066215082,215719153305539453471,14020304269916963763]
  phase_lower := by decide +kernel
  phase_upper := by decide +kernel
  accepted := by decide +kernel

def leaf0340 : Leaf 80 where
  rectangle := ⟨(29/200),(117/800),(33/50),(133/200)⟩
  data := momentData0089
  roots := ![367034094114611002679,202490221489153186675,3275708460193066215082,215719153305539453471,14020304269916963763]
  phase_lower := by decide +kernel
  phase_upper := by decide +kernel
  accepted := by decide +kernel

def leaf0341 : Leaf 80 where
  rectangle := ⟨(23/160),(29/200),(139/200),(7/10)⟩
  data := momentData0090
  roots := ![1253484289340241281892,0,6453210041834983441409,651071518815111,19041377757644732588]
  phase_lower := by decide +kernel
  phase_upper := by decide +kernel
  accepted := by decide +kernel

def leaf0342 : Leaf 80 where
  rectangle := ⟨(23/160),(29/200),(69/100),(139/200)⟩
  data := momentData0090
  roots := ![829480891363012806427,110698045066348781911,6453210041834983441409,651071518815111,19041377757644732588]
  phase_lower := by decide +kernel
  phase_upper := by decide +kernel
  accepted := by decide +kernel

def leaf0343 : Leaf 80 where
  rectangle := ⟨(57/400),(23/160),(139/200),(7/10)⟩
  data := momentData0090
  roots := ![1236595178398207580860,0,6453211698677913548675,622761483565828,19041377772281644413]
  phase_lower := by decide +kernel
  phase_upper := by decide +kernel
  accepted := by decide +kernel

def leaf0344 : Leaf 80 where
  rectangle := ⟨(57/400),(23/160),(69/100),(139/200)⟩
  data := momentData0090
  roots := ![798679693079299316538,108880948913112898438,6453211698677913548675,622761483565828,19041377772281644413]
  phase_lower := by decide +kernel
  phase_upper := by decide +kernel
  accepted := by decide +kernel

def leaf0345 : Leaf 80 where
  rectangle := ⟨(23/160),(29/200),(137/200),(69/100)⟩
  data := momentData0091
  roots := ![776884927069795533553,103218316280046532220,6065236318444630116818,20357099466054361189,18172495770629604732]
  phase_lower := by decide +kernel
  phase_upper := by decide +kernel
  accepted := by decide +kernel

def leaf0346 : Leaf 80 where
  rectangle := ⟨(23/160),(29/200),(17/25),(137/200)⟩
  data := momentData0091
  roots := ![927104889141388062330,402655138426281390853,6065236318444630116818,20357099466054361189,18172495770629604732]
  phase_lower := by decide +kernel
  phase_upper := by decide +kernel
  accepted := by decide +kernel

def leaf0347 : Leaf 80 where
  rectangle := ⟨(57/400),(23/160),(137/200),(69/100)⟩
  data := momentData0091
  roots := ![749246821859901997548,101233235288508449572,6065239155877120413513,20357098858592079354,18172495784214814078]
  phase_lower := by decide +kernel
  phase_upper := by decide +kernel
  accepted := by decide +kernel

def leaf0348 : Leaf 80 where
  rectangle := ⟨(57/400),(23/160),(17/25),(137/200)⟩
  data := momentData0091
  roots := ![827016111191645887434,400629437404738824295,6065239155877120413513,20357098858592079354,18172495784214814078]
  phase_lower := by decide +kernel
  phase_upper := by decide +kernel
  accepted := by decide +kernel

def leaf0349 : Leaf 80 where
  rectangle := ⟨(113/800),(57/400),(139/200),(7/10)⟩
  data := momentData0092
  roots := ![809383744186717729405,107846451050805763348,6457511172623042271272,1177605751341381758,19067340644701945827]
  phase_lower := by decide +kernel
  phase_upper := by decide +kernel
  accepted := by decide +kernel

def leaf0350 : Leaf 80 where
  rectangle := ⟨(113/800),(57/400),(69/100),(139/200)⟩
  data := momentData0092
  roots := ![965811917132343762479,428729512044414594591,6457511172623042271272,1177605751341381758,19067340644701945827]
  phase_lower := by decide +kernel
  phase_upper := by decide +kernel
  accepted := by decide +kernel

def leaf0351 : Leaf 80 where
  rectangle := ⟨(7/50),(113/800),(139/200),(7/10)⟩
  data := momentData0092
  roots := ![788983978712257366021,106183226929465882996,6457512639028169515455,1177609820249678988,19067340658854595851]
  phase_lower := by decide +kernel
  phase_upper := by decide +kernel
  accepted := by decide +kernel

def leaf0352 : Leaf 80 where
  rectangle := ⟨(7/50),(113/800),(69/100),(139/200)⟩
  data := momentData0092
  roots := ![867727481065742571328,427024014925638428025,6457512639028169515455,1177609820249678988,19067340658854595851]
  phase_lower := by decide +kernel
  phase_upper := by decide +kernel
  accepted := by decide +kernel

def leaf0353 : Leaf 80 where
  rectangle := ⟨(113/800),(57/400),(137/200),(69/100)⟩
  data := momentData0091
  roots := ![727110358509808012062,99282310441427426439,6065241919607049768762,20357098268172659076,18172495797217064580]
  phase_lower := by decide +kernel
  phase_upper := by decide +kernel
  accepted := by decide +kernel

def leaf0354 : Leaf 80 where
  rectangle := ⟨(113/800),(57/400),(17/25),(137/200)⟩
  data := momentData0091
  roots := ![727792268709684864445,398638595217407501371,6065241919607049768762,20357098268172659076,18172495797217064580]
  phase_lower := by decide +kernel
  phase_upper := by decide +kernel
  accepted := by decide +kernel

def leaf0355 : Leaf 80 where
  rectangle := ⟨(7/50),(113/800),(137/200),(69/100)⟩
  data := momentData0091
  roots := ![705164232448568916626,97365245335291394310,6065244610921875025733,20357097694451574181,18172495809656546586]
  phase_lower := by decide +kernel
  phase_upper := by decide +kernel
  accepted := by decide +kernel

def leaf0356 : Leaf 80 where
  rectangle := ⟨(7/50),(113/800),(17/25),(137/200)⟩
  data := momentData0091
  roots := ![629433361695504993363,396682309329529952969,6065244610921875025733,20357097694451574181,18172495809656546586]
  phase_lower := by decide +kernel
  phase_upper := by decide +kernel
  accepted := by decide +kernel

def leaf0357 : Leaf 80 where
  rectangle := ⟨(23/160),(29/200),(27/40),(17/25)⟩
  data := momentData0093
  roots := ![679388780244866025884,87128353824233996645,4970220830905367992813,107719565485068988775,16580524812778874309]
  phase_lower := by decide +kernel
  phase_upper := by decide +kernel
  accepted := by decide +kernel

def leaf0358 : Leaf 80 where
  rectangle := ⟨(23/160),(29/200),(67/100),(27/40)⟩
  data := momentData0093
  roots := ![810336290570648974585,334488271963399135444,4970220830905367992813,107719565485068988775,16580524812778874309]
  phase_lower := by decide +kernel
  phase_upper := by decide +kernel
  accepted := by decide +kernel

def leaf0359 : Leaf 80 where
  rectangle := ⟨(57/400),(23/160),(27/40),(17/25)⟩
  data := momentData0093
  roots := ![644051981874931956171,84774768562688692785,4970226546645111849032,107719559410718602981,16580524818934430573]
  phase_lower := by decide +kernel
  phase_upper := by decide +kernel
  accepted := by decide +kernel

def leaf0360 : Leaf 80 where
  rectangle := ⟨(57/400),(23/160),(67/100),(27/40)⟩
  data := momentData0093
  roots := ![714876159861874427466,332099844417485248405,4970226546645111849032,107719559410718602981,16580524818934430573]
  phase_lower := by decide +kernel
  phase_upper := by decide +kernel
  accepted := by decide +kernel

def leaf0361 : Leaf 80 where
  rectangle := ⟨(23/160),(29/200),(133/200),(67/100)⟩
  data := momentData0089
  roots := ![368079390588138949661,44789286500825158007,3275717555237379381731,215719144440333590878,14020304263441159445]
  phase_lower := by decide +kernel
  phase_upper := by decide +kernel
  accepted := by decide +kernel

def leaf0362 : Leaf 80 where
  rectangle := ⟨(23/160),(29/200),(33/50),(133/200)⟩
  data := momentData0089
  roots := ![281517659518500168725,199700556704708614216,3275717555237379381731,215719144440333590878,14020304263441159445]
  phase_lower := by decide +kernel
  phase_upper := by decide +kernel
  accepted := by decide +kernel

def leaf0363 : Leaf 80 where
  rectangle := ⟨(57/400),(23/160),(133/200),(67/100)⟩
  data := momentData0089
  roots := ![330235407560801184345,42071052682620995002,3275726416091038838992,215719135875105667161,14020304257238478480]
  phase_lower := by decide +kernel
  phase_upper := by decide +kernel
  accepted := by decide +kernel

def leaf0364 : Leaf 80 where
  rectangle := ⟨(57/400),(23/160),(33/50),(133/200)⟩
  data := momentData0089
  roots := ![196734471966096478391,196958547529002300710,3275726416091038838992,215719135875105667161,14020304257238478480]
  phase_lower := by decide +kernel
  phase_upper := by decide +kernel
  accepted := by decide +kernel

def leaf0365 : Leaf 80 where
  rectangle := ⟨(113/800),(57/400),(27/40),(17/25)⟩
  data := momentData0093
  roots := ![613723355034553397397,82461725929400542295,4970232113933290677833,107719553541852660511,16580524824825788762]
  phase_lower := by decide +kernel
  phase_upper := by decide +kernel
  accepted := by decide +kernel

def leaf0366 : Leaf 80 where
  rectangle := ⟨(113/800),(57/400),(67/100),(27/40)⟩
  data := momentData0093
  roots := ![620241254766970931281,329752561848193573768,4970232113933290677833,107719553541852660511,16580524824825788762]
  phase_lower := by decide +kernel
  phase_upper := by decide +kernel
  accepted := by decide +kernel

def leaf0367 : Leaf 80 where
  rectangle := ⟨(7/50),(113/800),(27/40),(17/25)⟩
  data := momentData0093
  roots := ![583657285017837813091,80188873693142507522,4970237535362863264634,107719547873214006552,16580524830462172295]
  phase_lower := by decide +kernel
  phase_upper := by decide +kernel
  accepted := by decide +kernel

def leaf0368 : Leaf 80 where
  rectangle := ⟨(7/50),(113/800),(67/100),(27/40)⟩
  data := momentData0093
  roots := ![526431575285938486032,327446066772023543427,4970237535362863264634,107719547873214006552,16580524830462172295]
  phase_lower := by decide +kernel
  phase_upper := by decide +kernel
  accepted := by decide +kernel

def leaf0369 : Leaf 80 where
  rectangle := ⟨(113/800),(57/400),(133/200),(67/100)⟩
  data := momentData0089
  roots := ![292717624642075606160,39399652342869922766,3275735046809032295657,215719127602177643436,14020304251299737713]
  phase_lower := by decide +kernel
  phase_upper := by decide +kernel
  accepted := by decide +kernel

def leaf0370 : Leaf 80 where
  rectangle := ⟨(113/800),(57/400),(33/50),(133/200)⟩
  data := momentData0089
  roots := ![112684531457399931679,194263783399177224225,3275735046809032295657,215719127602177643436,14020304251299737713]
  phase_lower := by decide +kernel
  phase_upper := by decide +kernel
  accepted := by decide +kernel

def leaf0371 : Leaf 80 where
  rectangle := ⟨(7/50),(113/800),(133/200),(67/100)⟩
  data := momentData0089
  roots := ![255526041831962215102,36774678512230656046,3275743451410939973679,215719119614003624676,14020304245615840219]
  phase_lower := by decide +kernel
  phase_upper := by decide +kernel
  accepted := by decide +kernel

def leaf0372 : Leaf 80 where
  rectangle := ⟨(7/50),(113/800),(33/50),(133/200)⟩
  data := momentData0089
  roots := ![29367837992410528583,191615853752376362825,3275743451410939973679,215719119614003624676,14020304245615840219]
  phase_lower := by decide +kernel
  phase_upper := by decide +kernel
  accepted := by decide +kernel

def leaf0373 : Leaf 80 where
  rectangle := ⟨(7/50),(3/20),(187/200),1⟩
  data := momentData0095
  roots := ![7811520703002098955002,941618860051020076943,19540435271310814,1234922753734454071428,55801533959666233050]
  phase_lower := by decide +kernel
  phase_upper := by decide +kernel
  accepted := by decide +kernel

def leaf0374 : Leaf 80 where
  rectangle := ⟨(7/50),(3/20),(361/400),(187/200)⟩
  data := momentData0096
  roots := ![4876571684001363699251,48891386189069639065,83634933131064077,1225936585280147862872,54516819760390870936]
  phase_lower := by decide +kernel
  phase_upper := by decide +kernel
  accepted := by decide +kernel

def leaf0375 : Leaf 80 where
  rectangle := ⟨(7/50),(3/20),(87/100),(361/400)⟩
  data := momentData0096
  roots := ![6678791144580355675755,996238398256481039248,83634933131064077,1225936585280147862872,54516819760390870936]
  phase_lower := by decide +kernel
  phase_upper := by decide +kernel
  accepted := by decide +kernel

def leaf0376 : Leaf 80 where
  rectangle := ⟨(7/50),(3/20),(67/80),(87/100)⟩
  data := momentData0097
  roots := ![5419467154647440870560,139475422673784557632,1659459901442610042351,980145788503032735595,49785362357796062095]
  phase_lower := by decide +kernel
  phase_upper := by decide +kernel
  accepted := by decide +kernel

def leaf0377 : Leaf 80 where
  rectangle := ⟨(29/200),(3/20),(657/800),(67/80)⟩
  data := momentData0098
  roots := ![2710245252720769886753,87607030324518381966,2979867616176540092593,769104054393429782413,45302062423423846489]
  phase_lower := by decide +kernel
  phase_upper := by decide +kernel
  accepted := by decide +kernel

def leaf0378 : Leaf 80 where
  rectangle := ⟨(29/200),(3/20),(161/200),(657/800)⟩
  data := momentData0098
  roots := ![3396312154109343066011,621188651690856534488,2979867616176540092593,769104054393429782413,45302062423423846489]
  phase_lower := by decide +kernel
  phase_upper := by decide +kernel
  accepted := by decide +kernel

def leaf0379 : Leaf 80 where
  rectangle := ⟨(7/50),(29/200),(657/800),(67/80)⟩
  data := momentData0099
  roots := ![2664855484372610374619,85490937101633674155,3480860451372244115820,687898884251524621215,43410344462776109801]
  phase_lower := by decide +kernel
  phase_upper := by decide +kernel
  accepted := by decide +kernel

def leaf0380 : Leaf 80 where
  rectangle := ⟨(7/50),(29/200),(161/200),(657/800)⟩
  data := momentData0099
  roots := ![3339011835602935893039,607046027812959554924,3480860451372244115820,687898884251524621215,43410344462776109801]
  phase_lower := by decide +kernel
  phase_upper := by decide +kernel
  accepted := by decide +kernel

def leaf0381 : Leaf 80 where
  rectangle := ⟨(29/200),(3/20),(631/800),(161/200)⟩
  data := momentData0101
  roots := ![2649099458354232351469,142449976194776555329,5213052464741449358555,354194805258404334840,33099976873981456340]
  phase_lower := by decide +kernel
  phase_upper := by decide +kernel
  accepted := by decide +kernel

def leaf0382 : Leaf 80 where
  rectangle := ⟨(59/400),(3/20),(309/400),(1249/1600)⟩
  data := momentData0102
  roots := ![1631414638953947815349,375144231972935017619,5695157838762405614487,280744551409084315186,30600664236494125334]
  phase_lower := by decide +kernel
  phase_upper := by decide +kernel
  accepted := by decide +kernel

def leaf0383 : Leaf 80 where
  rectangle := ⟨(59/400),(3/20),(1249/1600),(631/800)⟩
  data := momentData0102
  roots := ![1342297612293978427821,70113208282570207119,5695157838762405614487,280744551409084315186,30600664236494125334]
  phase_lower := by decide +kernel
  phase_upper := by decide +kernel
  accepted := by decide +kernel

end Erdos513.Certificates.ArithmeticA5Data
