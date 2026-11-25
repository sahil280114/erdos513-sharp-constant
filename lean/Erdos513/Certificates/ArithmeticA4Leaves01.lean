import Erdos513.Certificates.ArithmeticA4Moments00
import Erdos513.Certificates.ArithmeticA4Moments01

/- Original A4 integer rows with proposed endpoint enclosures. All proof
fields below are checked in the Lean kernel; no external computation is trusted. -/
set_option maxHeartbeats 0
set_option maxRecDepth 300000
set_option Elab.async false

namespace Erdos513.Certificates.ArithmeticA4Data
open ArithmeticA4Certificate ArithmeticRows EndpointInterval
open ArithmeticA2Certificate (MomentData)

def leaf0064 : Leaf 80 where
  rectangle := ⟨(9/160),(1/16),(27/40),(7/10)⟩
  data := momentData0019
  roots := ![0,1663439723358739504844,54797121569617452451297,52561993938819840271661,65286093922481927620290]
  phase_lower := by decide +kernel
  phase_upper := by decide +kernel
  accepted := by decide +kernel

def leaf0065 : Leaf 80 where
  rectangle := ⟨(9/160),(1/16),(13/20),(27/40)⟩
  data := momentData0019
  roots := ![0,6817639549778689273630,54797121569617452451297,52561993938819840271661,65286093922481927620290]
  phase_lower := by decide +kernel
  phase_upper := by decide +kernel
  accepted := by decide +kernel

def leaf0066 : Leaf 80 where
  rectangle := ⟨(1/20),(9/160),(27/40),(7/10)⟩
  data := momentData0019
  roots := ![0,1657077994162211050283,54797243123156741414592,52561994114961881052065,65286093870882466117957]
  phase_lower := by decide +kernel
  phase_upper := by decide +kernel
  accepted := by decide +kernel

def leaf0067 : Leaf 80 where
  rectangle := ⟨(1/20),(9/160),(13/20),(27/40)⟩
  data := momentData0019
  roots := ![0,6810858823429941092077,54797243123156741414592,52561994114961881052065,65286093870882466117957]
  phase_lower := by decide +kernel
  phase_upper := by decide +kernel
  accepted := by decide +kernel

def leaf0068 : Leaf 80 where
  rectangle := ⟨(9/160),(1/16),(5/8),(13/20)⟩
  data := momentData0020
  roots := ![0,1637951102425726829334,48474573589536794008556,57203181444378228650304,71568754565785180237864]
  phase_lower := by decide +kernel
  phase_upper := by decide +kernel
  accepted := by decide +kernel

def leaf0069 : Leaf 80 where
  rectangle := ⟨(9/160),(1/16),(3/5),(5/8)⟩
  data := momentData0020
  roots := ![0,6582225371139031503492,48474573589536794008556,57203181444378228650304,71568754565785180237864]
  phase_lower := by decide +kernel
  phase_upper := by decide +kernel
  accepted := by decide +kernel

def leaf0070 : Leaf 80 where
  rectangle := ⟨(1/20),(9/160),(5/8),(13/20)⟩
  data := momentData0020
  roots := ![0,1630554133074622124382,48474676256847915288858,57203182047709480214941,71568754510214278787416]
  phase_lower := by decide +kernel
  phase_upper := by decide +kernel
  accepted := by decide +kernel

def leaf0071 : Leaf 80 where
  rectangle := ⟨(1/20),(9/160),(3/5),(5/8)⟩
  data := momentData0020
  roots := ![0,6574687293706722523174,48474676256847915288858,57203182047709480214941,71568754510214278787416]
  phase_lower := by decide +kernel
  phase_upper := by decide +kernel
  accepted := by decide +kernel

def leaf0072 : Leaf 80 where
  rectangle := ⟨(31/320),(1/10),(63/80),(4/5)⟩
  data := momentData0024
  roots := ![75682365919349153463,650104009080024388876,74894693292383709778272,71757586518648078804065,67162614923552344290843]
  phase_lower := by decide +kernel
  phase_upper := by decide +kernel
  accepted := by decide +kernel

def leaf0073 : Leaf 80 where
  rectangle := ⟨(31/320),(1/10),(31/40),(63/80)⟩
  data := momentData0024
  roots := ![76483281126100489288,3785265099867877971888,74894693292383709778272,71757586518648078804065,67162614923552344290843]
  phase_lower := by decide +kernel
  phase_upper := by decide +kernel
  accepted := by decide +kernel

def leaf0074 : Leaf 80 where
  rectangle := ⟨(3/32),(31/320),(63/80),(4/5)⟩
  data := momentData0024
  roots := ![74051212275430909857,648318561810240004397,74894779679985859914843,71757585747431583277617,67162614920197602773331]
  phase_lower := by decide +kernel
  phase_upper := by decide +kernel
  accepted := by decide +kernel

def leaf0075 : Leaf 80 where
  rectangle := ⟨(3/32),(31/320),(31/40),(63/80)⟩
  data := momentData0024
  roots := ![71484982745767977257,3782998959741498695078,74894779679985859914843,71757585747431583277617,67162614920197602773331]
  phase_lower := by decide +kernel
  phase_upper := by decide +kernel
  accepted := by decide +kernel

def leaf0076 : Leaf 80 where
  rectangle := ⟨(31/320),(1/10),(61/80),(31/40)⟩
  data := momentData0025
  roots := ![76153577434521640833,778109626965988866037,74958081245635536318331,71535071426896261348696,66976566453872030335262]
  phase_lower := by decide +kernel
  phase_upper := by decide +kernel
  accepted := by decide +kernel

def leaf0077 : Leaf 80 where
  rectangle := ⟨(31/320),(1/10),(3/4),(61/80)⟩
  data := momentData0025
  roots := ![76822043448216348689,3967662240372363517249,74958081245635536318331,71535071426896261348696,66976566453872030335262]
  phase_lower := by decide +kernel
  phase_upper := by decide +kernel
  accepted := by decide +kernel

def leaf0078 : Leaf 80 where
  rectangle := ⟨(3/32),(31/320),(61/80),(31/40)⟩
  data := momentData0023
  roots := ![59091650250844954900,3834531828699309274273,76176808828561177810937,73006918685670513998459,68247157675374178493827]
  phase_lower := by decide +kernel
  phase_upper := by decide +kernel
  accepted := by decide +kernel

def leaf0079 : Leaf 80 where
  rectangle := ⟨(3/32),(31/320),(3/4),(61/80)⟩
  data := momentData0023
  roots := ![58067290821115880769,6998533878982248784178,76176808828561177810937,73006918685670513998459,68247157675374178493827]
  phase_lower := by decide +kernel
  phase_upper := by decide +kernel
  accepted := by decide +kernel

def leaf0080 : Leaf 80 where
  rectangle := ⟨(29/320),(3/32),(63/80),(4/5)⟩
  data := momentData0026
  roots := ![69263701486963745031,638156874203156101536,77463992702183913297753,74615341061161761533139,69674534943467163509940]
  phase_lower := by decide +kernel
  phase_upper := by decide +kernel
  accepted := by decide +kernel

def leaf0081 : Leaf 80 where
  rectangle := ⟨(29/320),(3/32),(31/40),(63/80)⟩
  data := momentData0026
  roots := ![69969876714972682495,3719342863551832796213,77463992702183913297753,74615341061161761533139,69674534943467163509940]
  phase_lower := by decide +kernel
  phase_upper := by decide +kernel
  accepted := by decide +kernel

def leaf0082 : Leaf 80 where
  rectangle := ⟨(7/80),(29/320),(31/40),(63/80)⟩
  data := momentData0024
  roots := ![111555587239136955383,3778861187591197439872,74894928212318789200145,71757584476288464120751,67162614912047593635432]
  phase_lower := by decide +kernel
  phase_upper := by decide +kernel
  accepted := by decide +kernel

def leaf0083 : Leaf 80 where
  rectangle := ⟨(7/80),(29/320),(63/80),(4/5)⟩
  data := momentData0024
  roots := ![120387683330112089186,645052205312501319365,74894928212318789200145,71757584476288464120751,67162614912047593635432]
  phase_lower := by decide +kernel
  phase_upper := by decide +kernel
  accepted := by decide +kernel

def leaf0084 : Leaf 80 where
  rectangle := ⟨(29/320),(3/32),(61/80),(31/40)⟩
  data := momentData0023
  roots := ![75675735486261904847,3831882987880908828357,76176898176759925018464,73006917959814681883937,68247157652000811209327]
  phase_lower := by decide +kernel
  phase_upper := by decide +kernel
  accepted := by decide +kernel

def leaf0085 : Leaf 80 where
  rectangle := ⟨(29/320),(3/32),(3/4),(61/80)⟩
  data := momentData0023
  roots := ![71428237131593228868,6995435066576302322399,76176898176759925018464,73006917959814681883937,68247157652000811209327]
  phase_lower := by decide +kernel
  phase_upper := by decide +kernel
  accepted := by decide +kernel

def leaf0086 : Leaf 80 where
  rectangle := ⟨(7/80),(29/320),(3/4),(61/80)⟩
  data := momentData0023
  roots := ![84316455717948279012,6992528147972433260309,76176978717375947659350,73006917324549340484260,68247157631337791717591]
  phase_lower := by decide +kernel
  phase_upper := by decide +kernel
  accepted := by decide +kernel

def leaf0087 : Leaf 80 where
  rectangle := ⟨(7/80),(29/320),(61/80),(31/40)⟩
  data := momentData0023
  roots := ![91680177372738323130,3829396694316263718999,76176978717375947659350,73006917324549340484260,68247157631337791717591]
  phase_lower := by decide +kernel
  phase_upper := by decide +kernel
  accepted := by decide +kernel

def leaf0088 : Leaf 80 where
  rectangle := ⟨(31/320),(1/10),(59/80),(3/4)⟩
  data := momentData0028
  roots := ![75227756730370955261,844594467821830964460,71115875976199878266993,64099169878330166098685,62215831776781357311587]
  phase_lower := by decide +kernel
  phase_upper := by decide +kernel
  accepted := by decide +kernel

def leaf0089 : Leaf 80 where
  rectangle := ⟨(31/320),(1/10),(29/40),(59/80)⟩
  data := momentData0028
  roots := ![75694687854111269170,3882957694130707971825,71115875976199878266993,64099169878330166098685,62215831776781357311587]
  phase_lower := by decide +kernel
  phase_upper := by decide +kernel
  accepted := by decide +kernel

def leaf0090 : Leaf 80 where
  rectangle := ⟨(3/32),(31/320),(59/80),(3/4)⟩
  data := momentData0028
  roots := ![44456596735785912190,838989522100542035994,71116130080698854573761,64099169472554864409757,62215831450969947538832]
  phase_lower := by decide +kernel
  phase_upper := by decide +kernel
  accepted := by decide +kernel

def leaf0091 : Leaf 80 where
  rectangle := ⟨(3/32),(31/320),(29/40),(59/80)⟩
  data := momentData0028
  roots := ![41779774665610250437,3876916845731737992168,71116130080698854573761,64099169472554864409757,62215831450969947538832]
  phase_lower := by decide +kernel
  phase_upper := by decide +kernel
  accepted := by decide +kernel

def leaf0092 : Leaf 80 where
  rectangle := ⟨(31/320),(1/10),(57/80),(29/40)⟩
  data := momentData0027
  roots := ![119167958481892295625,3379638418742081846641,66016059583397551142685,52862902321893034718787,57691332331191986342730]
  phase_lower := by decide +kernel
  phase_upper := by decide +kernel
  accepted := by decide +kernel

def leaf0093 : Leaf 80 where
  rectangle := ⟨(31/320),(1/10),(7/10),(57/80)⟩
  data := momentData0027
  roots := ![120160240166178375736,6017079819907833524371,66016059583397551142685,52862902321893034718787,57691332331191986342730]
  phase_lower := by decide +kernel
  phase_upper := by decide +kernel
  accepted := by decide +kernel

def leaf0094 : Leaf 80 where
  rectangle := ⟨(3/32),(31/320),(57/80),(29/40)⟩
  data := momentData0027
  roots := ![41526594407601583151,3373084665580641245273,66016355559138350989147,52862902240634591866365,57691332047263061118286]
  phase_lower := by decide +kernel
  phase_upper := by decide +kernel
  accepted := by decide +kernel

def leaf0095 : Leaf 80 where
  rectangle := ⟨(3/32),(31/320),(7/10),(57/80)⟩
  data := momentData0027
  roots := ![40510249381823847603,6010117863760214502807,66016355559138350989147,52862902240634591866365,57691332047263061118286]
  phase_lower := by decide +kernel
  phase_upper := by decide +kernel
  accepted := by decide +kernel

def leaf0096 : Leaf 80 where
  rectangle := ⟨(29/320),(3/32),(59/80),(3/4)⟩
  data := momentData0029
  roots := ![68614886533220238719,803802300480959093958,69459223070046915356257,59873372997665940555273,59848132304883342541061]
  phase_lower := by decide +kernel
  phase_upper := by decide +kernel
  accepted := by decide +kernel

def leaf0097 : Leaf 80 where
  rectangle := ⟨(29/320),(3/32),(29/40),(59/80)⟩
  data := momentData0029
  roots := ![69051379402182836236,3696628804959424959975,69459223070046915356257,59873372997665940555273,59848132304883342541061]
  phase_lower := by decide +kernel
  phase_upper := by decide +kernel
  accepted := by decide +kernel

def leaf0098 : Leaf 80 where
  rectangle := ⟨(7/80),(29/320),(29/40),(59/80)⟩
  data := momentData0028
  roots := ![26909010940743427575,3865941852941057784065,71116567337964129723497,64099168803743360762944,62215830938008747573459]
  phase_lower := by decide +kernel
  phase_upper := by decide +kernel
  accepted := by decide +kernel

def leaf0099 : Leaf 80 where
  rectangle := ⟨(7/80),(29/320),(59/80),(3/4)⟩
  data := momentData0028
  roots := ![36135697602005160742,828804760051106443859,71116567337964129723497,64099168803743360762944,62215830938008747573459]
  phase_lower := by decide +kernel
  phase_upper := by decide +kernel
  accepted := by decide +kernel

def leaf0100 : Leaf 80 where
  rectangle := ⟨(29/320),(3/32),(57/80),(29/40)⟩
  data := momentData0027
  roots := ![30320299354118974705,3366936365885097208655,66016623371613149119227,52862902167773745859982,57691331805268266155975]
  phase_lower := by decide +kernel
  phase_upper := by decide +kernel
  accepted := by decide +kernel

def leaf0101 : Leaf 80 where
  rectangle := ⟨(29/320),(3/32),(7/10),(57/80)⟩
  data := momentData0027
  roots := ![26056140084940604283,6003587133652400487198,66016623371613149119227,52862902167773745859982,57691331805268266155975]
  phase_lower := by decide +kernel
  phase_upper := by decide +kernel
  accepted := by decide +kernel

def leaf0102 : Leaf 80 where
  rectangle := ⟨(7/80),(29/320),(7/10),(29/40)⟩
  data := momentData0027
  roots := ![20039325563618490170,6834658653494570218102,66016864866697982081532,52862902102667460374646,57691331600101129487564]
  phase_lower := by decide +kernel
  phase_upper := by decide +kernel
  accepted := by decide +kernel

def leaf0103 : Leaf 80 where
  rectangle := ⟨(13/160),(7/80),(31/40),(4/5)⟩
  data := momentData0026
  roots := ![158095628262914106070,4376016578613829516788,77464070045705754767809,74615339575743210004671,69674535249828729657715]
  phase_lower := by decide +kernel
  phase_upper := by decide +kernel
  accepted := by decide +kernel

def leaf0104 : Leaf 80 where
  rectangle := ⟨(13/160),(7/80),(3/4),(31/40)⟩
  data := momentData0026
  roots := ![145968740873358727496,10750053115871668646827,77464070045705754767809,74615339575743210004671,69674535249828729657715]
  phase_lower := by decide +kernel
  phase_upper := by decide +kernel
  accepted := by decide +kernel

def leaf0105 : Leaf 80 where
  rectangle := ⟨(3/40),(13/160),(31/40),(4/5)⟩
  data := momentData0026
  roots := ![205055416461560328023,4373202725848731354538,77464083618472116566852,74615338459213671110782,69674535318564053285277]
  phase_lower := by decide +kernel
  phase_upper := by decide +kernel
  accepted := by decide +kernel

def leaf0106 : Leaf 80 where
  rectangle := ⟨(3/40),(13/160),(3/4),(31/40)⟩
  data := momentData0026
  roots := ![182382394713175586830,10745829463869272818574,77464083618472116566852,74615338459213671110782,69674535318564053285277]
  phase_lower := by decide +kernel
  phase_upper := by decide +kernel
  accepted := by decide +kernel

def leaf0107 : Leaf 80 where
  rectangle := ⟨(13/160),(7/80),(29/40),(3/4)⟩
  data := momentData0030
  roots := ![122713518802994324842,1555320383575683759579,60814466130070984529663,51226238491700966550183,58244305596064492495828]
  phase_lower := by decide +kernel
  phase_upper := by decide +kernel
  accepted := by decide +kernel

def leaf0108 : Leaf 80 where
  rectangle := ⟨(13/160),(7/80),(7/10),(29/40)⟩
  data := momentData0030
  roots := ![124112092241083502397,7104220677381200520494,60814466130070984529663,51226238491700966550183,58244305596064492495828]
  phase_lower := by decide +kernel
  phase_upper := by decide +kernel
  accepted := by decide +kernel

def leaf0109 : Leaf 80 where
  rectangle := ⟨(3/40),(13/160),(29/40),(3/4)⟩
  data := momentData0031
  roots := ![109053105301230247102,1361840677835844776837,62681766118767384311180,48956293687245717356661,58755424656033857027294]
  phase_lower := by decide +kernel
  phase_upper := by decide +kernel
  accepted := by decide +kernel

def leaf0110 : Leaf 80 where
  rectangle := ⟨(3/40),(13/160),(7/10),(29/40)⟩
  data := momentData0031
  roots := ![110420023267208160277,6218007272850839942996,62681766118767384311180,48956293687245717356661,58755424656033857027294]
  phase_lower := by decide +kernel
  phase_upper := by decide +kernel
  accepted := by decide +kernel

def leaf0111 : Leaf 80 where
  rectangle := ⟨(31/320),(1/10),(11/16),(7/10)⟩
  data := momentData0033
  roots := ![67882046574114510734,948124983696882161065,61629673647412574916940,55051817921396668047504,60208098504117791975710]
  phase_lower := by decide +kernel
  phase_upper := by decide +kernel
  accepted := by decide +kernel

def leaf0112 : Leaf 80 where
  rectangle := ⟨(31/320),(1/10),(27/40),(11/16)⟩
  data := momentData0033
  roots := ![68019906050356537363,3811941835645284143343,61629673647412574916940,55051817921396668047504,60208098504117791975710]
  phase_lower := by decide +kernel
  phase_upper := by decide +kernel
  accepted := by decide +kernel

def leaf0113 : Leaf 80 where
  rectangle := ⟨(3/32),(31/320),(11/16),(7/10)⟩
  data := momentData0033
  roots := ![12514834902384884213,939418196261373886017,61630003934467662588681,55051818852601664130784,60208098065754303155031]
  phase_lower := by decide +kernel
  phase_upper := by decide +kernel
  accepted := by decide +kernel

def leaf0114 : Leaf 80 where
  rectangle := ⟨(3/32),(31/320),(27/40),(11/16)⟩
  data := momentData0033
  roots := ![10137848612981217533,3802938465536424730498,61630003934467662588681,55051818852601664130784,60208098065754303155031]
  phase_lower := by decide +kernel
  phase_upper := by decide +kernel
  accepted := by decide +kernel

def leaf0115 : Leaf 80 where
  rectangle := ⟨(31/320),(1/10),(53/80),(27/40)⟩
  data := momentData0034
  roots := ![63570955134937991993,1006486919192759503439,55975479743866578642315,55377013114991774603032,63302963278186984498350]
  phase_lower := by decide +kernel
  phase_upper := by decide +kernel
  accepted := by decide +kernel

def leaf0116 : Leaf 80 where
  rectangle := ⟨(31/320),(1/10),(13/20),(53/80)⟩
  data := momentData0034
  roots := ![63577439463931657670,3916842821187332244347,55975479743866578642315,55377013114991774603032,63302963278186984498350]
  phase_lower := by decide +kernel
  phase_upper := by decide +kernel
  accepted := by decide +kernel

def leaf0117 : Leaf 80 where
  rectangle := ⟨(3/32),(31/320),(13/20),(53/80)⟩
  data := momentData0032
  roots := ![23043072546947086332,6401950949866561518810,59591409218832784394977,54236645768363894309130,62330949922896922627613]
  phase_lower := by decide +kernel
  phase_upper := by decide +kernel
  accepted := by decide +kernel

def leaf0118 : Leaf 80 where
  rectangle := ⟨(3/32),(31/320),(53/80),(27/40)⟩
  data := momentData0032
  roots := ![23878772193944118368,3648769029407256347939,59591409218832784394977,54236645768363894309130,62330949922896922627613]
  phase_lower := by decide +kernel
  phase_upper := by decide +kernel
  accepted := by decide +kernel

def leaf0119 : Leaf 80 where
  rectangle := ⟨(7/80),(3/32),(27/40),(11/16)⟩
  data := momentData0032
  roots := ![14450230494232083868,914414233803863006028,59591981655889560581488,54236648131906666285224,62330949560845144571321]
  phase_lower := by decide +kernel
  phase_upper := by decide +kernel
  accepted := by decide +kernel

def leaf0120 : Leaf 80 where
  rectangle := ⟨(7/80),(3/32),(11/16),(7/10)⟩
  data := momentData0032
  roots := ![18865155781366782148,0,59591981655889560581488,54236648131906666285224,62330949560845144571321]
  phase_lower := by decide +kernel
  phase_upper := by decide +kernel
  accepted := by decide +kernel

def leaf0121 : Leaf 80 where
  rectangle := ⟨(7/80),(3/32),(13/20),(27/40)⟩
  data := momentData0032
  roots := ![10431677152879419070,7393286904805117729540,59591981655889560581488,54236648131906666285224,62330949560845144571321]
  phase_lower := by decide +kernel
  phase_upper := by decide +kernel
  accepted := by decide +kernel

def leaf0122 : Leaf 80 where
  rectangle := ⟨(3/32),(1/10),(5/8),(51/80)⟩
  data := momentData0035
  roots := ![101258285286273734249,866134871511585595221,49199231268962906054203,42943952143724023101873,59901792052749808701904]
  phase_lower := by decide +kernel
  phase_upper := by decide +kernel
  accepted := by decide +kernel

def leaf0123 : Leaf 80 where
  rectangle := ⟨(3/32),(1/10),(51/80),(13/20)⟩
  data := momentData0035
  roots := ![101321523736564165582,0,49199231268962906054203,42943952143724023101873,59901792052749808701904]
  phase_lower := by decide +kernel
  phase_upper := by decide +kernel
  accepted := by decide +kernel

def leaf0124 : Leaf 80 where
  rectangle := ⟨(3/32),(1/10),(3/5),(5/8)⟩
  data := momentData0035
  roots := ![103353367507084996697,6760187670798251289057,49199231268962906054203,42943952143724023101873,59901792052749808701904]
  phase_lower := by decide +kernel
  phase_upper := by decide +kernel
  accepted := by decide +kernel

def leaf0125 : Leaf 80 where
  rectangle := ⟨(7/80),(3/32),(5/8),(13/20)⟩
  data := momentData0036
  roots := ![98935245350994913227,1483536085284865689970,49891244067143257808312,41358621417195991930009,61661535766709409307559]
  phase_lower := by decide +kernel
  phase_upper := by decide +kernel
  accepted := by decide +kernel

def leaf0126 : Leaf 80 where
  rectangle := ⟨(7/80),(3/32),(3/5),(5/8)⟩
  data := momentData0036
  roots := ![98673665350818382355,5909549263557903880874,49891244067143257808312,41358621417195991930009,61661535766709409307559]
  phase_lower := by decide +kernel
  phase_upper := by decide +kernel
  accepted := by decide +kernel

def leaf0127 : Leaf 80 where
  rectangle := ⟨(13/160),(7/80),(27/40),(7/10)⟩
  data := momentData0037
  roots := ![111590692757907418838,1859660812648907976861,58403462978945765748304,53952819730650677475502,62121465330385482702589]
  phase_lower := by decide +kernel
  phase_upper := by decide +kernel
  accepted := by decide +kernel

end Erdos513.Certificates.ArithmeticA4Data
