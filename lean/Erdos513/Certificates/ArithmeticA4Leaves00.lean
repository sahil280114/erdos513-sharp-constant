import Erdos513.Certificates.ArithmeticA4Moments00

/- Original A4 integer rows with proposed endpoint enclosures. All proof
fields below are checked in the Lean kernel; no external computation is trusted. -/
set_option maxHeartbeats 0
set_option maxRecDepth 300000
set_option Elab.async false

namespace Erdos513.Certificates.ArithmeticA4Data
open ArithmeticA4Certificate ArithmeticRows EndpointInterval
open ArithmeticA2Certificate (MomentData)

def leaf0000 : Leaf 80 where
  rectangle := ⟨(3/160),(1/40),(39/40),1⟩
  data := momentData0001
  roots := ![17769989300539317793475,53650161947271501969,51231159085555677671898,56339745192610319068782,66912268875102394964854]
  phase_lower := by decide +kernel
  phase_upper := by decide +kernel
  accepted := by decide +kernel

def leaf0001 : Leaf 80 where
  rectangle := ⟨(3/160),(1/40),(19/20),(39/40)⟩
  data := momentData0001
  roots := ![22772158487624305648,10180379691129142258018,51231159085555677671898,56339745192610319068782,66912268875102394964854]
  phase_lower := by decide +kernel
  phase_upper := by decide +kernel
  accepted := by decide +kernel

def leaf0002 : Leaf 80 where
  rectangle := ⟨(1/80),(3/160),(19/20),1⟩
  data := momentData0001
  roots := ![17793226747047248811981,10243221346272524796069,51231152803816259850342,56339745209440502944924,66912268874797854815985]
  phase_lower := by decide +kernel
  phase_upper := by decide +kernel
  accepted := by decide +kernel

def leaf0003 : Leaf 80 where
  rectangle := ⟨(1/80),(1/40),(9/10),(19/20)⟩
  data := momentData0000
  roots := ![39037826178517551934,15079769252937714212077,51166565843372111464900,65760783677778791218226,77367872860637670320717]
  phase_lower := by decide +kernel
  phase_upper := by decide +kernel
  accepted := by decide +kernel

def leaf0004 : Leaf 80 where
  rectangle := ⟨0,(1/80),(19/20),1⟩
  data := momentData0000
  roots := ![14024110855815277947,22042890530409304948203,51166560114418529859411,65760783635608056025817,77367872860643201400870]
  phase_lower := by decide +kernel
  phase_upper := by decide +kernel
  accepted := by decide +kernel

def leaf0005 : Leaf 80 where
  rectangle := ⟨0,(1/80),(9/10),(19/20)⟩
  data := momentData0000
  roots := ![13974538739815418784,15078869339279682987178,51166560114418529859411,65760783635608056025817,77367872860643201400870]
  phase_lower := by decide +kernel
  phase_upper := by decide +kernel
  accepted := by decide +kernel

def leaf0006 : Leaf 80 where
  rectangle := ⟨0,(1/40),(4/5),(9/10)⟩
  data := momentData0000
  roots := ![57798746807479604307,7923194933467786490175,51166565918212523656745,65760783677805423601975,77367872860643215379301]
  phase_lower := by decide +kernel
  phase_upper := by decide +kernel
  accepted := by decide +kernel

def leaf0007 : Leaf 80 where
  rectangle := ⟨(1/80),(1/40),(3/4),(4/5)⟩
  data := momentData0000
  roots := ![53937921770650648302,11473723603603586594133,51166565843372111464900,65760783677778791218226,77367872860637670320717]
  phase_lower := by decide +kernel
  phase_upper := by decide +kernel
  accepted := by decide +kernel

def leaf0008 : Leaf 80 where
  rectangle := ⟨(1/80),(1/40),(7/10),(3/4)⟩
  data := momentData0000
  roots := ![57982123442319630243,21670644990850758381666,51166565843372111464900,65760783677778791218226,77367872860637670320717]
  phase_lower := by decide +kernel
  phase_upper := by decide +kernel
  accepted := by decide +kernel

def leaf0009 : Leaf 80 where
  rectangle := ⟨0,(1/80),(3/4),(4/5)⟩
  data := momentData0000
  roots := ![12774983822457558415,11473019387328465422637,51166560114418529859411,65760783635608056025817,77367872860643201400870]
  phase_lower := by decide +kernel
  phase_upper := by decide +kernel
  accepted := by decide +kernel

def leaf0010 : Leaf 80 where
  rectangle := ⟨0,(1/80),(7/10),(3/4)⟩
  data := momentData0000
  roots := ![11954400827161185856,21669777545277665352319,51166560114418529859411,65760783635608056025817,77367872860643201400870]
  phase_lower := by decide +kernel
  phase_upper := by decide +kernel
  accepted := by decide +kernel

def leaf0011 : Leaf 80 where
  rectangle := ⟨(1/80),(1/40),(13/20),(7/10)⟩
  data := momentData0002
  roots := ![58153325711357523755,3535050890827092832179,47991042785632353167544,68021950707454949919082,78342299912225772161757]
  phase_lower := by decide +kernel
  phase_upper := by decide +kernel
  accepted := by decide +kernel

def leaf0012 : Leaf 80 where
  rectangle := ⟨(1/80),(1/40),(3/5),(13/20)⟩
  data := momentData0002
  roots := ![59060991700297165583,14949861008946034365060,47991042785632353167544,68021950707454949919082,78342299912225772161757]
  phase_lower := by decide +kernel
  phase_upper := by decide +kernel
  accepted := by decide +kernel

def leaf0013 : Leaf 80 where
  rectangle := ⟨0,(1/80),(13/20),(7/10)⟩
  data := momentData0002
  roots := ![3885503545800414107,3533671630111484994586,47991043588905543316435,68021950685661503493313,78342299912004736709755]
  phase_lower := by decide +kernel
  phase_upper := by decide +kernel
  accepted := by decide +kernel

def leaf0014 : Leaf 80 where
  rectangle := ⟨0,(1/80),(3/5),(13/20)⟩
  data := momentData0002
  roots := ![3170788775798924251,14948368119694348348047,47991043588905543316435,68021950685661503493313,78342299912004736709755]
  phase_lower := by decide +kernel
  phase_upper := by decide +kernel
  accepted := by decide +kernel

def leaf0015 : Leaf 80 where
  rectangle := ⟨(1/40),(1/20),(9/10),1⟩
  data := momentData0004
  roots := ![1791315270821494814364,10342983488854153218701,65824978088119032208250,64537771055878110877580,69179290834326369781722]
  phase_lower := by decide +kernel
  phase_upper := by decide +kernel
  accepted := by decide +kernel

def leaf0016 : Leaf 80 where
  rectangle := ⟨(3/80),(1/20),(17/20),(9/10)⟩
  data := momentData0005
  roots := ![121499980873196362051,1115980964034596456871,63754244359525498956274,65474479821145119450694,68920021268873461599374]
  phase_lower := by decide +kernel
  phase_upper := by decide +kernel
  accepted := by decide +kernel

def leaf0017 : Leaf 80 where
  rectangle := ⟨(3/80),(1/20),(4/5),(17/20)⟩
  data := momentData0005
  roots := ![136349147208230805803,12477663041361330686872,63754244359525498956274,65474479821145119450694,68920021268873461599374]
  phase_lower := by decide +kernel
  phase_upper := by decide +kernel
  accepted := by decide +kernel

def leaf0018 : Leaf 80 where
  rectangle := ⟨(1/40),(3/80),(4/5),(9/10)⟩
  data := momentData0005
  roots := ![85372775641520950684,13781962344724226583802,63754150960826306459662,65474479171451947449389,68920021273529399572885]
  phase_lower := by decide +kernel
  phase_upper := by decide +kernel
  accepted := by decide +kernel

def leaf0019 : Leaf 80 where
  rectangle := ⟨(3/80),(1/20),(3/4),(4/5)⟩
  data := momentData0003
  roots := ![160728497435698019247,14260893709196666940369,63452310973285350055145,67066385592707462058984,70034039202141624403870]
  phase_lower := by decide +kernel
  phase_upper := by decide +kernel
  accepted := by decide +kernel

def leaf0020 : Leaf 80 where
  rectangle := ⟨(3/80),(1/20),(7/10),(3/4)⟩
  data := momentData0006
  roots := ![116708252620220494207,10149559137527341147729,64700052059116722643166,68285541189471509827606,69689546120866626475384]
  phase_lower := by decide +kernel
  phase_upper := by decide +kernel
  accepted := by decide +kernel

def leaf0021 : Leaf 80 where
  rectangle := ⟨(1/40),(3/80),(3/4),(4/5)⟩
  data := momentData0003
  roots := ![70820738537954610267,14257999376044691793449,63452271641667840566294,67066384874273249846623,70034039207095177258348]
  phase_lower := by decide +kernel
  phase_upper := by decide +kernel
  accepted := by decide +kernel

def leaf0022 : Leaf 80 where
  rectangle := ⟨(1/40),(3/80),(7/10),(3/4)⟩
  data := momentData0003
  roots := ![66126107682338956448,26927647383661181193328,63452271641667840566294,67066384874273249846623,70034039207095177258348]
  phase_lower := by decide +kernel
  phase_upper := by decide +kernel
  accepted := by decide +kernel

def leaf0023 : Leaf 80 where
  rectangle := ⟨(3/80),(1/20),(13/20),(27/40)⟩
  data := momentData0008
  roots := ![106450495075571371397,6290899555568796925536,50550278588441420736685,52792151172107322005260,69001723848686237650496]
  phase_lower := by decide +kernel
  phase_upper := by decide +kernel
  accepted := by decide +kernel

def leaf0024 : Leaf 80 where
  rectangle := ⟨(3/80),(1/20),(27/40),(7/10)⟩
  data := momentData0008
  roots := ![106032180538781687136,1542812927389757009094,50550278588441420736685,52792151172107322005260,69001723848686237650496]
  phase_lower := by decide +kernel
  phase_upper := by decide +kernel
  accepted := by decide +kernel

def leaf0025 : Leaf 80 where
  rectangle := ⟨(7/160),(1/20),(5/8),(13/20)⟩
  data := momentData0009
  roots := ![87128318545113197761,1571242514467976201423,42921261924381442274456,60195942140151286889701,75953043316929149892410]
  phase_lower := by decide +kernel
  phase_upper := by decide +kernel
  accepted := by decide +kernel

def leaf0026 : Leaf 80 where
  rectangle := ⟨(7/160),(1/20),(3/5),(5/8)⟩
  data := momentData0009
  roots := ![87166188892519533829,6276020407767998475576,42921261924381442274456,60195942140151286889701,75953043316929149892410]
  phase_lower := by decide +kernel
  phase_upper := by decide +kernel
  accepted := by decide +kernel

def leaf0027 : Leaf 80 where
  rectangle := ⟨(3/80),(7/160),(3/5),(5/8)⟩
  data := momentData0009
  roots := ![13128242957261104208,6271409267435979526973,42921310933823846624946,60195942303995025972740,75953043301459059623852]
  phase_lower := by decide +kernel
  phase_upper := by decide +kernel
  accepted := by decide +kernel

def leaf0028 : Leaf 80 where
  rectangle := ⟨(3/80),(7/160),(5/8),(13/20)⟩
  data := momentData0009
  roots := ![14179366188384274885,1566736726041987587925,42921310933823846624946,60195942303995025972740,75953043301459059623852]
  phase_lower := by decide +kernel
  phase_upper := by decide +kernel
  accepted := by decide +kernel

def leaf0029 : Leaf 80 where
  rectangle := ⟨(1/40),(3/80),(13/20),(7/10)⟩
  data := momentData0008
  roots := ![20737494948500520896,7896193724865047305487,50550331416849080274359,52792150938636181667972,69001723831463576981159]
  phase_lower := by decide +kernel
  phase_upper := by decide +kernel
  accepted := by decide +kernel

def leaf0030 : Leaf 80 where
  rectangle := ⟨(1/40),(3/80),(3/5),(5/8)⟩
  data := momentData0008
  roots := ![711668051950383698,15945251445501308590667,50550331416849080274359,52792150938636181667972,69001723831463576981159]
  phase_lower := by decide +kernel
  phase_upper := by decide +kernel
  accepted := by decide +kernel

def leaf0031 : Leaf 80 where
  rectangle := ⟨(1/40),(3/80),(5/8),(13/20)⟩
  data := momentData0008
  roots := ![7384836875987658905,11105809385179524483064,50550331416849080274359,52792150938636181667972,69001723831463576981159]
  phase_lower := by decide +kernel
  phase_upper := by decide +kernel
  accepted := by decide +kernel

def leaf0032 : Leaf 80 where
  rectangle := ⟨(1/16),(3/40),(19/20),1⟩
  data := momentData0011
  roots := ![116542704337543072620,72848047279490960805,80815996192208648505250,77912541747938163003605,72806989376781545761802]
  phase_lower := by decide +kernel
  phase_upper := by decide +kernel
  accepted := by decide +kernel

def leaf0033 : Leaf 80 where
  rectangle := ⟨(1/16),(3/40),(9/10),(19/20)⟩
  data := momentData0011
  roots := ![145524628162046875664,11032622587178001245061,80815996192208648505250,77912541747938163003605,72806989376781545761802]
  phase_lower := by decide +kernel
  phase_upper := by decide +kernel
  accepted := by decide +kernel

def leaf0034 : Leaf 80 where
  rectangle := ⟨(1/20),(1/16),(9/10),1⟩
  data := momentData0011
  roots := ![217093820112299494909,11153319134962465711379,80815496691094415887840,77912541272129651715111,72806989324765512732912]
  phase_lower := by decide +kernel
  phase_upper := by decide +kernel
  accepted := by decide +kernel

def leaf0035 : Leaf 80 where
  rectangle := ⟨(1/16),(3/40),(17/20),(9/10)⟩
  data := momentData0013
  roots := ![185150465731969263176,6719918122303739785147,79381238326531373445288,76457421971436659474566,71349080482867441194814]
  phase_lower := by decide +kernel
  phase_upper := by decide +kernel
  accepted := by decide +kernel

def leaf0036 : Leaf 80 where
  rectangle := ⟨(11/160),(3/40),(33/40),(17/20)⟩
  data := momentData0014
  roots := ![133539696234390773639,891149584099299411134,77720815661107171899631,76302201957804836213554,70868449451028080487757]
  phase_lower := by decide +kernel
  phase_upper := by decide +kernel
  accepted := by decide +kernel

def leaf0037 : Leaf 80 where
  rectangle := ⟨(11/160),(3/40),(4/5),(33/40)⟩
  data := momentData0014
  roots := ![140123286808781966803,7106962654046706762478,77720815661107171899631,76302201957804836213554,70868449451028080487757]
  phase_lower := by decide +kernel
  phase_upper := by decide +kernel
  accepted := by decide +kernel

def leaf0038 : Leaf 80 where
  rectangle := ⟨(1/16),(11/160),(4/5),(17/20)⟩
  data := momentData0014
  roots := ![99550062575062672041,8064944318598843493538,77720701561414340270068,76302200854629497387579,70868449554019899936298]
  phase_lower := by decide +kernel
  phase_upper := by decide +kernel
  accepted := by decide +kernel

def leaf0039 : Leaf 80 where
  rectangle := ⟨(1/20),(1/16),(17/20),(9/10)⟩
  data := momentData0013
  roots := ![291436915727228813817,6724649063417708395627,79380843417315677614701,76457420427430898998939,71349080591952019056978]
  phase_lower := by decide +kernel
  phase_upper := by decide +kernel
  accepted := by decide +kernel

def leaf0040 : Leaf 80 where
  rectangle := ⟨(1/20),(1/16),(4/5),(17/20)⟩
  data := momentData0013
  roots := ![274259244353326899717,18952314733176282682720,79380843417315677614701,76457420427430898998939,71349080591952019056978]
  phase_lower := by decide +kernel
  phase_upper := by decide +kernel
  accepted := by decide +kernel

def leaf0041 : Leaf 80 where
  rectangle := ⟨(11/160),(3/40),(31/40),(4/5)⟩
  data := momentData0015
  roots := ![152039928754194469612,1431286343361257611372,76309404781789648855502,76115015781294530215093,70373304663958342329523]
  phase_lower := by decide +kernel
  phase_upper := by decide +kernel
  accepted := by decide +kernel

def leaf0042 : Leaf 80 where
  rectangle := ⟨(11/160),(3/40),(3/4),(31/40)⟩
  data := momentData0015
  roots := ![157217773186480659153,8092172298250864868310,76309404781789648855502,76115015781294530215093,70373304663958342329523]
  phase_lower := by decide +kernel
  phase_upper := by decide +kernel
  accepted := by decide +kernel

def leaf0043 : Leaf 80 where
  rectangle := ⟨(1/16),(11/160),(31/40),(4/5)⟩
  data := momentData0015
  roots := ![80588430577108258568,1428879957947840567322,76309419987626364540333,76115014871217363402957,70373304680992039967098]
  phase_lower := by decide +kernel
  phase_upper := by decide +kernel
  accepted := by decide +kernel

def leaf0044 : Leaf 80 where
  rectangle := ⟨(1/16),(11/160),(3/4),(31/40)⟩
  data := momentData0015
  roots := ![78130536352970112864,8088766060257673046856,76309419987626364540333,76115014871217363402957,70373304680992039967098]
  phase_lower := by decide +kernel
  phase_upper := by decide +kernel
  accepted := by decide +kernel

def leaf0045 : Leaf 80 where
  rectangle := ⟨(11/160),(3/40),(29/40),(3/4)⟩
  data := momentData0016
  roots := ![155900121239296525528,1389189532535939887095,60560669397645357505682,50296718024732694962454,60881440298354665777683]
  phase_lower := by decide +kernel
  phase_upper := by decide +kernel
  accepted := by decide +kernel

def leaf0046 : Leaf 80 where
  rectangle := ⟨(11/160),(3/40),(7/10),(29/40)⟩
  data := momentData0016
  roots := ![159218742378953011617,6338514073649800824738,60560669397645357505682,50296718024732694962454,60881440298354665777683]
  phase_lower := by decide +kernel
  phase_upper := by decide +kernel
  accepted := by decide +kernel

def leaf0047 : Leaf 80 where
  rectangle := ⟨(1/16),(11/160),(29/40),(3/4)⟩
  data := momentData0016
  roots := ![55640218748470167105,1382879135649003845263,60560865579901723632847,50296717574426973021126,60881440232770472587209]
  phase_lower := by decide +kernel
  phase_upper := by decide +kernel
  accepted := by decide +kernel

def leaf0048 : Leaf 80 where
  rectangle := ⟨(1/16),(11/160),(7/10),(29/40)⟩
  data := momentData0016
  roots := ![53201633180667414631,6331310422460682662300,60560865579901723632847,50296717574426973021126,60881440232770472587209]
  phase_lower := by decide +kernel
  phase_upper := by decide +kernel
  accepted := by decide +kernel

def leaf0049 : Leaf 80 where
  rectangle := ⟨(9/160),(1/16),(3/4),(31/40)⟩
  data := momentData0017
  roots := ![122514031969515322943,7907785106816713660362,70712053433892393806117,71732929692604567448958,68821567187576309701936]
  phase_lower := by decide +kernel
  phase_upper := by decide +kernel
  accepted := by decide +kernel

def leaf0050 : Leaf 80 where
  rectangle := ⟨(9/160),(1/16),(31/40),(4/5)⟩
  data := momentData0017
  roots := ![118460983578199107346,1397251388991098521203,70712053433892393806117,71732929692604567448958,68821567187576309701936]
  phase_lower := by decide +kernel
  phase_upper := by decide +kernel
  accepted := by decide +kernel

def leaf0051 : Leaf 80 where
  rectangle := ⟨(1/20),(9/160),(3/4),(4/5)⟩
  data := momentData0017
  roots := ![60905757294794413562,9389845436585795696676,70712058453365563579115,71732929065959149204460,68821567200257699100887]
  phase_lower := by decide +kernel
  phase_upper := by decide +kernel
  accepted := by decide +kernel

def leaf0052 : Leaf 80 where
  rectangle := ⟨(9/160),(1/16),(29/40),(3/4)⟩
  data := momentData0016
  roots := ![50749152853753398140,1377582631984929509733,60561010950991743179537,50296717250451818763626,60881440190103017530922]
  phase_lower := by decide +kernel
  phase_upper := by decide +kernel
  accepted := by decide +kernel

def leaf0053 : Leaf 80 where
  rectangle := ⟨(9/160),(1/16),(7/10),(29/40)⟩
  data := momentData0016
  roots := ![40585269989074330170,6325273375888618039485,60561010950991743179537,50296717250451818763626,60881440190103017530922]
  phase_lower := by decide +kernel
  phase_upper := by decide +kernel
  accepted := by decide +kernel

def leaf0054 : Leaf 80 where
  rectangle := ⟨(1/20),(9/160),(7/10),(29/40)⟩
  data := momentData0016
  roots := ![28678618738929382848,6320300277405975270458,60561115149072080852516,50296717024650181068606,60881440163486880896369]
  phase_lower := by decide +kernel
  phase_upper := by decide +kernel
  accepted := by decide +kernel

def leaf0055 : Leaf 80 where
  rectangle := ⟨(1/20),(9/160),(29/40),(3/4)⟩
  data := momentData0016
  roots := ![45808628406689630263,1373211709776582362679,60561115149072080852516,50296717024650181068606,60881440163486880896369]
  phase_lower := by decide +kernel
  phase_upper := by decide +kernel
  accepted := by decide +kernel

def leaf0056 : Leaf 80 where
  rectangle := ⟨(11/160),(3/40),(27/40),(7/10)⟩
  data := momentData0019
  roots := ![152338164619316631590,1680487760354839981219,54796723125601503571237,52561993187516799615927,65286094141157285219994]
  phase_lower := by decide +kernel
  phase_upper := by decide +kernel
  accepted := by decide +kernel

def leaf0057 : Leaf 80 where
  rectangle := ⟨(11/160),(3/40),(13/20),(27/40)⟩
  data := momentData0019
  roots := ![153468318094031729571,6835823280127589595162,54796723125601503571237,52561993187516799615927,65286094141157285219994]
  phase_lower := by decide +kernel
  phase_upper := by decide +kernel
  accepted := by decide +kernel

def leaf0058 : Leaf 80 where
  rectangle := ⟨(1/16),(11/160),(27/40),(7/10)⟩
  data := momentData0019
  roots := ![35522948323125626854,1671196902055149365117,54796951984992224149969,52561993645888226570634,65286094007441821495513]
  phase_lower := by decide +kernel
  phase_upper := by decide +kernel
  accepted := by decide +kernel

def leaf0059 : Leaf 80 where
  rectangle := ⟨(1/16),(11/160),(13/20),(27/40)⟩
  data := momentData0019
  roots := ![33374811385743863561,6825911654810736124061,54796951984992224149969,52561993645888226570634,65286094007441821495513]
  phase_lower := by decide +kernel
  phase_upper := by decide +kernel
  accepted := by decide +kernel

def leaf0060 : Leaf 80 where
  rectangle := ⟨(11/160),(3/40),(5/8),(13/20)⟩
  data := momentData0020
  roots := ![142338571200741326271,1657801775949439335237,48474237053060771285754,57203179075487143386540,71568754801321725717626]
  phase_lower := by decide +kernel
  phase_upper := by decide +kernel
  accepted := by decide +kernel

def leaf0061 : Leaf 80 where
  rectangle := ⟨(11/160),(3/40),(3/5),(5/8)⟩
  data := momentData0020
  roots := ![142404637728490716037,6602465958602956098666,48474237053060771285754,57203179075487143386540,71568754801321725717626]
  phase_lower := by decide +kernel
  phase_upper := by decide +kernel
  accepted := by decide +kernel

def leaf0062 : Leaf 80 where
  rectangle := ⟨(1/16),(11/160),(5/8),(13/20)⟩
  data := momentData0020
  roots := ![21897154485672076720,1646979481164858202175,48474430353814263523553,57203180496834269479574,71568754657291909122208]
  phase_lower := by decide +kernel
  phase_upper := by decide +kernel
  accepted := by decide +kernel

def leaf0063 : Leaf 80 where
  rectangle := ⟨(1/16),(11/160),(3/5),(5/8)⟩
  data := momentData0020
  roots := ![20191764428307233384,6591429489028724152301,48474430353814263523553,57203180496834269479574,71568754657291909122208]
  phase_lower := by decide +kernel
  phase_upper := by decide +kernel
  accepted := by decide +kernel

end Erdos513.Certificates.ArithmeticA4Data
