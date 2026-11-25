import Erdos513.Certificates.ArithmeticA7Moments00

/- Original A7 rows, Howe--Huffman--Kohlmeyer--Kruer, Hexagon 2611.00583v1.
AI-assisted certificate generation. Every proof field is kernel checked;
the external arithmetic only proposes witnesses. -/
set_option maxHeartbeats 0
set_option maxRecDepth 300000
set_option Elab.async false

namespace Erdos513.Certificates.ArithmeticA7Data
open ArithmeticA6Certificate ArithmeticRows EndpointInterval
open ArithmeticGroupedMoments

def leaf0000 : Leaf 80 where
  rectangle := ⟨(17/100),(9/50),(243/320),(19/25)⟩
  data := momentData0000
  roots := ![5635403240067738791110,57038067936589642919,-7960587711187462035,1138344499936618095547,51941128741095954510]
  phase_lower := by decide +kernel
  phase_upper := by decide +kernel
  accepted := by decide +kernel

def leaf0001 : Leaf 80 where
  rectangle := ⟨(9/50),(37/200),(243/320),(19/25)⟩
  data := momentData0000
  roots := ![5691480975359033958229,30135481288583742760,-7960704896460511454,1138343981268945126320,51941128489850249069]
  phase_lower := by decide +kernel
  phase_upper := by decide +kernel
  accepted := by decide +kernel

def leaf0002 : Leaf 80 where
  rectangle := ⟨(37/200),(3/16),(243/320),(19/25)⟩
  data := momentData0000
  roots := ![5715010979596047901126,15495034964878312012,-7960773990637543454,1138343674922468099189,51941128335223779822]
  phase_lower := by decide +kernel
  phase_upper := by decide +kernel
  accepted := by decide +kernel

def leaf0003 : Leaf 80 where
  rectangle := ⟨(3/16),(19/100),(243/320),(19/25)⟩
  data := momentData0000
  roots := ![5858456138216577571934,8188526771696926639,-7960790158755556409,1138343508813647356141,51941128249674852769]
  phase_lower := by decide +kernel
  phase_upper := by decide +kernel
  accepted := by decide +kernel

def leaf0004 : Leaf 80 where
  rectangle := ⟨(17/100),(9/50),(607/800),(243/320)⟩
  data := momentData0000
  roots := ![5577601849167762561721,56961834356769317870,-8097843216114503656,1138344499936618095547,51941128741095954510]
  phase_lower := by decide +kernel
  phase_upper := by decide +kernel
  accepted := by decide +kernel

def leaf0005 : Leaf 80 where
  rectangle := ⟨(9/50),(37/200),(607/800),(243/320)⟩
  data := momentData0000
  roots := ![5634699712656102335392,30095290872071104628,-8097959140205465100,1138343981268945126320,51941128489850249069]
  phase_lower := by decide +kernel
  phase_upper := by decide +kernel
  accepted := by decide +kernel

def leaf0006 : Leaf 80 where
  rectangle := ⟨(37/200),(19/100),(607/800),(243/320)⟩
  data := momentData0000
  roots := ![5923794499536154221926,16109743055454920552,-8097985485382168414,1138343674922469734675,51941128335223779822]
  phase_lower := by decide +kernel
  phase_upper := by decide +kernel
  accepted := by decide +kernel

def leaf0007 : Leaf 80 where
  rectangle := ⟨(17/100),(9/50),(303/400),(607/800)⟩
  data := momentData0000
  roots := ![5570652058893219264020,56931914066511663710,-8192725348541224929,1138344499936618095547,51941128741095954510]
  phase_lower := by decide +kernel
  phase_upper := by decide +kernel
  accepted := by decide +kernel

def leaf0008 : Leaf 80 where
  rectangle := ⟨(9/50),(37/200),(303/400),(607/800)⟩
  data := momentData0000
  roots := ![5629204150366023291743,30079555202636853190,-8192840178079873278,1138343981268945126320,51941128489850249069]
  phase_lower := by decide +kernel
  phase_upper := by decide +kernel
  accepted := by decide +kernel

def leaf0009 : Leaf 80 where
  rectangle := ⟨(37/200),(19/100),(303/400),(1213/1600)⟩
  data := momentData0000
  roots := ![5812365477297870591922,16067026159516475085,-8372491274579345044,1138343674922469734675,51941128335223779822]
  phase_lower := by decide +kernel
  phase_upper := by decide +kernel
  accepted := by decide +kernel

def leaf0010 : Leaf 80 where
  rectangle := ⟨(37/200),(19/100),(1213/1600),(607/800)⟩
  data := momentData0000
  roots := ![5867999796810727663700,16088435791271249167,-8235239074073034538,1138343674922469734675,51941128335223779822]
  phase_lower := by decide +kernel
  phase_upper := by decide +kernel
  accepted := by decide +kernel

def leaf0011 : Leaf 80 where
  rectangle := ⟨(17/100),(9/50),(121/160),(303/400)⟩
  data := momentData0000
  roots := ![5456207756300040743582,56777631243750589705,-8466754809601115012,1138344499936618095547,51941128741095954510]
  phase_lower := by decide +kernel
  phase_upper := by decide +kernel
  accepted := by decide +kernel

def leaf0012 : Leaf 80 where
  rectangle := ⟨(9/50),(37/200),(121/160),(303/400)⟩
  data := momentData0000
  roots := ![5516803430322607901463,29998215182778218421,-8466867109438727481,1138343981268945126320,51941128489850249069]
  phase_lower := by decide +kernel
  phase_upper := by decide +kernel
  accepted := by decide +kernel

def leaf0013 : Leaf 80 where
  rectangle := ⟨(37/200),(19/100),(121/160),(303/400)⟩
  data := momentData0000
  roots := ![5808599027054115800311,16057668903909221659,-8466891297259960738,1138343674922469734675,51941128335223779822]
  phase_lower := by decide +kernel
  phase_upper := by decide +kernel
  accepted := by decide +kernel

def leaf0014 : Leaf 80 where
  rectangle := ⟨(17/100),(9/50),(151/200),(121/160)⟩
  data := momentData0000
  roots := ![5342409130679334738709,56621874497048788599,-8740763464232791633,1138344499936618095547,51941128741095954510]
  phase_lower := by decide +kernel
  phase_upper := by decide +kernel
  accepted := by decide +kernel

def leaf0015 : Leaf 80 where
  rectangle := ⟨(9/50),(19/100),(151/200),(1209/1600)⟩
  data := momentData0000
  roots := ![5827530475610005483171,31090137199951865063,-8921351201540604003,1138343981268948311270,51941128489850249069]
  phase_lower := by decide +kernel
  phase_upper := by decide +kernel
  accepted := by decide +kernel

def leaf0016 : Leaf 80 where
  rectangle := ⟨(9/50),(19/100),(1209/1600),(121/160)⟩
  data := momentData0000
  roots := ![5882751087424759638515,31132615539421401209,-8784118993317528313,1138343981268948311270,51941128489850249069]
  phase_lower := by decide +kernel
  phase_upper := by decide +kernel
  accepted := by decide +kernel

def leaf0017 : Leaf 80 where
  rectangle := ⟨(17/100),(9/50),(301/400),(603/800)⟩
  data := momentData0000
  roots := ![5116764432082339618063,56305934323047985280,-9288669729291025797,1138344499936618095547,51941128741095954510]
  phase_lower := by decide +kernel
  phase_upper := by decide +kernel
  accepted := by decide +kernel

def leaf0018 : Leaf 80 where
  rectangle := ⟨(9/50),(19/100),(301/400),(603/800)⟩
  data := momentData0000
  roots := ![5715397776222602648512,30985161247823136803,-9288691108616924548,1138343981268948311270,51941128489850249069]
  phase_lower := by decide +kernel
  phase_upper := by decide +kernel
  accepted := by decide +kernel

def leaf0019 : Leaf 80 where
  rectangle := ⟨(17/100),(9/50),(603/800),(151/200)⟩
  data := momentData0000
  roots := ![5229260060709226824028,56464642587852969366,-9014739173555029977,1138344499936618095547,51941128741095954510]
  phase_lower := by decide +kernel
  phase_upper := by decide +kernel
  accepted := by decide +kernel

def leaf0020 : Leaf 80 where
  rectangle := ⟨(9/50),(19/100),(603/800),(151/200)⟩
  data := momentData0000
  roots := ![5824665989001271517097,31071103641125682503,-9014763315934114068,1138343981268948311270,51941128489850249069]
  phase_lower := by decide +kernel
  phase_upper := by decide +kernel
  accepted := by decide +kernel

def leaf0021 : Leaf 80 where
  rectangle := ⟨(17/100),(19/100),(3/4),(601/800)⟩
  data := momentData0000
  roots := ![5947983846246677086627,58353635244951881876,-9836185321694620232,1138344499936624139409,51941128741095954510]
  phase_lower := by decide +kernel
  phase_upper := by decide +kernel
  accepted := by decide +kernel

def leaf0022 : Leaf 80 where
  rectangle := ⟨(17/100),(9/50),(601/800),(301/400)⟩
  data := momentData0000
  roots := ![5004926137429675498238,56145748555353944085,-9562542854053905823,1138344499936618095547,51941128741095954510]
  phase_lower := by decide +kernel
  phase_upper := by decide +kernel
  accepted := by decide +kernel

def leaf0023 : Leaf 80 where
  rectangle := ⟨(9/50),(19/100),(601/800),(301/400)⟩
  data := momentData0000
  roots := ![5606784672786428344404,30898419736996607716,-9562561466203494755,1138343981268948311270,51941128489850249069]
  phase_lower := by decide +kernel
  phase_upper := by decide +kernel
  accepted := by decide +kernel

def leaf0024 : Leaf 80 where
  rectangle := ⟨(17/100),(19/100),(299/400),(599/800)⟩
  data := momentData0000
  roots := ![5732223747218783722246,58017385645018009478,-10383532189918915701,1138344499936624139409,51941128741095954510]
  phase_lower := by decide +kernel
  phase_upper := by decide +kernel
  accepted := by decide +kernel

def leaf0025 : Leaf 80 where
  rectangle := ⟨(17/100),(19/100),(599/800),(3/4)⟩
  data := momentData0000
  roots := ![5839773314589171064938,58186268605653061634,-10109906090121198626,1138344499936624139409,51941128741095954510]
  phase_lower := by decide +kernel
  phase_upper := by decide +kernel
  accepted := by decide +kernel

def leaf0026 : Leaf 80 where
  rectangle := ⟨(17/100),(19/100),(149/200),(597/800)⟩
  data := momentData0000
  roots := ![5519122947604308704954,57675067759858683082,-10930450113027889203,1138344499936624139409,51941128741095954510]
  phase_lower := by decide +kernel
  phase_upper := by decide +kernel
  accepted := by decide +kernel

def leaf0027 : Leaf 80 where
  rectangle := ⟨(17/100),(19/100),(597/800),(299/400)⟩
  data := momentData0000
  roots := ![5625339003103709779785,57846985599398187134,-10657051070326219982,1138344499936624139409,51941128741095954510]
  phase_lower := by decide +kernel
  phase_upper := by decide +kernel
  accepted := by decide +kernel

def leaf0028 : Leaf 80 where
  rectangle := ⟨(17/100),(19/100),(37/50),(297/400)⟩
  data := momentData0000
  roots := ![5315762804271404107961,57240254701431114086,-9768993267636323705,1138344499936624139409,51941128741095954510]
  phase_lower := by decide +kernel
  phase_upper := by decide +kernel
  accepted := by decide +kernel

def leaf0029 : Leaf 80 where
  rectangle := ⟨(17/100),(19/100),(297/400),(149/200)⟩
  data := momentData0000
  roots := ![5523341412704019403308,57591591147411364079,-10325383867364042567,1138344499936624139409,51941128741095954510]
  phase_lower := by decide +kernel
  phase_upper := by decide +kernel
  accepted := by decide +kernel

def leaf0030 : Leaf 80 where
  rectangle := ⟨(17/100),(19/100),(147/200),(59/80)⟩
  data := momentData0000
  roots := ![4908875796774134107628,56519338035704436349,-8647153768412692179,1138344499936624139409,51941128741095954510]
  phase_lower := by decide +kernel
  phase_upper := by decide +kernel
  accepted := by decide +kernel

def leaf0031 : Leaf 80 where
  rectangle := ⟨(17/100),(19/100),(59/80),(37/50)⟩
  data := momentData0000
  roots := ![5110930538937158429053,56882838042099298283,-9209556775387320519,1138344499936624139409,51941128741095954510]
  phase_lower := by decide +kernel
  phase_upper := by decide +kernel
  accepted := by decide +kernel

def leaf0032 : Leaf 80 where
  rectangle := ⟨(17/100),(19/100),(73/100),(293/400)⟩
  data := momentData0000
  roots := ![4513224057056413217178,55774080165854993051,-7513773661402205232,1138344499936624139409,51941128741095954510]
  phase_lower := by decide +kernel
  phase_upper := by decide +kernel
  accepted := by decide +kernel

def leaf0033 : Leaf 80 where
  rectangle := ⟨(17/100),(19/100),(293/400),(147/200)⟩
  data := momentData0000
  roots := ![4709629849383645379062,56149752488527073322,-8081865212055775026,1138344499936624139409,51941128741095954510]
  phase_lower := by decide +kernel
  phase_upper := by decide +kernel
  accepted := by decide +kernel

def leaf0034 : Leaf 80 where
  rectangle := ⟨(17/100),(19/100),(29/40),(73/100)⟩
  data := momentData0000
  roots := ![4559165571081425384179,55573668675944090493,-6068644995964862344,1138344499936624139409,51941128741095954510]
  phase_lower := by decide +kernel
  phase_upper := by decide +kernel
  accepted := by decide +kernel

def leaf0035 : Leaf 80 where
  rectangle := ⟨(17/100),(19/100),(18/25),(29/40)⟩
  data := momentData0000
  roots := ![4187003574308052620416,54792272647422355912,-4907959734730078680,1138344499936624139409,51941128741095954510]
  phase_lower := by decide +kernel
  phase_upper := by decide +kernel
  accepted := by decide +kernel

def leaf0036 : Leaf 80 where
  rectangle := ⟨(17/100),(19/100),(143/200),(18/25)⟩
  data := momentData0000
  roots := ![3826782099844507489335,53986553802467300790,-3737645227437673757,1138344499936624139409,51941128741095954510]
  phase_lower := by decide +kernel
  phase_upper := by decide +kernel
  accepted := by decide +kernel

def leaf0037 : Leaf 80 where
  rectangle := ⟨(17/100),(19/100),(71/100),(143/200)⟩
  data := momentData0000
  roots := ![3478755113651616366033,53156548261777512415,-2558443559935584637,1138344499936624139409,51941128741095954510]
  phase_lower := by decide +kernel
  phase_upper := by decide +kernel
  accepted := by decide +kernel

def leaf0038 : Leaf 80 where
  rectangle := ⟨(17/100),(19/100),(141/200),(71/100)⟩
  data := momentData0000
  roots := ![3143177604573566262940,52302309849530258280,-1371122375049953375,1138344499936624139409,51941128741095954510]
  phase_lower := by decide +kernel
  phase_upper := by decide +kernel
  accepted := by decide +kernel

def leaf0039 : Leaf 80 where
  rectangle := ⟨(17/100),(19/100),(7/10),(141/200)⟩
  data := momentData0000
  roots := ![2820305474591606557974,51423910842898366235,-176474781286158103,1138344499936624139409,51941128741095954510]
  phase_lower := by decide +kernel
  phase_upper := by decide +kernel
  accepted := by decide +kernel

def leaf0040 : Leaf 80 where
  rectangle := ⟨(17/100),(19/100),(139/200),(7/10)⟩
  data := momentData0000
  roots := ![2510395424789258925678,50521442769962288970,96591943645582932347,1138344499936624139409,51941128741095954510]
  phase_lower := by decide +kernel
  phase_upper := by decide +kernel
  accepted := by decide +kernel

def leaf0041 : Leaf 80 where
  rectangle := ⟨(17/100),(19/100),(69/100),(139/200)⟩
  data := momentData0000
  roots := ![2213704836978754198015,49595017264544892858,210353306479419118663,1138344499936624139409,51941128741095954510]
  phase_lower := by decide +kernel
  phase_upper := by decide +kernel
  accepted := by decide +kernel

def leaf0042 : Leaf 80 where
  rectangle := ⟨(17/100),(19/100),(137/200),(69/100)⟩
  data := momentData0000
  roots := ![1930491650941732313981,48644766988451197238,324566748395928387268,1138344499936624139409,51941128741095954510]
  phase_lower := by decide +kernel
  phase_upper := by decide +kernel
  accepted := by decide +kernel

def leaf0043 : Leaf 80 where
  rectangle := ⟨(17/100),(19/100),(17/25),(137/200)⟩
  data := momentData0000
  roots := ![1661014237240791678710,47670846634044305631,439148068207749066696,1138344499936624139409,51941128741095954510]
  phase_lower := by decide +kernel
  phase_upper := by decide +kernel
  accepted := by decide +kernel

def leaf0044 : Leaf 80 where
  rectangle := ⟨(17/100),(19/100),(27/40),(271/400)⟩
  data := momentData0000
  roots := ![1056786698919992024523,45980368055028669121,519045338732889145581,1138344499936624139409,51941128741095954510]
  phase_lower := by decide +kernel
  phase_upper := by decide +kernel
  accepted := by decide +kernel

def leaf0045 : Leaf 80 where
  rectangle := ⟨(17/100),(19/100),(271/400),(17/25)⟩
  data := momentData0000
  roots := ![1101094108733207319903,46488045414037250689,461952396211885257558,1138344499936624139409,51941128741095954510]
  phase_lower := by decide +kernel
  phase_upper := by decide +kernel
  accepted := by decide +kernel

def leaf0046 : Leaf 80 where
  rectangle := ⟨(17/100),(19/100),(269/400),(27/40)⟩
  data := momentData0002
  roots := ![1636699255372547147897,34627076330211834318,1267494357066945474209,896374132322726543736,46778746988942920927]
  phase_lower := by decide +kernel
  phase_upper := by decide +kernel
  accepted := by decide +kernel

def leaf0047 : Leaf 80 where
  rectangle := ⟨(17/100),(19/100),(67/100),(269/400)⟩
  data := momentData0002
  roots := ![1497924188184931247460,34024862381693875497,1338343069391956659191,896374132322726543736,46778746988942920927]
  phase_lower := by decide +kernel
  phase_upper := by decide +kernel
  accepted := by decide +kernel

def leaf0048 : Leaf 80 where
  rectangle := ⟨(17/100),(19/100),(267/400),(67/100)⟩
  data := momentData0002
  roots := ![1362433533477775070013,33417647982439336031,1409114021567571684556,896374132322726543736,46778746988942920927]
  phase_lower := by decide +kernel
  phase_upper := by decide +kernel
  accepted := by decide +kernel

def leaf0049 : Leaf 80 where
  rectangle := ⟨(17/100),(19/100),(133/200),(267/400)⟩
  data := momentData0002
  roots := ![1230258515299148375363,32805472765350182621,1479792377540658172884,896374132322726543736,46778746988942920927]
  phase_lower := by decide +kernel
  phase_upper := by decide +kernel
  accepted := by decide +kernel

def leaf0050 : Leaf 80 where
  rectangle := ⟨(17/100),(19/100),(53/80),(133/200)⟩
  data := momentData0002
  roots := ![1101430366585775918952,32188377654721586036,1550362313433226695806,896374132322726543736,46778746988942920927]
  phase_lower := by decide +kernel
  phase_upper := by decide +kernel
  accepted := by decide +kernel

def leaf0051 : Leaf 80 where
  rectangle := ⟨(17/100),(19/100),(33/50),(53/80)⟩
  data := momentData0002
  roots := ![975980324877544424979,31566404882163316545,1620808488317331034747,896374132322726543736,46778746988942920927]
  phase_lower := by decide +kernel
  phase_upper := by decide +kernel
  accepted := by decide +kernel

def leaf0052 : Leaf 80 where
  rectangle := ⟨(17/100),(19/100),(263/400),(33/50)⟩
  data := momentData0002
  roots := ![853939627962799564803,30939598003261599424,1691115418418967953923,896374132322726543736,46778746988942920927]
  phase_lower := by decide +kernel
  phase_upper := by decide +kernel
  accepted := by decide +kernel

def leaf0053 : Leaf 80 where
  rectangle := ⟨(17/100),(19/100),(131/200),(263/400)⟩
  data := momentData0002
  roots := ![875730344204222805553,30308001915126904791,1761267479720972739203,896374132322726543736,46778746988942920927]
  phase_lower := by decide +kernel
  phase_upper := by decide +kernel
  accepted := by decide +kernel

def leaf0054 : Leaf 80 where
  rectangle := ⟨(17/100),(19/100),(261/400),(523/800)⟩
  data := momentData0002
  roots := ![871884661859998942986,29307121560040238398,1805553566802387398509,896374132322726543736,46778746988942920927]
  phase_lower := by decide +kernel
  phase_upper := by decide +kernel
  accepted := by decide +kernel

def leaf0055 : Leaf 80 where
  rectangle := ⟨(17/100),(19/100),(523/800),(131/200)⟩
  data := momentData0002
  roots := ![808105976163933852620,29627202919232555602,1770727909528979081592,896374132322726543736,46778746988942920927]
  phase_lower := by decide +kernel
  phase_upper := by decide +kernel
  accepted := by decide +kernel

def leaf0056 : Leaf 80 where
  rectangle := ⟨(17/100),(19/100),(521/800),(261/400)⟩
  data := momentData0002
  roots := ![936673610832592835053,28985870955915213352,1840331957665071355002,896374132322726543736,46778746988942920927]
  phase_lower := by decide +kernel
  phase_upper := by decide +kernel
  accepted := by decide +kernel

def leaf0057 : Leaf 80 where
  rectangle := ⟨(17/100),(19/100),(13/20),(521/800)⟩
  data := momentData0002
  roots := ![1002475268647241343202,28663457269163919022,1875061084969031566257,896374132322726543736,46778746988942920927]
  phase_lower := by decide +kernel
  phase_upper := by decide +kernel
  accepted := by decide +kernel

def leaf0058 : Leaf 80 where
  rectangle := ⟨(17/100),(9/50),(259/400),(519/800)⟩
  data := momentData0001
  roots := ![-165885498594148823015,6307887350841306065,1938923737981335992788,437238856754026700650,29322320623033237515]
  phase_lower := by decide +kernel
  phase_upper := by decide +kernel
  accepted := by decide +kernel

def leaf0059 : Leaf 80 where
  rectangle := ⟨(9/50),(19/100),(259/400),(519/800)⟩
  data := momentData0001
  roots := ![520294290680206388703,10930659450715007425,1938826444440455872693,437238847992587734584,29322321073232294802]
  phase_lower := by decide +kernel
  phase_upper := by decide +kernel
  accepted := by decide +kernel

def leaf0060 : Leaf 80 where
  rectangle := ⟨(17/100),(9/50),(519/800),(13/20)⟩
  data := momentData0001
  roots := ![-142785209258391552355,6667278998158569091,1911021414304887759162,437238856754026700650,29322320623033237515]
  phase_lower := by decide +kernel
  phase_upper := by decide +kernel
  accepted := by decide +kernel

def leaf0061 : Leaf 80 where
  rectangle := ⟨(9/50),(19/100),(519/800),(13/20)⟩
  data := momentData0001
  roots := ![568429969132619214961,11109147042825232479,1910923618354661793995,437238847992587734584,29322321073232294802]
  phase_lower := by decide +kernel
  phase_upper := by decide +kernel
  accepted := by decide +kernel

def leaf0062 : Leaf 80 where
  rectangle := ⟨(17/100),(19/100),(129/200),(517/800)⟩
  data := momentData0001
  roots := ![514857943031025082842,20058807517325914222,1994549676280768212833,437238906989279457392,29322321073233449211]
  phase_lower := by decide +kernel
  phase_upper := by decide +kernel
  accepted := by decide +kernel

def leaf0063 : Leaf 80 where
  rectangle := ⟨(17/100),(9/50),(517/800),(259/400)⟩
  data := momentData0001
  roots := ![-188688211524884373842,5947913331716183699,1966763098603948248116,437238856754026700650,29322320623033237515]
  phase_lower := by decide +kernel
  phase_upper := by decide +kernel
  accepted := by decide +kernel

end Erdos513.Certificates.ArithmeticA7Data
