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

def leaf0064 : Leaf 80 where
  rectangle := ⟨(593/2560),(1489/6400),(247/400),(31/50)⟩
  data := momentData0000
  roots := ![-112615948279720294322,-844737018068803345,1597354850110115489,351880135455532257915,10712207184363063176]
  phase_lower := by decide +kernel
  phase_upper := by decide +kernel
  accepted := by decide +kernel

def leaf0065 : Leaf 80 where
  rectangle := ⟨(593/2560),(1489/6400),(123/200),(247/400)⟩
  data := momentData0000
  roots := ![-98104391250927008280,-704670742833085702,1594314033069884551,351880135455532257915,10712207184363063176]
  phase_lower := by decide +kernel
  phase_upper := by decide +kernel
  accepted := by decide +kernel

def leaf0066 : Leaf 80 where
  rectangle := ⟨(369/1600),(593/2560),(247/400),(31/50)⟩
  data := momentData0000
  roots := ![-117873665436946651650,-886773561996962502,1656500369393160789,351880047617924271217,10712207173021759395]
  phase_lower := by decide +kernel
  phase_upper := by decide +kernel
  accepted := by decide +kernel

def leaf0067 : Leaf 80 where
  rectangle := ⟨(369/1600),(593/2560),(123/200),(247/400)⟩
  data := momentData0000
  roots := ![-103245856097035415186,-740950889068964167,1653341273521766186,351880047617924271217,10712207173021759395]
  phase_lower := by decide +kernel
  phase_upper := by decide +kernel
  accepted := by decide +kernel

def leaf0068 : Leaf 80 where
  rectangle := ⟨(369/1600),(1489/6400),(61/100),(123/200)⟩
  data := momentData0000
  roots := ![-25292886822265604206,-225039427797842472,1670981327636502493,351880135457462580650,10712207186952520461]
  phase_lower := by decide +kernel
  phase_upper := by decide +kernel
  accepted := by decide +kernel

def leaf0069 : Leaf 80 where
  rectangle := ⟨(369/1600),(751/3200),(3/5),(61/100)⟩
  data := momentData0000
  roots := ![288295384721028946625,7241862561651912446,1705298842020879853,351880315798696169452,10712207215741710388]
  phase_lower := by decide +kernel
  phase_upper := by decide +kernel
  accepted := by decide +kernel

def leaf0070 : Leaf 80 where
  rectangle := ⟨(2939/12800),(369/1600),(247/400),(31/50)⟩
  data := momentData0000
  roots := ![-123108554118264544207,-928448838125464262,1714869536662809564,351879961307376213330,10712207161926140872]
  phase_lower := by decide +kernel
  phase_upper := by decide +kernel
  accepted := by decide +kernel

def leaf0071 : Leaf 80 where
  rectangle := ⟨(2939/12800),(369/1600),(123/200),(247/400)⟩
  data := momentData0000
  roots := ![-108365001977975367307,-776920035763556979,1711593709243745580,351879961307376213330,10712207161926140872]
  phase_lower := by decide +kernel
  phase_upper := by decide +kernel
  accepted := by decide +kernel

def leaf0072 : Leaf 80 where
  rectangle := ⟨(1463/6400),(2939/12800),(247/400),(31/50)⟩
  data := momentData0000
  roots := ![-128320614323673971995,-969764405047862670,1772469175492613830,351879876503889883856,10712207151071919119]
  phase_lower := by decide +kernel
  phase_upper := by decide +kernel
  accepted := by decide +kernel

def leaf0073 : Leaf 80 where
  rectangle := ⟨(1463/6400),(2939/12800),(123/200),(247/400)⟩
  data := momentData0000
  roots := ![-113461828893746864644,-812579521060220466,1769078150256093468,351879876503889883856,10712207151071919119]
  phase_lower := by decide +kernel
  phase_upper := by decide +kernel
  accepted := by decide +kernel

def leaf0074 : Leaf 80 where
  rectangle := ⟨(1463/6400),(369/1600),(61/100),(123/200)⟩
  data := momentData0000
  roots := ![-35317009926886167794,-273154863581517230,1787764101805760115,351879961309239568198,10712207164403815314]
  phase_lower := by decide +kernel
  phase_upper := by decide +kernel
  accepted := by decide +kernel

def leaf0075 : Leaf 80 where
  rectangle := ⟨(2913/12800),(1463/6400),(247/400),(31/50)⟩
  data := momentData0000
  roots := ![-133509846053174935014,-1010721821357711776,1829306079336392096,351879793187642452678,10712207140454862075]
  phase_lower := by decide +kernel
  phase_upper := by decide +kernel
  accepted := by decide +kernel

def leaf0076 : Leaf 80 where
  rectangle := ⟨(2913/12800),(1463/6400),(123/200),(247/400)⟩
  data := momentData0000
  roots := ![-118536336844349907197,-847930683102310954,1825801376518968230,351879793187642452678,10712207140454862075]
  phase_lower := by decide +kernel
  phase_upper := by decide +kernel
  accepted := by decide +kernel

def leaf0077 : Leaf 80 where
  rectangle := ⟨(29/128),(2913/12800),(247/400),(31/50)⟩
  data := momentData0000
  roots := ![-138676249306767433266,-1051322645648565627,1885387011528229370,351879711338985679410,10712207130070850535]
  phase_lower := by decide +kernel
  phase_upper := by decide +kernel
  accepted := by decide +kernel

def leaf0078 : Leaf 80 where
  rectangle := ⟨(29/128),(2913/12800),(123/200),(247/400)⟩
  data := momentData0000
  roots := ![-123588525829784494967,-882974860033184771,1881770137932415895,351879711338985679410,10712207130070850535]
  phase_lower := by decide +kernel
  phase_upper := by decide +kernel
  accepted := by decide +kernel

def leaf0079 : Leaf 80 where
  rectangle := ⟨(29/128),(1463/6400),(61/100),(123/200)⟩
  data := momentData0000
  roots := ![-45254634657061792481,-320476155260028633,1901474029034235209,351879793189440598620,10712207142824590743]
  phase_lower := by decide +kernel
  phase_upper := by decide +kernel
  accepted := by decide +kernel

def leaf0080 : Leaf 80 where
  rectangle := ⟨(29/128),(369/1600),(3/5),(121/200)⟩
  data := momentData0000
  roots := ![107394804054164577258,6200632184840577351,1885601824671578753,351879961312868247671,10712207169196765894]
  phase_lower := by decide +kernel
  phase_upper := by decide +kernel
  accepted := by decide +kernel

def leaf0081 : Leaf 80 where
  rectangle := ⟨(29/128),(369/1600),(121/200),(61/100)⟩
  data := momentData0000
  roots := ![33164063448495517106,3194439464506721421,1896167289991487675,351879961312868247671,10712207169196765894]
  phase_lower := by decide +kernel
  phase_upper := by decide +kernel
  accepted := by decide +kernel

def leaf0082 : Leaf 80 where
  rectangle := ⟨(2887/12800),(29/128),(247/400),(31/50)⟩
  data := momentData0000
  roots := ![-143819824084451466747,-1091568436513978270,1940718705282477154,351879630938445150009,10712207119915765292]
  phase_lower := by decide +kernel
  phase_upper := by decide +kernel
  accepted := by decide +kernel

def leaf0083 : Leaf 80 where
  rectangle := ⟨(2887/12800),(29/128),(123/200),(247/400)⟩
  data := momentData0000
  roots := ![-128618395850050627951,-917713389996198244,1936991154336370138,351879630938445150009,10712207119915765292]
  phase_lower := by decide +kernel
  phase_upper := by decide +kernel
  accepted := by decide +kernel

def leaf0084 : Leaf 80 where
  rectangle := ⟨(5761/25600),(2887/12800),(247/400),(31/50)⟩
  data := momentData0000
  roots := ![-153328860847944989501,-1202350028424788938,1967315367422286039,351879551965856077488,10712207108859025252]
  phase_lower := by decide +kernel
  phase_upper := by decide +kernel
  accepted := by decide +kernel

def leaf0085 : Leaf 80 where
  rectangle := ⟨(1437/6400),(5761/25600),(99/160),(31/50)⟩
  data := momentData0000
  roots := ![-179819952623978701387,-1341829515911834227,1982827955590052882,351879513009822056564,10712207103989671829]
  phase_lower := by decide +kernel
  phase_upper := by decide +kernel
  accepted := by decide +kernel

def leaf0086 : Leaf 80 where
  rectangle := ⟨(1437/6400),(5761/25600),(247/400),(99/160)⟩
  data := momentData0000
  roots := ![-172312708649618625807,-1251226641616838846,1980967293227984116,351879513009822056564,10712207103989671829]
  phase_lower := by decide +kernel
  phase_upper := by decide +kernel
  accepted := by decide +kernel

def leaf0087 : Leaf 80 where
  rectangle := ⟨(1437/6400),(2887/12800),(123/200),(247/400)⟩
  data := momentData0000
  roots := ![-133625946905148306153,-952147611134707702,1991471115510652282,351879551966719494452,10712207109985430714]
  phase_lower := by decide +kernel
  phase_upper := by decide +kernel
  accepted := by decide +kernel

def leaf0088 : Leaf 80 where
  rectangle := ⟨(1437/6400),(29/128),(61/100),(123/200)⟩
  data := momentData0000
  roots := ![-55105761012792478264,-367009884988913170,2012165490774914787,351879630940179813335,10712207122181385254]
  phase_lower := by decide +kernel
  phase_upper := by decide +kernel
  accepted := by decide +kernel

def leaf0089 : Leaf 80 where
  rectangle := ⟨(1147/5120),(1437/6400),(99/160),(31/50)⟩
  data := momentData0000
  roots := ![-182366084491729858487,-1363014194642550288,2009693017044795074,351879474403831711124,10712207099174827355]
  phase_lower := by decide +kernel
  phase_upper := by decide +kernel
  accepted := by decide +kernel

def leaf0090 : Leaf 80 where
  rectangle := ⟨(1147/5120),(1437/6400),(247/400),(99/160)⟩
  data := momentData0000
  roots := ![-174830736134727512911,-1271066849418390140,2007806523467500979,351879474403831711124,10712207099174827355]
  phase_lower := by decide +kernel
  phase_upper := by decide +kernel
  accepted := by decide +kernel

def leaf0091 : Leaf 80 where
  rectangle := ⟨(2861/12800),(1147/5120),(99/160),(31/50)⟩
  data := momentData0000
  roots := ![-184906486805835507365,-1384103982550862437,2036375994594910954,351879436145520693917,10712207094414096837]
  phase_lower := by decide +kernel
  phase_upper := by decide +kernel
  accepted := by decide +kernel

def leaf0092 : Leaf 80 where
  rectangle := ⟨(2861/12800),(1147/5120),(247/400),(99/160)⟩
  data := momentData0000
  roots := ![-177343097616458467358,-1290818234848414801,2034463844559682472,351879436145520693917,10712207094414096837]
  phase_lower := by decide +kernel
  phase_upper := by decide +kernel
  accepted := by decide +kernel

def leaf0093 : Leaf 80 where
  rectangle := ⟨(2861/12800),(1437/6400),(123/200),(247/400)⟩
  data := momentData0000
  roots := ![-138611178995077529570,-986278861592069470,2045216681174971301,351879474404679628458,10712207100276066160]
  phase_lower := by decide +kernel
  phase_upper := by decide +kernel
  accepted := by decide +kernel

def leaf0094 : Leaf 80 where
  rectangle := ⟨(5709/25600),(2861/12800),(99/160),(31/50)⟩
  data := momentData0000
  roots := ![-187441159566295648022,-1405099092616630195,2062877712847681800,351879398232535338706,10712207089707085283]
  phase_lower := by decide +kernel
  phase_upper := by decide +kernel
  accepted := by decide +kernel

def leaf0095 : Leaf 80 where
  rectangle := ⟨(5709/25600),(2861/12800),(247/400),(99/160)⟩
  data := momentData0000
  roots := ![-179849793094811489149,-1310480997160381760,2060940080321829483,351879398232535338706,10712207089707085283]
  phase_lower := by decide +kernel
  phase_upper := by decide +kernel
  accepted := by decide +kernel

def leaf0096 : Leaf 80 where
  rectangle := ⟨(89/400),(5709/25600),(99/160),(31/50)⟩
  data := momentData0000
  roots := ![-189970102773110280457,-1425999737819713080,2089198994538939198,351879360662532610482,10712207085053115564]
  phase_lower := by decide +kernel
  phase_upper := by decide +kernel
  accepted := by decide +kernel

def leaf0097 : Leaf 80 where
  rectangle := ⟨(89/400),(5709/25600),(247/400),(99/160)⟩
  data := momentData0000
  roots := ![-182350822569786578284,-1330055335607759952,2087236052701582800,351879360662532610482,10712207085053115564]
  phase_lower := by decide +kernel
  phase_upper := by decide +kernel
  accepted := by decide +kernel

def leaf0098 : Leaf 80 where
  rectangle := ⟨(89/400),(2861/12800),(123/200),(247/400)⟩
  data := momentData0000
  roots := ![-143574092119838298203,-1020108479511639877,2098234480988923816,351879398233367967690,10712207090783552423]
  phase_lower := by decide +kernel
  phase_upper := by decide +kernel
  accepted := by decide +kernel

def leaf0099 : Leaf 80 where
  rectangle := ⟨(89/400),(1437/6400),(61/100),(123/200)⟩
  data := momentData0000
  roots := ![-64870388994078225144,-412762634923707330,2119892382964218476,351879474406352506280,10712207102441301630]
  phase_lower := by decide +kernel
  phase_upper := by decide +kernel
  accepted := by decide +kernel

def leaf0100 : Leaf 80 where
  rectangle := ⟨(1437/6400),(29/128),(3/5),(121/200)⟩
  data := momentData0000
  roots := ![30134234323524155198,3299735555578652465,1990746934264047658,351879630940179813335,10712207122181385254]
  phase_lower := by decide +kernel
  phase_upper := by decide +kernel
  accepted := by decide +kernel

def leaf0101 : Leaf 80 where
  rectangle := ⟨(1437/6400),(29/128),(121/200),(61/100)⟩
  data := momentData0000
  roots := ![-21424317199971542380,-14405467070942568,2002317308598823389,351879630940179813335,10712207122181385254]
  phase_lower := by decide +kernel
  phase_upper := by decide +kernel
  accepted := by decide +kernel

def leaf0102 : Leaf 80 where
  rectangle := ⟨(89/400),(1437/6400),(121/200),(61/100)⟩
  data := momentData0000
  roots := ![-30731975580488349479,-38147585217583199,2109486558982078160,351879474406352506280,10712207102441301630]
  phase_lower := by decide +kernel
  phase_upper := by decide +kernel
  accepted := by decide +kernel

def leaf0103 : Leaf 80 where
  rectangle := ⟨(89/400),(1437/6400),(3/5),(121/200)⟩
  data := momentData0000
  roots := ![11261315983667837767,3284038248367200566,2097266245177528071,351879474406352506280,10712207102441301630]
  phase_lower := by decide +kernel
  phase_upper := by decide +kernel
  accepted := by decide +kernel

def leaf0104 : Leaf 80 where
  rectangle := ⟨(5683/25600),(89/400),(99/160),(31/50)⟩
  data := momentData0000
  roots := ![-192493316426279404671,-1446806131139970612,2115340660533065040,351879323433180110641,10712207080451905542]
  phase_lower := by decide +kernel
  phase_upper := by decide +kernel
  accepted := by decide +kernel

def leaf0105 : Leaf 80 where
  rectangle := ⟨(5683/25600),(89/400),(247/400),(99/160)⟩
  data := momentData0000
  roots := ![-184846186041383734763,-1349541449444018308,2113352581776923093,351879323433180110641,10712207080451905542]
  phase_lower := by decide +kernel
  phase_upper := by decide +kernel
  accepted := by decide +kernel

def leaf0106 : Leaf 80 where
  rectangle := ⟨(567/2560),(5683/25600),(99/160),(31/50)⟩
  data := momentData0000
  roots := ![-195010800525803020663,-1467518485557262313,2141303529822991528,351879286542156030639,10712207075902834514]
  phase_lower := by decide +kernel
  phase_upper := by decide +kernel
  accepted := by decide +kernel

def leaf0107 : Leaf 80 where
  rectangle := ⟨(567/2560),(5683/25600),(247/400),(99/160)⟩
  data := momentData0000
  roots := ![-187335883509602958586,-1368939537922625760,2139290485756170925,351879286542156030639,10712207075902834514]
  phase_lower := by decide +kernel
  phase_upper := by decide +kernel
  accepted := by decide +kernel

def leaf0108 : Leaf 80 where
  rectangle := ⟨(567/2560),(89/400),(123/200),(247/400)⟩
  data := momentData0000
  roots := ![-148514686279430612051,-1053637803036775251,2150531114551994093,351879323433997659121,10712207081504052436]
  phase_lower := by decide +kernel
  phase_upper := by decide +kernel
  accepted := by decide +kernel

def leaf0109 : Leaf 80 where
  rectangle := ⟨(5657/25600),(567/2560),(99/160),(31/50)⟩
  data := momentData0000
  roots := ![-197522555071681128434,-1488137014051447701,2167088419530201177,351879249987149139987,10712207071405451061]
  phase_lower := by decide +kernel
  phase_upper := by decide +kernel
  accepted := by decide +kernel

def leaf0110 : Leaf 80 where
  rectangle := ⟨(5657/25600),(567/2560),(247/400),(99/160)⟩
  data := momentData0000
  roots := ![-189819914974444249752,-1388249800297051243,2165050580977986747,351879249987149139987,10712207071405451061]
  phase_lower := by decide +kernel
  phase_upper := by decide +kernel
  accepted := by decide +kernel

def leaf0111 : Leaf 80 where
  rectangle := ⟨(1411/6400),(5657/25600),(99/160),(31/50)⟩
  data := momentData0000
  roots := ![-200028580063913727984,-1508661929602386296,2192696144904726802,351879213765858757083,10712207066959360190]
  phase_lower := by decide +kernel
  phase_upper := by decide +kernel
  accepted := by decide +kernel

def leaf0112 : Leaf 80 where
  rectangle := ⟨(1411/6400),(5657/25600),(247/400),(99/160)⟩
  data := momentData0000
  roots := ![-192298280435907608262,-1407472435820763688,2190633681911370901,351879213765858757083,10712207066959360190]
  phase_lower := by decide +kernel
  phase_upper := by decide +kernel
  accepted := by decide +kernel

def leaf0113 : Leaf 80 where
  rectangle := ⟨(1411/6400),(567/2560),(123/200),(247/400)⟩
  data := momentData0000
  roots := ![-153432961473854471115,-1086868170310831917,2202113151403554046,351879249987951812373,10712207072433729130]
  phase_lower := by decide +kernel
  phase_upper := by decide +kernel
  accepted := by decide +kernel

def leaf0114 : Leaf 80 where
  rectangle := ⟨(1411/6400),(89/400),(61/100),(123/200)⟩
  data := momentData0000
  roots := ![-74548518600919033121,-457740987219947602,2224708116021998512,351879323435610415921,10712207083572458345]
  phase_lower := by decide +kernel
  phase_upper := by decide +kernel
  accepted := by decide +kernel

def leaf0115 : Leaf 80 where
  rectangle := ⟨(451/2048),(1411/6400),(99/160),(31/50)⟩
  data := momentData0000
  roots := ![-204679189143480148836,-1562949454343544635,2205063413615236366,351879177875597987498,10712207062057165952]
  phase_lower := by decide +kernel
  phase_upper := by decide +kernel
  accepted := by decide +kernel

def leaf0116 : Leaf 80 where
  rectangle := ⟨(5631/25600),(451/2048),(991/1600),(31/50)⟩
  data := momentData0000
  roots := ![-217911228051088895233,-1641126626470724178,2211222701480154888,351879160054239879566,10712207059881265679]
  phase_lower := by decide +kernel
  phase_upper := by decide +kernel
  accepted := by decide +kernel

def leaf0117 : Leaf 80 where
  rectangle := ⟨(5631/25600),(451/2048),(99/160),(991/1600)⟩
  data := momentData0000
  roots := ![-214070031168943347393,-1589675630737351897,2210196201618173609,351879160054239879566,10712207059881265679]
  phase_lower := by decide +kernel
  phase_upper := by decide +kernel
  accepted := by decide +kernel

def leaf0118 : Leaf 80 where
  rectangle := ⟨(5631/25600),(1411/6400),(247/400),(99/160)⟩
  data := momentData0000
  roots := ![-194770979893993034116,-1426607643747232027,2216040601155663617,351879177875994726903,10712207062563941200]
  phase_lower := by decide +kernel
  phase_upper := by decide +kernel
  accepted := by decide +kernel

def leaf0119 : Leaf 80 where
  rectangle := ⟨(11249/51200),(5631/25600),(991/1600),(31/50)⟩
  data := momentData0000
  roots := ![-219157739377381287436,-1651631453732826846,2223836522147225507,351879142314884302736,10712207057717892308]
  phase_lower := by decide +kernel
  phase_upper := by decide +kernel
  accepted := by decide +kernel

def leaf0120 : Leaf 80 where
  rectangle := ⟨(11249/51200),(5631/25600),(99/160),(991/1600)⟩
  data := momentData0000
  roots := ![-215309667604775904519,-1599858816915733531,2222804080342568168,351879142314884302736,10712207057717892308]
  phase_lower := by decide +kernel
  phase_upper := by decide +kernel
  accepted := by decide +kernel

def leaf0121 : Leaf 80 where
  rectangle := ⟨(2809/12800),(11249/51200),(991/1600),(31/50)⟩
  data := momentData0000
  roots := ![-220402815518626889722,-1662112146762703376,2236406685270272892,351879124657247938312,10712207055566989411]
  phase_lower := by decide +kernel
  phase_upper := by decide +kernel
  accepted := by decide +kernel

def leaf0122 : Leaf 80 where
  rectangle := ⟨(2809/12800),(11249/51200),(99/160),(991/1600)⟩
  data := momentData0000
  roots := ![-216547876790651403845,-1610018610607371973,2235368322068939768,351879124657247938312,10712207055566989411]
  phase_lower := by decide +kernel
  phase_upper := by decide +kernel
  accepted := by decide +kernel

def leaf0123 : Leaf 80 where
  rectangle := ⟨(2809/12800),(5631/25600),(247/400),(99/160)⟩
  data := momentData0000
  roots := ![-197238013348700527314,-1445655623329925194,2241272149440545013,351879142315277393545,10712207058218855525]
  phase_lower := by decide +kernel
  phase_upper := by decide +kernel
  accepted := by decide +kernel

def leaf0124 : Leaf 80 where
  rectangle := ⟨(2809/12800),(1411/6400),(123/200),(247/400)⟩
  data := momentData0000
  roots := ![-158328917703109875396,-1119800919477166205,2252987131022863242,351879177876782725888,10712207063568745436]
  phase_lower := by decide +kernel
  phase_upper := by decide +kernel
  accepted := by decide +kernel

def leaf0125 : Leaf 80 where
  rectangle := ⟨(11223/51200),(2809/12800),(991/1600),(31/50)⟩
  data := momentData0000
  roots := ![-221646456474825702090,-1672568733315244995,2248933291700770329,351879107081048116816,10712207053428444132]
  phase_lower := by decide +kernel
  phase_upper := by decide +kernel
  accepted := by decide +kernel

def leaf0126 : Leaf 80 where
  rectangle := ⟨(11223/51200),(2809/12800),(99/160),(991/1600)⟩
  data := momentData0000
  roots := ![-217784658726569845369,-1620155038710890695,2247889027601344481,351879107081048116816,10712207053428444132]
  phase_lower := by decide +kernel
  phase_upper := by decide +kernel
  accepted := by decide +kernel

def leaf0127 : Leaf 80 where
  rectangle := ⟨(1121/5120),(11223/51200),(991/1600),(31/50)⟩
  data := momentData0000
  roots := ![-222888662245977724540,-1683001241145342929,2261416442173569956,351879089586002824865,10712207051302256473]
  phase_lower := by decide +kernel
  phase_upper := by decide +kernel
  accepted := by decide +kernel

end Erdos513.Certificates.ArithmeticA8Data
