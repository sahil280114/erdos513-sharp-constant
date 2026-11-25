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

def leaf0128 : Leaf 80 where
  rectangle := ⟨(1121/5120),(11223/51200),(99/160),(991/1600)⟩
  data := momentData0000
  roots := ![-219020013412531229094,-1630268128124913172,2260366297627272006,351879089586002824865,10712207051302256473]
  phase_lower := by decide +kernel
  phase_upper := by decide +kernel
  accepted := by decide +kernel

def leaf0129 : Leaf 80 where
  rectangle := ⟨(1121/5120),(2809/12800),(247/400),(99/160)⟩
  data := momentData0000
  roots := ![-199699380800030087855,-1464616573822312121,2266329135626035100,351879107081437581359,10712207053923651746]
  phase_lower := by decide +kernel
  phase_upper := by decide +kernel
  accepted := by decide +kernel

def leaf0130 : Leaf 80 where
  rectangle := ⟨(11197/51200),(1121/5120),(991/1600),(31/50)⟩
  data := momentData0000
  roots := ![-224129432832082957073,-1693409698007888404,2273856237306902750,351879072171830703447,10712207049188370004]
  phase_lower := by decide +kernel
  phase_upper := by decide +kernel
  accepted := by decide +kernel

def leaf0131 : Leaf 80 where
  rectangle := ⟨(11197/51200),(1121/5120),(99/160),(991/1600)⟩
  data := momentData0000
  roots := ![-220253940848535555019,-1640357905748062876,2272800232717645661,351879072171830703447,10712207049188370004]
  phase_lower := by decide +kernel
  phase_upper := by decide +kernel
  accepted := by decide +kernel

def leaf0132 : Leaf 80 where
  rectangle := ⟨(699/3200),(11197/51200),(991/1600),(31/50)⟩
  data := momentData0000
  roots := ![-225368768233141399688,-1703794131657772646,2286252777602378535,351879054838251039340,10712207047086615445]
  phase_lower := by decide +kernel
  phase_upper := by decide +kernel
  accepted := by decide +kernel

def leaf0133 : Leaf 80 where
  rectangle := ⟨(699/3200),(11197/51200),(99/160),(991/1600)⟩
  data := momentData0000
  roots := ![-221486441034582823145,-1650424398478963282,2285190933326822398,351879054838251039340,10712207047086615445]
  phase_lower := by decide +kernel
  phase_upper := by decide +kernel
  accepted := by decide +kernel

def leaf0134 : Leaf 80 where
  rectangle := ⟨(699/3200),(1121/5120),(247/400),(99/160)⟩
  data := momentData0000
  roots := ![-202155082247981715742,-1483490694477861740,2291212366702493776,351879072172216570925,10712207049677822015]
  phase_lower := by decide +kernel
  phase_upper := by decide +kernel
  accepted := by decide +kernel

def leaf0135 : Leaf 80 where
  rectangle := ⟨(699/3200),(2809/12800),(123/200),(247/400)⟩
  data := momentData0000
  roots := ![-163202554967196824893,-1152437388679134441,2303159562829068888,351879107082211113071,10712207054905489996]
  phase_lower := by decide +kernel
  phase_upper := by decide +kernel
  accepted := by decide +kernel

def leaf0136 : Leaf 80 where
  rectangle := ⟨(2809/12800),(1411/6400),(61/100),(123/200)⟩
  data := momentData0000
  roots := ![-92762232803523099290,-637933812811050279,2274423283985330805,351879177876782725888,10712207063568745436]
  phase_lower := by decide +kernel
  phase_upper := by decide +kernel
  accepted := by decide +kernel

def leaf0137 : Leaf 80 where
  rectangle := ⟨(699/3200),(2809/12800),(49/80),(123/200)⟩
  data := momentData0000
  roots := ![-146755057917345319130,-940774573388218495,2298208459299481207,351879107082211113071,10712207054905489996]
  phase_lower := by decide +kernel
  phase_upper := by decide +kernel
  accepted := by decide +kernel

def leaf0138 : Leaf 80 where
  rectangle := ⟨(699/3200),(2809/12800),(61/100),(49/80)⟩
  data := momentData0000
  roots := ![-129841146323882935253,-728514483081540723,2292765668329340771,351879107082211113071,10712207054905489996]
  phase_lower := by decide +kernel
  phase_upper := by decide +kernel
  accepted := by decide +kernel

def leaf0139 : Leaf 80 where
  rectangle := ⟨(1411/6400),(89/400),(121/200),(61/100)⟩
  data := momentData0000
  roots := ![-39957265750960080845,-61510117425247380,2213759637870122028,351879323435610415921,10712207083572458345]
  phase_lower := by decide +kernel
  phase_upper := by decide +kernel
  accepted := by decide +kernel

def leaf0140 : Leaf 80 where
  rectangle := ⟨(1411/6400),(89/400),(3/5),(121/200)⟩
  data := momentData0000
  roots := ![-3489736408891182540,3268173349948069836,2200906866188438936,351879323435610415921,10712207083572458345]
  phase_lower := by decide +kernel
  phase_upper := by decide +kernel
  accepted := by decide +kernel

def leaf0141 : Leaf 80 where
  rectangle := ⟨(699/3200),(1411/6400),(121/200),(61/100)⟩
  data := momentData0000
  roots := ![-49100187711386736479,-84496072763738291,2315189199177318784,351879177878336996948,10712207065543820287]
  phase_lower := by decide +kernel
  phase_upper := by decide +kernel
  accepted := by decide +kernel

def leaf0142 : Leaf 80 where
  rectangle := ⟨(699/3200),(1411/6400),(3/5),(121/200)⟩
  data := momentData0000
  roots := ![-12180012489554496732,3252146513265023779,2301721134886628958,351879177878336996948,10712207065543820287]
  phase_lower := by decide +kernel
  phase_upper := by decide +kernel
  accepted := by decide +kernel

def leaf0143 : Leaf 80 where
  rectangle := ⟨(11171/51200),(699/3200),(991/1600),(31/50)⟩
  data := momentData0000
  roots := ![-226606668449153052384,-1714154569849886881,2298606163444985986,351879037584983771979,10712207044997049223]
  phase_lower := by decide +kernel
  phase_upper := by decide +kernel
  accepted := by decide +kernel

def leaf0144 : Leaf 80 where
  rectangle := ⟨(11171/51200),(699/3200),(99/160),(991/1600)⟩
  data := momentData0000
  roots := ![-222717513970673033469,-1660467633216237863,2297538499792592788,351879037584983771979,10712207044997049223]
  phase_lower := by decide +kernel
  phase_upper := by decide +kernel
  accepted := by decide +kernel

def leaf0145 : Leaf 80 where
  rectangle := ⟨(5579/25600),(11171/51200),(991/1600),(31/50)⟩
  data := momentData0000
  roots := ![-227843133480117915164,-1724491040339122335,2310916495103092621,351879020411749490024,10712207042919614909]
  phase_lower := by decide +kernel
  phase_upper := by decide +kernel
  accepted := by decide +kernel

def leaf0146 : Leaf 80 where
  rectangle := ⟨(5579/25600),(11171/51200),(99/160),(991/1600)⟩
  data := momentData0000
  roots := ![-223947159656806185993,-1670487636858510092,2309843032336181031,351879020411749490024,10712207042919614909]
  phase_lower := by decide +kernel
  phase_upper := by decide +kernel
  accepted := by decide +kernel

def leaf0147 : Leaf 80 where
  rectangle := ⟨(5579/25600),(699/3200),(247/400),(99/160)⟩
  data := momentData0000
  roots := ![-204605117692555410970,-1502278184550042984,2315922647790620831,351879037585366064723,10712207045480858485]
  phase_lower := by decide +kernel
  phase_upper := by decide +kernel
  accepted := by decide +kernel

def leaf0148 : Leaf 80 where
  rectangle := ⟨(2229/10240),(5579/25600),(991/1600),(31/50)⟩
  data := momentData0001
  roots := ![29943296431441453478,559363243139383714,12103650000797265,368619258411198298655,11459704731144489096]
  phase_lower := by decide +kernel
  phase_upper := by decide +kernel
  accepted := by decide +kernel

def leaf0149 : Leaf 80 where
  rectangle := ⟨(2229/10240),(5579/25600),(99/160),(991/1600)⟩
  data := momentData0000
  roots := ![-225175378092982280717,-1680484436304403444,2322104631062244948,351879003318269433075,10712207040854256077]
  phase_lower := by decide +kernel
  phase_upper := by decide +kernel
  accepted := by decide +kernel

def leaf0150 : Leaf 80 where
  rectangle := ⟨(2783/12800),(2229/10240),(99/160),(31/50)⟩
  data := momentData0001
  roots := ![45597406820031281498,-33945582902213677,6500793461449695,368619253721127979083,11459704745709413990]
  phase_lower := by decide +kernel
  phase_upper := by decide +kernel
  accepted := by decide +kernel

def leaf0151 : Leaf 80 where
  rectangle := ⟨(2783/12800),(5579/25600),(247/400),(99/160)⟩
  data := momentData0000
  roots := ![-207049487133751173543,-1520979243292324787,2340460782141455941,351879003318648178569,10712207041332479018]
  phase_lower := by decide +kernel
  phase_upper := by decide +kernel
  accepted := by decide +kernel

def leaf0152 : Leaf 80 where
  rectangle := ⟨(2783/12800),(699/3200),(123/200),(247/400)⟩
  data := momentData0001
  roots := ![161684716921983222603,3142688306201093567,35653095046395319,368619270470174877892,11459704745709941458]
  phase_lower := by decide +kernel
  phase_upper := by decide +kernel
  accepted := by decide +kernel

def leaf0153 : Leaf 80 where
  rectangle := ⟨(277/1280),(2783/12800),(123/200),(31/50)⟩
  data := momentData0001
  roots := ![200842923068397862164,-96796463300791872,57640120032830483,368619251617533770155,11459704803125533596]
  phase_lower := by decide +kernel
  phase_upper := by decide +kernel
  accepted := by decide +kernel

def leaf0154 : Leaf 80 where
  rectangle := ⟨(277/1280),(699/3200),(61/100),(123/200)⟩
  data := momentData0001
  roots := ![310881364473326954403,3310272315479921138,64440477708205916,368619273897739748785,11459704803126219304]
  phase_lower := by decide +kernel
  phase_upper := by decide +kernel
  accepted := by decide +kernel

def leaf0155 : Leaf 80 where
  rectangle := ⟨(343/1600),(277/1280),(123/200),(31/50)⟩
  data := momentData0001
  roots := ![185872740068598818565,-360028299052281136,155571268385994439,368619236414561413787,11459704913987466598]
  phase_lower := by decide +kernel
  phase_upper := by decide +kernel
  accepted := by decide +kernel

def leaf0156 : Leaf 80 where
  rectangle := ⟨(343/1600),(277/1280),(61/100),(123/200)⟩
  data := momentData0001
  roots := ![247208685980281772002,-347994010094688174,156232049599936013,368619236414561413787,11459704913987466598]
  phase_lower := by decide +kernel
  phase_upper := by decide +kernel
  accepted := by decide +kernel

def leaf0157 : Leaf 80 where
  rectangle := ⟨(343/1600),(699/3200),(3/5),(61/100)⟩
  data := momentData0001
  roots := ![620108840492896251168,3589554912541333158,174617774800101631,368619280562531507866,11459704913988785269]
  phase_lower := by decide +kernel
  phase_upper := by decide +kernel
  accepted := by decide +kernel

def leaf0158 : Leaf 80 where
  rectangle := ⟨(1359/6400),(343/1600),(123/200),(31/50)⟩
  data := momentData0001
  roots := ![121661842218307061194,-886687504125934794,246120779085514333,368619200310319751577,11459705019719138071]
  phase_lower := by decide +kernel
  phase_upper := by decide +kernel
  accepted := by decide +kernel

def leaf0159 : Leaf 80 where
  rectangle := ⟨(1359/6400),(343/1600),(61/100),(123/200)⟩
  data := momentData0001
  roots := ![184127781256325798346,-856544195062962042,246736143831714690,368619200310319751577,11459705019719138071]
  phase_lower := by decide +kernel
  phase_upper := by decide +kernel
  accepted := by decide +kernel

def leaf0160 : Leaf 80 where
  rectangle := ⟨(673/3200),(1359/6400),(123/200),(31/50)⟩
  data := momentData0001
  roots := ![58053407062389417862,-1403461591007723906,334188750344910145,368619165546613162455,11459705120512810284]
  phase_lower := by decide +kernel
  phase_upper := by decide +kernel
  accepted := by decide +kernel

def leaf0161 : Leaf 80 where
  rectangle := ⟨(673/3200),(1359/6400),(61/100),(123/200)⟩
  data := momentData0001
  roots := ![121638650301459033434,-1355549053924291530,334782780424747389,368619165546613162455,11459705120512810284]
  phase_lower := by decide +kernel
  phase_upper := by decide +kernel
  accepted := by decide +kernel

def leaf0162 : Leaf 80 where
  rectangle := ⟨(673/3200),(343/1600),(3/5),(61/100)⟩
  data := momentData0001
  roots := ![496777310231165568772,-774939806449959642,356805728107040650,368619206486350557950,11459705120514023461]
  phase_lower := by decide +kernel
  phase_upper := by decide +kernel
  accepted := by decide +kernel

def leaf0163 : Leaf 80 where
  rectangle := ⟨(1333/6400),(673/3200),(123/200),(31/50)⟩
  data := momentData0001
  roots := ![-2321515030853489733,-1910444210491560287,419768152234417793,368619132085759792636,11459705216554837853]
  phase_lower := by decide +kernel
  phase_upper := by decide +kernel
  accepted := by decide +kernel

def leaf0164 : Leaf 80 where
  rectangle := ⟨(1333/6400),(673/3200),(61/100),(123/200)⟩
  data := momentData0001
  roots := ![59741293115681477265,-1845099019322266343,420349443167018843,368619132085759792636,11459705216554837853]
  phase_lower := by decide +kernel
  phase_upper := by decide +kernel
  accepted := by decide +kernel

def leaf0165 : Leaf 80 where
  rectangle := ⟨(33/160),(1333/6400),(123/200),(31/50)⟩
  data := momentData0001
  roots := ![-31573160234214153132,-2407729013371355753,502891088964316697,368619099890790725835,11459705308026142460]
  phase_lower := by decide +kernel
  phase_upper := by decide +kernel
  accepted := by decide +kernel

def leaf0166 : Leaf 80 where
  rectangle := ⟨(33/160),(1333/6400),(61/100),(123/200)⟩
  data := momentData0001
  roots := ![-733261078596970386,-2325284523900476189,503463645171523625,368619099890790725835,11459705308026142460]
  phase_lower := by decide +kernel
  phase_upper := by decide +kernel
  accepted := by decide +kernel

def leaf0167 : Leaf 80 where
  rectangle := ⟨(33/160),(673/3200),(3/5),(61/100)⟩
  data := momentData0001
  roots := ![375736085683645676366,-1676500755149180475,530875128537698013,368619137800418103453,11459705308027197396]
  phase_lower := by decide +kernel
  phase_upper := by decide +kernel
  accepted := by decide +kernel

def leaf0168 : Leaf 80 where
  rectangle := ⟨(1307/6400),(33/160),(123/200),(31/50)⟩
  data := momentData0001
  roots := ![-60542401049586950574,-2895409650441022118,583599037660881971,368619068925443151818,11459705395102318345]
  phase_lower := by decide +kernel
  phase_upper := by decide +kernel
  accepted := by decide +kernel

def leaf0169 : Leaf 80 where
  rectangle := ⟨(1307/6400),(33/160),(61/100),(123/200)⟩
  data := momentData0001
  roots := ![-29192859350909066640,-2796196000302510772,584165023109241452,368619068925443151818,11459705395102318345]
  phase_lower := by decide +kernel
  phase_upper := by decide +kernel
  accepted := by decide +kernel

def leaf0170 : Leaf 80 where
  rectangle := ⟨(647/3200),(1307/6400),(123/200),(31/50)⟩
  data := momentData0001
  roots := ![-89229237476971882060,-3373579772494471199,661936416274345237,368619039154153566030,11459705477954054287]
  phase_lower := by decide +kernel
  phase_upper := by decide +kernel
  accepted := by decide +kernel

def leaf0171 : Leaf 80 where
  rectangle := ⟨(647/3200),(1307/6400),(61/100),(123/200)⟩
  data := momentData0001
  roots := ![-57375063668960596295,-3257923881171959798,662497115286962162,368619039154153566030,11459705477954054287]
  phase_lower := by decide +kernel
  phase_upper := by decide +kernel
  accepted := by decide +kernel

def leaf0172 : Leaf 80 where
  rectangle := ⟨(647/3200),(33/160),(3/5),(61/100)⟩
  data := momentData0001
  roots := ![256985166850336573955,-2543904078309124522,695131970112479849,368619074205074639010,11459705477955056477]
  phase_lower := by decide +kernel
  phase_upper := by decide +kernel
  accepted := by decide +kernel

def leaf0173 : Leaf 80 where
  rectangle := ⟨(1281/6400),(647/3200),(123/200),(31/50)⟩
  data := momentData0001
  roots := ![-117633669516368947590,-3842333030325614810,737948611766457196,368619010542050949478,11459705556746922614]
  phase_lower := by decide +kernel
  phase_upper := by decide +kernel
  accepted := by decide +kernel

def leaf0174 : Leaf 80 where
  rectangle := ⟨(1281/6400),(647/3200),(61/100),(123/200)⟩
  data := momentData0001
  roots := ![-85279874032751559351,-3710558599152412974,738504836451834794,368619010542050949478,11459705556746922614]
  phase_lower := by decide +kernel
  phase_upper := by decide +kernel
  accepted := by decide +kernel

def leaf0175 : Leaf 80 where
  rectangle := ⟨(317/1600),(1281/6400),(123/200),(31/50)⟩
  data := momentData0001
  roots := ![-145755697167778147164,-4301763074728364767,811681234103631762,368618983054949948536,11459705631641484697]
  phase_lower := by decide +kernel
  phase_upper := by decide +kernel
  accepted := by decide +kernel

def leaf0176 : Leaf 80 where
  rectangle := ⟨(317/1600),(1281/6400),(61/100),(123/200)⟩
  data := momentData0001
  roots := ![-112907290442281955808,-4154190586887460005,812233521306702950,368618983054949948536,11459705631641484697]
  phase_lower := by decide +kernel
  phase_upper := by decide +kernel
  accepted := by decide +kernel

def leaf0177 : Leaf 80 where
  rectangle := ⟨(317/1600),(647/3200),(3/5),(61/100)⟩
  data := momentData0001
  roots := ![140524553731238261537,-3377809417721062974,849834088101282921,368619015411978741888,11459705631642381393]
  phase_lower := by decide +kernel
  phase_upper := by decide +kernel
  accepted := by decide +kernel

def leaf0178 : Leaf 80 where
  rectangle := ⟨(251/1280),(317/1600),(123/200),(31/50)⟩
  data := momentData0001
  roots := ![-173595320431199480781,-4751963556496632885,883179790501663026,368618956659344076002,11459705702793765675]
  phase_lower := by decide +kernel
  phase_upper := by decide +kernel
  accepted := by decide +kernel

def leaf0179 : Leaf 80 where
  rectangle := ⟨(251/1280),(317/1600),(61/100),(123/200)⟩
  data := momentData0001
  roots := ![-140257312897551785666,-4588910277020690597,883728506509567578,368618956659344076002,11459705702793765675]
  phase_lower := by decide +kernel
  phase_upper := by decide +kernel
  accepted := by decide +kernel

def leaf0180 : Leaf 80 where
  rectangle := ⟨(621/3200),(251/1280),(123/200),(31/50)⟩
  data := momentData0001
  roots := ![-201152539306632948442,-5193028126424330980,952489527435708944,368618931322398885855,11459705770354621490]
  phase_lower := by decide +kernel
  phase_upper := by decide +kernel
  accepted := by decide +kernel

def leaf0181 : Leaf 80 where
  rectangle := ⟨(621/3200),(251/1280),(61/100),(123/200)⟩
  data := momentData0001
  roots := ![-167329941398561048924,-5014808102195694457,953034927824393578,368618931322398885855,11459705770354621490]
  phase_lower := by decide +kernel
  phase_upper := by decide +kernel
  accepted := by decide +kernel

def leaf0182 : Leaf 80 where
  rectangle := ⟨(621/3200),(317/1600),(3/5),(61/100)⟩
  data := momentData0001
  roots := ![26354246326350739111,-4178876415176267019,995322704109250431,368618961143888988823,11459705770355465439]
  phase_lower := by decide +kernel
  phase_upper := by decide +kernel
  accepted := by decide +kernel

def leaf0183 : Leaf 80 where
  rectangle := ⟨(1229/6400),(621/3200),(123/200),(31/50)⟩
  data := momentData0001
  roots := ![-228427353794078550146,-5625050435305370868,1019655347586002870,368618907011945157789,11459705834470846574]
  phase_lower := by decide +kernel
  phase_upper := by decide +kernel
  accepted := by decide +kernel

def leaf0184 : Leaf 80 where
  rectangle := ⟨(1229/6400),(621/3200),(61/100),(123/200)⟩
  data := momentData0001
  roots := ![-194125175945309745583,-5431974495056061289,1020197613435781734,368618907011945157789,11459705834470846574]
  phase_lower := by decide +kernel
  phase_upper := by decide +kernel
  accepted := by decide +kernel

def leaf0185 : Leaf 80 where
  rectangle := ⟨(19/100),(1229/6400),(123/200),(31/50)⟩
  data := momentData0001
  roots := ![-255419763893536285894,-6048124133933664362,1084721763291580035,368618883696472101355,11459705895284118913]
  phase_lower := by decide +kernel
  phase_upper := by decide +kernel
  accepted := by decide +kernel

def leaf0186 : Leaf 80 where
  rectangle := ⟨(19/100),(1229/6400),(61/100),(123/200)⟩
  data := momentData0001
  roots := ![-220643016537797875643,-5840499888245380800,1085261024137303245,368618883696472101355,11459705895284118913]
  phase_lower := by decide +kernel
  phase_upper := by decide +kernel
  accepted := by decide +kernel

def leaf0187 : Leaf 80 where
  rectangle := ⟨(19/100),(621/3200),(3/5),(61/100)⟩
  data := momentData0001
  roots := ![-40090197827027809369,-4947764712466007846,1131956191776235550,368618911134445930591,11459705895284857368]
  phase_lower := by decide +kernel
  phase_upper := by decide +kernel
  accepted := by decide +kernel

def leaf0188 : Leaf 80 where
  rectangle := ⟨(499/1600),(8/25),(37/50),(19/25)⟩
  data := momentData0002
  roots := ![7130175294638341483441,-19524831501855450043,1173507594313850952,693747174470679831836,48374792386946389709]
  phase_lower := by decide +kernel
  phase_upper := by decide +kernel
  accepted := by decide +kernel

def leaf0189 : Leaf 80 where
  rectangle := ⟨(1011/3200),(8/25),(73/100),(37/50)⟩
  data := momentData0002
  roots := ![6508577885869200422145,-21112073086662777129,1151668712888864351,693745974595818265571,48374791369047525002]
  phase_lower := by decide +kernel
  phase_upper := by decide +kernel
  accepted := by decide +kernel

def leaf0190 : Leaf 80 where
  rectangle := ⟨(407/1280),(8/25),(29/40),(73/100)⟩
  data := momentData0002
  roots := ![6214778555165806224081,-21874455163162724138,1138822262803050693,693745351064892359186,48374790834970068580]
  phase_lower := by decide +kernel
  phase_upper := by decide +kernel
  accepted := by decide +kernel

def leaf0191 : Leaf 80 where
  rectangle := ⟨(4083/12800),(8/25),(289/400),(29/40)⟩
  data := momentData0002
  roots := ![6072294804369690398271,-22247128949391011454,1131902716759471584,693745033267280257525,48374790561458771279]
  phase_lower := by decide +kernel
  phase_upper := by decide +kernel
  accepted := by decide +kernel

end Erdos513.Certificates.ArithmeticA8Data
