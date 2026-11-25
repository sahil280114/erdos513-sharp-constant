import Erdos513.Certificates.ArithmeticA8Moments08
import Erdos513.Certificates.ArithmeticA8Moments09
import Erdos513.Certificates.ArithmeticA8Moments10
import Erdos513.Certificates.ArithmeticA8Moments11
import Erdos513.Certificates.ArithmeticA8Moments12
import Erdos513.Certificates.ArithmeticA8Moments13

/- Original A8 rows, Howe--Huffman--Kohlmeyer--Kruer, Hexagon 2611.00583v1.
AI-assisted certificate generation. Every proof field is kernel checked;
the external arithmetic only proposes witnesses. -/
set_option maxHeartbeats 0
set_option maxRecDepth 300000
set_option Elab.async false

namespace Erdos513.Certificates.ArithmeticA8Data
open ArithmeticA6Certificate ArithmeticRows EndpointInterval
open ArithmeticGroupedMoments

def leaf1280 : Leaf 80 where
  rectangle := ⟨(31/100),(397/1280),(8561/12800),(4283/6400)⟩
  data := momentData0079
  roots := ![36149291332061861401,2547442901923678617,595028541080998363618,23045816383377508254,12188651956759465726]
  phase_lower := by decide +kernel
  phase_upper := by decide +kernel
  accepted := by decide +kernel

def leaf1281 : Leaf 80 where
  rectangle := ⟨(31/100),(397/1280),(2139/3200),(8561/12800)⟩
  data := momentData0079
  roots := ![34212943744912369047,2548629782860110201,595029962339065742628,23045816383377508254,12188651956759465726]
  phase_lower := by decide +kernel
  phase_upper := by decide +kernel
  accepted := by decide +kernel

def leaf1282 : Leaf 80 where
  rectangle := ⟨(1987/6400),(497/1600),(8551/12800),(2139/3200)⟩
  data := momentData0074
  roots := ![30525518168779344827,1061548383430470520,1275377537982155205296,7864565068065531918,9530830478979876161]
  phase_lower := by decide +kernel
  phase_upper := by decide +kernel
  accepted := by decide +kernel

def leaf1283 : Leaf 80 where
  rectangle := ⟨(1987/6400),(497/1600),(4273/6400),(8551/12800)⟩
  data := momentData0074
  roots := ![36336761019101079338,1062333379929448878,1275380640670240102343,7864565068065531918,9530830478979876161]
  phase_lower := by decide +kernel
  phase_upper := by decide +kernel
  accepted := by decide +kernel

def leaf1284 : Leaf 80 where
  rectangle := ⟨(993/3200),(1987/6400),(8551/12800),(2139/3200)⟩
  data := momentData0074
  roots := ![28721934589394849311,1761114996185560624,1275363194856259561863,7864584243728195971,9530830400824684995]
  phase_lower := by decide +kernel
  phase_upper := by decide +kernel
  accepted := by decide +kernel

def leaf1285 : Leaf 80 where
  rectangle := ⟨(993/3200),(1987/6400),(4273/6400),(8551/12800)⟩
  data := momentData0074
  roots := ![33612974110779396438,1762348398458133015,1275366297432710241529,7864584243728195971,9530830400824684995]
  phase_lower := by decide +kernel
  phase_upper := by decide +kernel
  accepted := by decide +kernel

def leaf1286 : Leaf 80 where
  rectangle := ⟨(1987/6400),(497/1600),(8541/12800),(4273/6400)⟩
  data := momentData0086
  roots := ![25324093915893894597,414306933874863852,1530169802393518847049,12651601104708838576,6520717123602014374]
  phase_lower := by decide +kernel
  phase_upper := by decide +kernel
  accepted := by decide +kernel

def leaf1287 : Leaf 80 where
  rectangle := ⟨(1987/6400),(497/1600),(1067/1600),(8541/12800)⟩
  data := momentData0086
  roots := ![24297830895746602490,414428024575744725,1530173562323646124238,12651601104708838576,6520717123602014374]
  phase_lower := by decide +kernel
  phase_upper := by decide +kernel
  accepted := by decide +kernel

def leaf1288 : Leaf 80 where
  rectangle := ⟨(993/3200),(1987/6400),(8541/12800),(4273/6400)⟩
  data := momentData0087
  roots := ![24971199709558151571,381458903282918728,1527911213760371954365,12684766376799713175,6530184047338515018]
  phase_lower := by decide +kernel
  phase_upper := by decide +kernel
  accepted := by decide +kernel

def leaf1289 : Leaf 80 where
  rectangle := ⟨(993/3200),(1987/6400),(1067/1600),(8541/12800)⟩
  data := momentData0087
  roots := ![23957775479321581396,381605282490418145,1527914968172454842531,12684766376799713175,6530184047338515018]
  phase_lower := by decide +kernel
  phase_upper := by decide +kernel
  accepted := by decide +kernel

def leaf1290 : Leaf 80 where
  rectangle := ⟨(397/1280),(993/3200),(8551/12800),(2139/3200)⟩
  data := momentData0088
  roots := ![22024518667580593362,267480750658658110,1515489554251696237982,7692394030393918986,6685055592604590630]
  phase_lower := by decide +kernel
  phase_upper := by decide +kernel
  accepted := by decide +kernel

def leaf1291 : Leaf 80 where
  rectangle := ⟨(397/1280),(993/3200),(4273/6400),(8551/12800)⟩
  data := momentData0088
  roots := ![25296982962555904537,266260279407427642,1515493280015487277536,7692394030393918986,6685055592604590630]
  phase_lower := by decide +kernel
  phase_upper := by decide +kernel
  accepted := by decide +kernel

def leaf1292 : Leaf 80 where
  rectangle := ⟨(31/100),(397/1280),(8551/12800),(2139/3200)⟩
  data := momentData0089
  roots := ![25190673708378117791,442966218714102389,1515400610988008805699,7988391517834517796,6686794312008201717]
  phase_lower := by decide +kernel
  phase_upper := by decide +kernel
  accepted := by decide +kernel

def leaf1293 : Leaf 80 where
  rectangle := ⟨(31/100),(397/1280),(4273/6400),(8551/12800)⟩
  data := momentData0089
  roots := ![24583580182155556892,442727748775889729,1515404336531766987702,7988391517834517796,6686794312008201717]
  phase_lower := by decide +kernel
  phase_upper := by decide +kernel
  accepted := by decide +kernel

def leaf1294 : Leaf 80 where
  rectangle := ⟨(397/1280),(993/3200),(8541/12800),(4273/6400)⟩
  data := momentData0091
  roots := ![25160185605881535154,427491024970747936,1525584340829986838211,12713872031586931432,6539919554714157198]
  phase_lower := by decide +kernel
  phase_upper := by decide +kernel
  accepted := by decide +kernel

def leaf1295 : Leaf 80 where
  rectangle := ⟨(397/1280),(993/3200),(1067/1600),(8541/12800)⟩
  data := momentData0091
  roots := ![24408336381074423557,427292799787849182,1525588089526434194108,12713872031586931432,6539919554714157198]
  phase_lower := by decide +kernel
  phase_upper := by decide +kernel
  accepted := by decide +kernel

def leaf1296 : Leaf 80 where
  rectangle := ⟨(31/100),(397/1280),(8541/12800),(4273/6400)⟩
  data := momentData0092
  roots := ![24818062530738625077,399368111266826969,1523130195297506629053,12734626974944246671,6550165048181650925]
  phase_lower := by decide +kernel
  phase_upper := by decide +kernel
  accepted := by decide +kernel

def leaf1297 : Leaf 80 where
  rectangle := ⟨(31/100),(397/1280),(1067/1600),(8541/12800)⟩
  data := momentData0092
  roots := ![24106128895595887059,399366453065712493,1523133937913362085021,12734626974944246671,6550165048181650925]
  phase_lower := by decide +kernel
  phase_upper := by decide +kernel
  accepted := by decide +kernel

def leaf1298 : Leaf 80 where
  rectangle := ⟨(199/640),(249/800),(4263/6400),(1067/1600)⟩
  data := momentData0069
  roots := ![51782351520646474912,3025555268994843772,1517117943230933972840,8380475800525316478,6683445319450864959]
  phase_lower := by decide +kernel
  phase_upper := by decide +kernel
  accepted := by decide +kernel

def leaf1299 : Leaf 80 where
  rectangle := ⟨(199/640),(249/800),(2129/3200),(4263/6400)⟩
  data := momentData0069
  roots := ![61484235869105540007,3028848500825624399,1517132485422628184029,8380475800525316478,6683445319450864959]
  phase_lower := by decide +kernel
  phase_upper := by decide +kernel
  accepted := by decide +kernel

def leaf1300 : Leaf 80 where
  rectangle := ⟨(497/1600),(199/640),(4263/6400),(1067/1600)⟩
  data := momentData0093
  roots := ![50827159799441498908,873294716663248929,1507110450613407840446,2917939874007175433,6654695533409658932]
  phase_lower := by decide +kernel
  phase_upper := by decide +kernel
  accepted := by decide +kernel

def leaf1301 : Leaf 80 where
  rectangle := ⟨(497/1600),(199/640),(2129/3200),(4263/6400)⟩
  data := momentData0093
  roots := ![49394472285333035573,872783142409136990,1507125203071561656291,2917939874007175433,6654695533409658932]
  phase_lower := by decide +kernel
  phase_upper := by decide +kernel
  accepted := by decide +kernel

def leaf1302 : Leaf 80 where
  rectangle := ⟨(199/640),(249/800),(4253/6400),(2129/3200)⟩
  data := momentData0093
  roots := ![64149399913460937056,713753009130135397,1507171297307107417126,2917883842890329814,6654695697634074879]
  phase_lower := by decide +kernel
  phase_upper := by decide +kernel
  accepted := by decide +kernel

def leaf1303 : Leaf 80 where
  rectangle := ⟨(199/640),(249/800),(531/800),(4253/6400)⟩
  data := momentData0093
  roots := ![74040647318145698901,706444960529365792,1507185704122050094594,2917883842890329814,6654695697634074879]
  phase_lower := by decide +kernel
  phase_upper := by decide +kernel
  accepted := by decide +kernel

def leaf1304 : Leaf 80 where
  rectangle := ⟨(497/1600),(199/640),(4253/6400),(2129/3200)⟩
  data := momentData0093
  roots := ![59108570938114008098,872267797956825501,1507139782971167923554,2917939874007175433,6654695533409658932]
  phase_lower := by decide +kernel
  phase_upper := by decide +kernel
  accepted := by decide +kernel

def leaf1305 : Leaf 80 where
  rectangle := ⟨(497/1600),(199/640),(531/800),(4253/6400)⟩
  data := momentData0093
  roots := ![68922750217813452788,871748691575286890,1507154188876693483498,2917939874007175433,6654695533409658932]
  phase_lower := by decide +kernel
  phase_upper := by decide +kernel
  accepted := by decide +kernel

def leaf1306 : Leaf 80 where
  rectangle := ⟨(1987/6400),(497/1600),(4263/6400),(1067/1600)⟩
  data := momentData0096
  roots := ![36212435963512664753,274936458377842059,1509669474927148914301,3441639343798750875,6658105680432293390]
  phase_lower := by decide +kernel
  phase_upper := by decide +kernel
  accepted := by decide +kernel

def leaf1307 : Leaf 80 where
  rectangle := ⟨(993/3200),(1987/6400),(8531/12800),(1067/1600)⟩
  data := momentData0097
  roots := ![25420320981926904785,435467291197785261,1505494831411821362662,3654834402527896598,6658120636374103446]
  phase_lower := by decide +kernel
  phase_upper := by decide +kernel
  accepted := by decide +kernel

def leaf1308 : Leaf 80 where
  rectangle := ⟨(993/3200),(1987/6400),(4263/6400),(8531/12800)⟩
  data := momentData0097
  roots := ![24654698309798745546,435297779491370119,1505498525918371792747,3654834402527896598,6658120636374103446]
  phase_lower := by decide +kernel
  phase_upper := by decide +kernel
  accepted := by decide +kernel

def leaf1309 : Leaf 80 where
  rectangle := ⟨(993/3200),(497/1600),(2129/3200),(4263/6400)⟩
  data := momentData0095
  roots := ![48692577614775607106,828453068003197203,1499735729726583386534,11563884708296925999,6679788114515468508]
  phase_lower := by decide +kernel
  phase_upper := by decide +kernel
  accepted := by decide +kernel

def leaf1310 : Leaf 80 where
  rectangle := ⟨(397/1280),(993/3200),(8531/12800),(1067/1600)⟩
  data := momentData0100
  roots := ![25142068077598633586,418828411693933489,1505268311565159775146,4082214628748193039,6658270512167788269]
  phase_lower := by decide +kernel
  phase_upper := by decide +kernel
  accepted := by decide +kernel

def leaf1311 : Leaf 80 where
  rectangle := ⟨(397/1280),(993/3200),(4263/6400),(8531/12800)⟩
  data := momentData0100
  roots := ![24326311954193814345,418676561788232973,1505272005523329856901,4082214628748193039,6658270512167788269]
  phase_lower := by decide +kernel
  phase_upper := by decide +kernel
  accepted := by decide +kernel

def leaf1312 : Leaf 80 where
  rectangle := ⟨(31/100),(397/1280),(8531/12800),(1067/1600)⟩
  data := momentData0101
  roots := ![24884799110140844512,386298601851155456,1505041360610753928730,4509685006413466014,6658593255565255378]
  phase_lower := by decide +kernel
  phase_upper := by decide +kernel
  accepted := by decide +kernel

def leaf1313 : Leaf 80 where
  rectangle := ⟨(31/100),(397/1280),(4263/6400),(8531/12800)⟩
  data := momentData0101
  roots := ![24047072714460243257,386376968943375815,1505045053985995509553,4509685006413466014,6658593255565255378]
  phase_lower := by decide +kernel
  phase_upper := by decide +kernel
  accepted := by decide +kernel

def leaf1314 : Leaf 80 where
  rectangle := ⟨(397/1280),(993/3200),(8521/12800),(4263/6400)⟩
  data := momentData0103
  roots := ![24969856244114036400,399429802333481503,1491565107820205721700,12212976300324416046,6677983804810885776]
  phase_lower := by decide +kernel
  phase_upper := by decide +kernel
  accepted := by decide +kernel

def leaf1315 : Leaf 80 where
  rectangle := ⟨(397/1280),(993/3200),(2129/3200),(8521/12800)⟩
  data := momentData0103
  roots := ![24235810549498100981,399437538690748587,1491568763222939677416,12212976300324416046,6677983804810885776]
  phase_lower := by decide +kernel
  phase_upper := by decide +kernel
  accepted := by decide +kernel

def leaf1316 : Leaf 80 where
  rectangle := ⟨(31/100),(397/1280),(8521/12800),(4263/6400)⟩
  data := momentData0104
  roots := ![25157801932584564887,395064366313272006,1491217672210123245867,12430574432722809340,6678967297986079101]
  phase_lower := by decide +kernel
  phase_upper := by decide +kernel
  accepted := by decide +kernel

def leaf1317 : Leaf 80 where
  rectangle := ⟨(31/100),(397/1280),(2129/3200),(8521/12800)⟩
  data := momentData0104
  roots := ![24185966372587269245,395141755052897586,1491221326786607376157,12430574432722809340,6678967297986079101]
  phase_lower := by decide +kernel
  phase_upper := by decide +kernel
  accepted := by decide +kernel

def leaf1318 : Leaf 80 where
  rectangle := ⟨(993/3200),(497/1600),(4253/6400),(2129/3200)⟩
  data := momentData0106
  roots := ![50092181363393685127,843692140988173464,1494676224843054579452,4504561559292011893,6640475671432522794]
  phase_lower := by decide +kernel
  phase_upper := by decide +kernel
  accepted := by decide +kernel

def leaf1319 : Leaf 80 where
  rectangle := ⟨(993/3200),(497/1600),(531/800),(4253/6400)⟩
  data := momentData0106
  roots := ![48848483898440185034,843216430196972619,1494690815101891024426,4504561559292011893,6640475671432522794]
  phase_lower := by decide +kernel
  phase_upper := by decide +kernel
  accepted := by decide +kernel

def leaf1320 : Leaf 80 where
  rectangle := ⟨(397/1280),(993/3200),(4253/6400),(2129/3200)⟩
  data := momentData0108
  roots := ![35467201073220217389,166149728572532108,1490413021152401642977,14258968234442432326,6685910459882379821]
  phase_lower := by decide +kernel
  phase_upper := by decide +kernel
  accepted := by decide +kernel

def leaf1321 : Leaf 80 where
  rectangle := ⟨(31/100),(397/1280),(8511/12800),(2129/3200)⟩
  data := momentData0109
  roots := ![25133878159728464361,419978787676378240,1493035126021567903187,4414437791562057456,6643815902962694851]
  phase_lower := by decide +kernel
  phase_upper := by decide +kernel
  accepted := by decide +kernel

def leaf1322 : Leaf 80 where
  rectangle := ⟨(31/100),(397/1280),(4253/6400),(8511/12800)⟩
  data := momentData0109
  roots := ![24322976446977275270,419864887578280288,1493038779985636137331,4414437791562057456,6643815902962694851]
  phase_lower := by decide +kernel
  phase_upper := by decide +kernel
  accepted := by decide +kernel

def leaf1323 : Leaf 80 where
  rectangle := ⟨(397/1280),(993/3200),(531/800),(4253/6400)⟩
  data := momentData0105
  roots := ![38675878917494224741,777799762319557551,1494375693517627116020,4639670885299884718,6640416211134404931]
  phase_lower := by decide +kernel
  phase_upper := by decide +kernel
  accepted := by decide +kernel

def leaf1324 : Leaf 80 where
  rectangle := ⟨(31/100),(397/1280),(531/800),(4253/6400)⟩
  data := momentData0105
  roots := ![39704806784137950251,1501124389839564653,1494359981500117242011,4639698929765891083,6640416130580478753]
  phase_lower := by decide +kernel
  phase_upper := by decide +kernel
  accepted := by decide +kernel

def leaf1325 : Leaf 80 where
  rectangle := ⟨(999/3200),(5/16),(2119/3200),(531/800)⟩
  data := momentData0106
  roots := ![120466788340810046204,1980188283744944467,1502993537779828305780,4504219857843707611,6640476659559657623]
  phase_lower := by decide +kernel
  phase_upper := by decide +kernel
  accepted := by decide +kernel

def leaf1326 : Leaf 80 where
  rectangle := ⟨(499/1600),(999/3200),(4243/6400),(531/800)⟩
  data := momentData0106
  roots := ![84157410134402709858,1715809500490180393,1494864139242579668047,4504277380371972063,6640476492801584092]
  phase_lower := by decide +kernel
  phase_upper := by decide +kernel
  accepted := by decide +kernel

def leaf1327 : Leaf 80 where
  rectangle := ⟨(499/1600),(999/3200),(2119/3200),(4243/6400)⟩
  data := momentData0106
  roots := ![94329321227178489884,1687946940873799010,1494878387785972731484,4504277380371972063,6640476492801584092]
  phase_lower := by decide +kernel
  phase_upper := by decide +kernel
  accepted := by decide +kernel

def leaf1328 : Leaf 80 where
  rectangle := ⟨(499/1600),(5/16),(1057/1600),(2119/3200)⟩
  data := momentData0106
  roots := ![157455329176745304132,2232566797118035129,1503049985009107906487,4504281838829012825,6640476663059101005]
  phase_lower := by decide +kernel
  phase_upper := by decide +kernel
  accepted := by decide +kernel

def leaf1329 : Leaf 80 where
  rectangle := ⟨(997/3200),(499/1600),(4243/6400),(531/800)⟩
  data := momentData0106
  roots := ![79022495393467821330,1455772906888733582,1494832165682896496718,4504334673069893514,6640476326875948661]
  phase_lower := by decide +kernel
  phase_upper := by decide +kernel
  accepted := by decide +kernel

def leaf1330 : Leaf 80 where
  rectangle := ⟨(997/3200),(499/1600),(2119/3200),(4243/6400)⟩
  data := momentData0106
  roots := ![89116973941719639554,1433050292027420377,1494846413314171962826,4504334673069893514,6640476326875948661]
  phase_lower := by decide +kernel
  phase_upper := by decide +kernel
  accepted := by decide +kernel

def leaf1331 : Leaf 80 where
  rectangle := ⟨(249/800),(997/3200),(4243/6400),(531/800)⟩
  data := momentData0106
  roots := ![73892706937039890604,1196256269958880024,1494800288469366708669,4504391736625129889,6640476161779656474]
  phase_lower := by decide +kernel
  phase_upper := by decide +kernel
  accepted := by decide +kernel

def leaf1332 : Leaf 80 where
  rectangle := ⟨(249/800),(997/3200),(2119/3200),(4243/6400)⟩
  data := momentData0106
  roots := ![83909830522032980912,1178663308965759842,1494814535191215170827,4504391736625129889,6640476161779656474]
  phase_lower := by decide +kernel
  phase_upper := by decide +kernel
  accepted := by decide +kernel

def leaf1333 : Leaf 80 where
  rectangle := ⟨(997/3200),(499/1600),(4233/6400),(2119/3200)⟩
  data := momentData0106
  roots := ![99311642586516610678,1410296204178854841,1494860485674055700930,4504334673069893514,6640476326875948661]
  phase_lower := by decide +kernel
  phase_upper := by decide +kernel
  accepted := by decide +kernel

def leaf1334 : Leaf 80 where
  rectangle := ⟨(997/3200),(499/1600),(1057/1600),(4233/6400)⟩
  data := momentData0106
  roots := ![109606655550556767982,1387510848343165621,1494874381336965210034,4504334673069893514,6640476326875948661]
  phase_lower := by decide +kernel
  phase_upper := by decide +kernel
  accepted := by decide +kernel

def leaf1335 : Leaf 80 where
  rectangle := ⟨(249/800),(997/3200),(4233/6400),(2119/3200)⟩
  data := momentData0106
  roots := ![94027112902666659809,1161045245238060083,1494828606642892301859,4504391736625129889,6640476161779656474]
  phase_lower := by decide +kernel
  phase_upper := by decide +kernel
  accepted := by decide +kernel

def leaf1336 : Leaf 80 where
  rectangle := ⟨(249/800),(997/3200),(1057/1600),(4233/6400)⟩
  data := momentData0106
  roots := ![104244708705534600391,1143402235918281975,1494842501398867193752,4504391736625129889,6640476161779656474]
  phase_lower := by decide +kernel
  phase_upper := by decide +kernel
  accepted := by decide +kernel

def leaf1337 : Leaf 80 where
  rectangle := ⟨(499/1600),(5/16),(2109/3200),(1057/1600)⟩
  data := momentData0106
  roots := ![178584987809997177462,2167058974941277258,1503104940084236750783,4504281838829012825,6640476663059101005]
  phase_lower := by decide +kernel
  phase_upper := by decide +kernel
  accepted := by decide +kernel

def leaf1338 : Leaf 80 where
  rectangle := ⟨(499/1600),(5/16),(263/400),(2109/3200)⟩
  data := momentData0106
  roots := ![200117400711457783533,2101365509811980462,1503158459792556393256,4504281838829012825,6640476663059101005]
  phase_lower := by decide +kernel
  phase_upper := by decide +kernel
  accepted := by decide +kernel

def leaf1339 : Leaf 80 where
  rectangle := ⟨(997/3200),(499/1600),(2109/3200),(4223/6400)⟩
  data := momentData0106
  roots := ![130498329073237774348,1341847158714881150,1494901636880020100329,4504334673069893514,6640476326875948661]
  phase_lower := by decide +kernel
  phase_upper := by decide +kernel
  accepted := by decide +kernel

def leaf1340 : Leaf 80 where
  rectangle := ⟨(997/3200),(499/1600),(4223/6400),(1057/1600)⟩
  data := momentData0106
  roots := ![120002166606552699421,1364694430721055004,1494888098879393358178,4504334673069893514,6640476326875948661]
  phase_lower := by decide +kernel
  phase_upper := by decide +kernel
  accepted := by decide +kernel

def leaf1341 : Leaf 80 where
  rectangle := ⟨(249/800),(997/3200),(4223/6400),(1057/1600)⟩
  data := momentData0106
  roots := ![114562772108873490427,1125734439084655525,1494856218035684492897,4504391736625129889,6640476161779656474]
  phase_lower := by decide +kernel
  phase_upper := by decide +kernel
  accepted := by decide +kernel

def leaf1342 : Leaf 80 where
  rectangle := ⟨(249/800),(997/3200),(2109/3200),(4223/6400)⟩
  data := momentData0106
  roots := ![124981456838570440450,1108042013752038052,1494869755132076115199,4504391736625129889,6640476161779656474]
  phase_lower := by decide +kernel
  phase_upper := by decide +kernel
  accepted := by decide +kernel

def leaf1343 : Leaf 80 where
  rectangle := ⟨(997/3200),(499/1600),(263/400),(2109/3200)⟩
  data := momentData0106
  roots := ![172666757527594744646,1321580796896825251,1503093887239899662411,4504334673069893514,6640476326875948661]
  phase_lower := by decide +kernel
  phase_upper := by decide +kernel
  accepted := by decide +kernel

end Erdos513.Certificates.ArithmeticA8Data
