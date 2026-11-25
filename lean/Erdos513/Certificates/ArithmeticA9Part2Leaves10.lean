import Erdos513.Certificates.ArithmeticA9Part2Moments

/- Original A9 rows, Howe--Huffman--Kohlmeyer--Kruer, Hexagon 2611.00583v1.
AI-assisted certificate generation. Every proof field is kernel checked;
the external arithmetic only proposes witnesses. -/
set_option maxHeartbeats 0
set_option maxRecDepth 300000
set_option Elab.async false

namespace Erdos513.Certificates.ArithmeticA9Part2Data
open ArithmeticWindowCertificate ArithmeticRows EndpointInterval
open ArithmeticGroupedMoments

def leaf0320 : Leaf 80 window where
  rectangle := ⟨(3417/12800),(13687/51200),(561/800),(281/400)⟩
  data := momentData0004
  roots := ![117573213882990727328,77049612110983347066,124205243179922348,1206570474318667,502619946553288,1863853451068612115,36792891704426788]
  phase_lower := by decide +kernel
  phase_upper := by decide +kernel
  accepted := by decide +kernel

def leaf0321 : Leaf 80 window where
  rectangle := ⟨(3417/12800),(13687/51200),(7/10),(561/800)⟩
  data := momentData0004
  roots := ![83532862017456303907,60027300438991821756,123999672120568430,1191318621926547,502619946553288,1863853451068612115,36792891704426788]
  phase_lower := by decide +kernel
  phase_upper := by decide +kernel
  accepted := by decide +kernel

def leaf0322 : Leaf 80 window where
  rectangle := ⟨(1363/5120),(3417/12800),(141/200),(283/400)⟩
  data := momentData0000
  roots := ![830062865553298577306,139628179408426425011,116773633769309861,21316969809858522,1531436960860912,1758557879415109371,41244502962387272]
  phase_lower := by decide +kernel
  phase_upper := by decide +kernel
  accepted := by decide +kernel

def leaf0323 : Leaf 80 window where
  rectangle := ⟨(1363/5120),(3417/12800),(283/400),(71/100)⟩
  data := momentData0000
  roots := ![752798150623265244660,94436811327403905986,115180733524754453,21316670016487903,1531436960860912,1758557879415109371,41244502962387272]
  phase_lower := by decide +kernel
  phase_upper := by decide +kernel
  accepted := by decide +kernel

def leaf0324 : Leaf 80 window where
  rectangle := ⟨(1699/6400),(1363/5120),(141/200),(283/400)⟩
  data := momentData0000
  roots := ![768739355652519817443,141452221820865069859,108869670714055018,21304588172198766,1531549052437981,1758557879407891115,41244502962387272]
  phase_lower := by decide +kernel
  phase_upper := by decide +kernel
  accepted := by decide +kernel

def leaf0325 : Leaf 80 window where
  rectangle := ⟨(1699/6400),(1363/5120),(283/400),(71/100)⟩
  data := momentData0000
  roots := ![692259548048230226225,96298747049681606250,107448202257036824,21304371761795769,1531549052437981,1758557879407891115,41244502962387272]
  phase_lower := by decide +kernel
  phase_upper := by decide +kernel
  accepted := by decide +kernel

def leaf0326 : Leaf 80 window where
  rectangle := ⟨(1363/5120),(3417/12800),(281/400),(141/200)⟩
  data := momentData0004
  roots := ![343169649892963189000,144087066823385087037,145394659420872524,1399527839815895,502616338667747,1863853451055964096,36792891704426788]
  phase_lower := by decide +kernel
  phase_upper := by decide +kernel
  accepted := by decide +kernel

def leaf0327 : Leaf 80 window where
  rectangle := ⟨(13649/51200),(3417/12800),(561/800),(281/400)⟩
  data := momentData0004
  roots := ![108936446978171285712,78865619476961261245,134070553029936876,1281029814077499,502607920167434,1863853451055315479,36792891704426788]
  phase_lower := by decide +kernel
  phase_upper := by decide +kernel
  accepted := by decide +kernel

def leaf0328 : Leaf 80 window where
  rectangle := ⟨(13649/51200),(3417/12800),(7/10),(561/800)⟩
  data := momentData0004
  roots := ![74685172945138209310,61764290005006103634,133829815183699013,1265836233886345,502607920167434,1863853451055315479,36792891704426788]
  phase_lower := by decide +kernel
  phase_upper := by decide +kernel
  accepted := by decide +kernel

def leaf0329 : Leaf 80 window where
  rectangle := ⟨(1363/5120),(13649/51200),(561/800),(281/400)⟩
  data := momentData0004
  roots := ![100311607609330031183,80676577294405144766,143894749492157343,1355075689547067,502594690810616,1863853451042343152,36792891704426788]
  phase_lower := by decide +kernel
  phase_upper := by decide +kernel
  accepted := by decide +kernel

def leaf0330 : Leaf 80 window where
  rectangle := ⟨(1363/5120),(13649/51200),(7/10),(561/800)⟩
  data := momentData0004
  roots := ![65849704606529902057,63501916194956355370,143618991431748796,1339940057250522,502594690810616,1863853451042343152,36792891704426788]
  phase_lower := by decide +kernel
  phase_upper := by decide +kernel
  accepted := by decide +kernel

def leaf0331 : Leaf 80 window where
  rectangle := ⟨(1699/6400),(1363/5120),(281/400),(563/800)⟩
  data := momentData0004
  roots := ![163349625475717281410,102687911390445792347,163843484062419832,1518533743038944,502591082743774,1863853451030019442,36792891704426788]
  phase_lower := by decide +kernel
  phase_upper := by decide +kernel
  accepted := by decide +kernel

def leaf0332 : Leaf 80 window where
  rectangle := ⟨(1699/6400),(1363/5120),(563/800),(141/200)⟩
  data := momentData0004
  roots := ![199557195410154286661,121105516143030495431,164176510796532990,1533216107372716,502591082743774,1863853451030019442,36792891704426788]
  phase_lower := by decide +kernel
  phase_upper := by decide +kernel
  accepted := by decide +kernel

def leaf0333 : Leaf 80 window where
  rectangle := ⟨(13611/51200),(1363/5120),(561/800),(281/400)⟩
  data := momentData0004
  roots := ![91698695776466963743,82482492593421580722,153677946951459749,1428709825063023,502582663820413,1863853451029370825,36792891704426788]
  phase_lower := by decide +kernel
  phase_upper := by decide +kernel
  accepted := by decide +kernel

def leaf0334 : Leaf 80 window where
  rectangle := ⟨(13611/51200),(1363/5120),(7/10),(561/800)⟩
  data := momentData0004
  roots := ![57026457001631382147,65239705785483535152,153367314841757021,1413631817710274,502582663820413,1863853451029370825,36792891704426788]
  phase_lower := by decide +kernel
  phase_upper := by decide +kernel
  accepted := by decide +kernel

def leaf0335 : Leaf 80 window where
  rectangle := ⟨(1699/6400),(13611/51200),(561/800),(281/400)⟩
  data := momentData0004
  roots := ![83097711479582083389,84283372404117152208,163420259633378609,1501933940160164,502569433798760,1863853451016722807,36792891704426788]
  phase_lower := by decide +kernel
  phase_upper := by decide +kernel
  accepted := by decide +kernel

def leaf0336 : Leaf 80 window where
  rectangle := ⟨(1699/6400),(13611/51200),(7/10),(561/800)⟩
  data := momentData0004
  roots := ![48215430130442649578,66977236596389501862,163074899231989636,1486913236152152,502569433798760,1863853451016722807,36792891704426788]
  phase_lower := by decide +kernel
  phase_upper := by decide +kernel
  accepted := by decide +kernel

def leaf0337 : Leaf 80 window where
  rectangle := ⟨(3379/12800),(1699/6400),(143/200),(18/25)⟩
  data := momentData0000
  roots := ![1083588642793718439756,292342929420711662466,100286078912935544,21770508373195955,1531768475579578,1758557879405141303,41244502962387272]
  phase_lower := by decide +kernel
  phase_upper := by decide +kernel
  accepted := by decide +kernel

def leaf0338 : Leaf 80 window where
  rectangle := ⟨(3379/12800),(1699/6400),(71/100),(143/200)⟩
  data := momentData0000
  roots := ![947891456317793449270,204135300833645138636,102624309182398290,21773805433735961,1531768475579578,1758557879405141303,41244502962387272]
  phase_lower := by decide +kernel
  phase_upper := by decide +kernel
  accepted := by decide +kernel

def leaf0339 : Leaf 80 window where
  rectangle := ⟨(21/80),(3379/12800),(143/200),(18/25)⟩
  data := momentData0000
  roots := ![1036882504183289999628,300286797587414677432,85981688707842209,21748148550306965,1531981948864867,1758557879391735970,41244502962387272]
  phase_lower := by decide +kernel
  phase_upper := by decide +kernel
  accepted := by decide +kernel

def leaf0340 : Leaf 80 window where
  rectangle := ⟨(21/80),(3379/12800),(71/100),(143/200)⟩
  data := momentData0000
  roots := ![897757387946516831219,212037515224537006472,87638384104106294,21750810763882276,1531981948864867,1758557879391735970,41244502962387272]
  phase_lower := by decide +kernel
  phase_upper := by decide +kernel
  accepted := by decide +kernel

def leaf0341 : Leaf 80 window where
  rectangle := ⟨(3379/12800),(1699/6400),(141/200),(283/400)⟩
  data := momentData0000
  roots := ![763040306710050498984,146568556374996348162,103826313149588016,21362176885509397,1531768475579578,1758557879405141303,41244502962387272]
  phase_lower := by decide +kernel
  phase_upper := by decide +kernel
  accepted := by decide +kernel

def leaf0342 : Leaf 80 window where
  rectangle := ⟨(3379/12800),(1699/6400),(283/400),(71/100)⟩
  data := momentData0000
  roots := ![687644437202416506726,101480994574962169351,102712769009111933,21361735345076796,1531768475579578,1758557879405141303,41244502962387272]
  phase_lower := by decide +kernel
  phase_upper := by decide +kernel
  accepted := by decide +kernel

def leaf0343 : Leaf 80 window where
  rectangle := ⟨(6777/25600),(1699/6400),(281/400),(141/200)⟩
  data := momentData0000
  roots := ![786706607566457947452,189471570171366252584,102268144168766583,21293609737098423,1531659557229729,1758557879401360312,41244502962387272]
  phase_lower := by decide +kernel
  phase_upper := by decide +kernel
  accepted := by decide +kernel

def leaf0344 : Leaf 80 window where
  rectangle := ⟨(13573/51200),(1699/6400),(561/800),(281/400)⟩
  data := momentData0004
  roots := ![74508654718675390124,86079223756598442317,173121801604106952,1574749749579121,502556203428821,1863853451004074788,36792891704426788]
  phase_lower := by decide +kernel
  phase_upper := by decide +kernel
  accepted := by decide +kernel

def leaf0345 : Leaf 80 window where
  rectangle := ⟨(13573/51200),(1699/6400),(7/10),(561/800)⟩
  data := momentData0004
  roots := ![39416623992963704354,68714131029572784723,172741858261939297,1559786028664768,502556203428821,1863853451004074788,36792891704426788]
  phase_lower := by decide +kernel
  phase_upper := by decide +kernel
  accepted := by decide +kernel

def leaf0346 : Leaf 80 window where
  rectangle := ⟨(6777/25600),(13573/51200),(561/800),(281/400)⟩
  data := momentData0004
  roots := ![65931525493746883945,87870053680972034143,182782686770496325,1647158963273050,502542972710568,1863853450991426769,36792891704426788]
  phase_lower := by decide +kernel
  phase_upper := by decide +kernel
  accepted := by decide +kernel

def leaf0347 : Leaf 80 window where
  rectangle := ⟨(6777/25600),(13573/51200),(7/10),(561/800)⟩
  data := momentData0004
  roots := ![30630038589194546473,70450050543402039988,182368305432325366,1632251906545485,502542972710568,1863853450991426769,36792891704426788]
  phase_lower := by decide +kernel
  phase_upper := by decide +kernel
  accepted := by decide +kernel

def leaf0348 : Leaf 80 window where
  rectangle := ⟨(3379/12800),(6777/25600),(281/400),(141/200)⟩
  data := momentData0000
  roots := ![724944024981156682413,191237511285882218419,94327735377087083,21284066639689853,1531768475579578,1758557879394829508,41244502962387272]
  phase_lower := by decide +kernel
  phase_upper := by decide +kernel
  accepted := by decide +kernel

def leaf0349 : Leaf 80 window where
  rectangle := ⟨(2707/10240),(6777/25600),(561/800),(281/400)⟩
  data := momentData0004
  roots := ![57366323804796564854,89655869207344510777,192403028880056794,1719163286414326,502530944482605,1863853450978778750,36792891704426788]
  phase_lower := by decide +kernel
  phase_upper := by decide +kernel
  accepted := by decide +kernel

def leaf0350 : Leaf 80 window where
  rectangle := ⟨(2707/10240),(6777/25600),(7/10),(561/800)⟩
  data := momentData0004
  roots := ![21855673919135175935,72184690912006822870,191954354085093916,1704312576307120,502530944482605,1863853450978778750,36792891704426788]
  phase_lower := by decide +kernel
  phase_upper := by decide +kernel
  accepted := by decide +kernel

def leaf0351 : Leaf 80 window where
  rectangle := ⟨(3379/12800),(2707/10240),(561/800),(281/400)⟩
  data := momentData0000
  roots := ![573047635248036473642,184787531093349838835,89083076446758909,21042116659022572,1531768475579578,1758557879389673611,41244502962387272]
  phase_lower := by decide +kernel
  phase_upper := by decide +kernel
  accepted := by decide +kernel

end Erdos513.Certificates.ArithmeticA9Part2Data
