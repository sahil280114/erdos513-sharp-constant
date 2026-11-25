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

def leaf1344 : Leaf 80 where
  rectangle := ⟨(249/800),(997/3200),(4213/6400),(2109/3200)⟩
  data := momentData0106
  roots := ![135500916164159204663,1090325119872792395,1494883111269073603170,4504391736625129889,6640476161779656474]
  phase_lower := by decide +kernel
  phase_upper := by decide +kernel
  accepted := by decide +kernel

def leaf1345 : Leaf 80 where
  rectangle := ⟨(249/800),(997/3200),(263/400),(4213/6400)⟩
  data := momentData0106
  roots := ![146121302894805250441,1072583918337644703,1494896285030121119629,4504391736625129889,6640476161779656474]
  phase_lower := by decide +kernel
  phase_upper := by decide +kernel
  accepted := by decide +kernel

def leaf1346 : Leaf 80 where
  rectangle := ⟨(199/640),(249/800),(4243/6400),(531/800)⟩
  data := momentData0106
  roots := ![68768044765118917682,937259069341443249,1494768507406388439228,4504448571724061490,6640475997509066510]
  phase_lower := by decide +kernel
  phase_upper := by decide +kernel
  accepted := by decide +kernel

def leaf1347 : Leaf 80 where
  rectangle := ⟨(199/640),(249/800),(2119/3200),(4243/6400)⟩
  data := momentData0106
  roots := ![78707890968118513958,924785481641864303,1494782753221495219354,4504448571724061490,6640475997509066510]
  phase_lower := by decide +kernel
  phase_upper := by decide +kernel
  accepted := by decide +kernel

def leaf1348 : Leaf 80 where
  rectangle := ⟨(497/1600),(199/640),(4243/6400),(531/800)⟩
  data := momentData0106
  roots := ![63648508877704902560,678780784677246771,1494736822298571392509,4504505179051791436,6640475834061174940]
  phase_lower := by decide +kernel
  phase_upper := by decide +kernel
  accepted := by decide +kernel

def leaf1349 : Leaf 80 where
  rectangle := ⟨(497/1600),(199/640),(2119/3200),(4243/6400)⟩
  data := momentData0106
  roots := ![73511155279976238690,671416300008780652,1494751067209616546064,4504505179051791436,6640475834061174940]
  phase_lower := by decide +kernel
  phase_upper := by decide +kernel
  accepted := by decide +kernel

def leaf1350 : Leaf 80 where
  rectangle := ⟨(199/640),(249/800),(4233/6400),(2119/3200)⟩
  data := momentData0106
  roots := ![88747864697333910884,912293148700615710,1494796823767647835177,4504448571724061490,6640475997509066510]
  phase_lower := by decide +kernel
  phase_upper := by decide +kernel
  accepted := by decide +kernel

def leaf1351 : Leaf 80 where
  rectangle := ⟨(199/640),(249/800),(1057/1600),(4233/6400)⟩
  data := momentData0106
  roots := ![98888120982849532047,899782179898500311,1494810717619366821079,4504448571724061490,6640475997509066510]
  phase_lower := by decide +kernel
  phase_upper := by decide +kernel
  accepted := by decide +kernel

def leaf1352 : Leaf 80 where
  rectangle := ⟨(497/1600),(199/640),(4233/6400),(2119/3200)⟩
  data := momentData0106
  roots := ![83473897970518363898,664039414844583844,1494765136852921477360,4504505179051791436,6640475834061174940]
  phase_lower := by decide +kernel
  phase_upper := by decide +kernel
  accepted := by decide +kernel

def leaf1353 : Leaf 80 where
  rectangle := ⟨(497/1600),(199/640),(1057/1600),(4233/6400)⟩
  data := momentData0106
  roots := ![93536892382501562949,656650190899593597,1494779029803058012887,4504505179051791436,6640475834061174940]
  phase_lower := by decide +kernel
  phase_upper := by decide +kernel
  accepted := by decide +kernel

def leaf1354 : Leaf 80 where
  rectangle := ⟨(993/3200),(497/1600),(4243/6400),(531/800)⟩
  data := momentData0110
  roots := ![44154934012059062334,477590603135511219,1448325049417544596287,5148255584518279409,6533635143321244667]
  phase_lower := by decide +kernel
  phase_upper := by decide +kernel
  accepted := by decide +kernel

def leaf1355 : Leaf 80 where
  rectangle := ⟨(993/3200),(497/1600),(2119/3200),(4243/6400)⟩
  data := momentData0110
  roots := ![50417349398672716901,472797810111620003,1448339147903241606776,5148255584518279409,6533635143321244667]
  phase_lower := by decide +kernel
  phase_upper := by decide +kernel
  accepted := by decide +kernel

def leaf1356 : Leaf 80 where
  rectangle := ⟨(31/100),(993/3200),(4243/6400),(531/800)⟩
  data := momentData0111
  roots := ![49968529562135010541,901930237097532575,1448794010178155477760,5261291245386616063,6535478734958238328]
  phase_lower := by decide +kernel
  phase_upper := by decide +kernel
  accepted := by decide +kernel

def leaf1357 : Leaf 80 where
  rectangle := ⟨(31/100),(993/3200),(2119/3200),(4243/6400)⟩
  data := momentData0111
  roots := ![48833683030608498436,901022675579436163,1448808112988104200447,5261291245386616063,6535478734958238328]
  phase_lower := by decide +kernel
  phase_upper := by decide +kernel
  accepted := by decide +kernel

def leaf1358 : Leaf 80 where
  rectangle := ⟨(993/3200),(497/1600),(4233/6400),(2119/3200)⟩
  data := momentData0110
  roots := ![59990514073709228710,467996565942019870,1448353078083712817079,5148255584518279409,6533635143321244667]
  phase_lower := by decide +kernel
  phase_upper := by decide +kernel
  accepted := by decide +kernel

def leaf1359 : Leaf 80 where
  rectangle := ⟨(993/3200),(497/1600),(1057/1600),(4233/6400)⟩
  data := momentData0110
  roots := ![69662185381271495734,463186909972311338,1448366838568760706934,5148255584518279409,6533635143321244667]
  phase_lower := by decide +kernel
  phase_upper := by decide +kernel
  accepted := by decide +kernel

def leaf1360 : Leaf 80 where
  rectangle := ⟨(31/100),(993/3200),(4233/6400),(2119/3200)⟩
  data := momentData0110
  roots := ![54814285917637303612,1534869427657459264,1448321192597740694054,5148313116162385364,6533634980643085801]
  phase_lower := by decide +kernel
  phase_upper := by decide +kernel
  accepted := by decide +kernel

def leaf1361 : Leaf 80 where
  rectangle := ⟨(31/100),(993/3200),(1057/1600),(4233/6400)⟩
  data := momentData0110
  roots := ![64409366869235699242,1536307400273872383,1448334952189226971391,5148313116162385364,6533634980643085801]
  phase_lower := by decide +kernel
  phase_upper := by decide +kernel
  accepted := by decide +kernel

def leaf1362 : Leaf 80 where
  rectangle := ⟨(199/640),(249/800),(4223/6400),(1057/1600)⟩
  data := momentData0110
  roots := ![90107439713326741912,954967679974068868,1448444492965706217764,5148139824485856666,6533635471141702048]
  phase_lower := by decide +kernel
  phase_upper := by decide +kernel
  accepted := by decide +kernel

def leaf1363 : Leaf 80 where
  rectangle := ⟨(199/640),(249/800),(2109/3200),(4223/6400)⟩
  data := momentData0110
  roots := ![100130117782863040029,939847998903598422,1448457911686554441398,5148139824485856666,6533635471141702048]
  phase_lower := by decide +kernel
  phase_upper := by decide +kernel
  accepted := by decide +kernel

def leaf1364 : Leaf 80 where
  rectangle := ⟨(497/1600),(199/640),(4223/6400),(1057/1600)⟩
  data := momentData0110
  roots := ![84767304284226562394,706416889420742203,1448412411993422060456,5148197820859424663,6533635306819642411]
  phase_lower := by decide +kernel
  phase_upper := by decide +kernel
  accepted := by decide +kernel

def leaf1365 : Leaf 80 where
  rectangle := ⟨(497/1600),(199/640),(2109/3200),(4223/6400)⟩
  data := momentData0110
  roots := ![94713177207255214789,696449039089455074,1448425829818144844436,5148197820859424663,6533635306819642411]
  phase_lower := by decide +kernel
  phase_upper := by decide +kernel
  accepted := by decide +kernel

def leaf1366 : Leaf 80 where
  rectangle := ⟨(199/640),(249/800),(4213/6400),(2109/3200)⟩
  data := momentData0110
  roots := ![110251821296178024892,924707482965268056,1448471156550218830633,5148139824485856666,6533635471141702048]
  phase_lower := by decide +kernel
  phase_upper := by decide +kernel
  accepted := by decide +kernel

def leaf1367 : Leaf 80 where
  rectangle := ⟨(199/640),(249/800),(263/400),(4213/6400)⟩
  data := momentData0110
  roots := ![120472701727030219332,909546269815949295,1448484226174580137000,5148139824485856666,6533635471141702048]
  phase_lower := by decide +kernel
  phase_upper := by decide +kernel
  accepted := by decide +kernel

def leaf1368 : Leaf 80 where
  rectangle := ⟨(497/1600),(199/640),(4213/6400),(2109/3200)⟩
  data := momentData0110
  roots := ![104758045909045591256,686466631546720160,1448439073787134241302,5148197820859424663,6533635306819642411]
  phase_lower := by decide +kernel
  phase_upper := by decide +kernel
  accepted := by decide +kernel

def leaf1369 : Leaf 80 where
  rectangle := ⟨(497/1600),(199/640),(263/400),(4213/6400)⟩
  data := momentData0110
  roots := ![114902062269678809473,676469755783030704,1448452142518323044561,5148197820859424663,6533635306819642411]
  phase_lower := by decide +kernel
  phase_upper := by decide +kernel
  accepted := by decide +kernel

def leaf1370 : Leaf 80 where
  rectangle := ⟨(993/3200),(497/1600),(4223/6400),(1057/1600)⟩
  data := momentData0110
  roots := ![79432516929983333105,458368881816586888,1448380427970070343566,5148255584518279409,6533635143321244667]
  phase_lower := by decide +kernel
  phase_upper := by decide +kernel
  accepted := by decide +kernel

def leaf1371 : Leaf 80 where
  rectangle := ⟨(993/3200),(497/1600),(2109/3200),(4223/6400)⟩
  data := momentData0110
  roots := ![89301661891528209736,453542521357808720,1448393844901317603386,5148255584518279409,6533635143321244667]
  phase_lower := by decide +kernel
  phase_upper := by decide +kernel
  accepted := by decide +kernel

def leaf1372 : Leaf 80 where
  rectangle := ⟨(31/100),(993/3200),(4223/6400),(1057/1600)⟩
  data := momentData0110
  roots := ![74103077650597054047,1537730084497165849,1448348540698314700399,5148313116162385364,6533634980643085801]
  phase_lower := by decide +kernel
  phase_upper := by decide +kernel
  accepted := by decide +kernel

def leaf1373 : Leaf 80 where
  rectangle := ⟨(31/100),(993/3200),(2109/3200),(4223/6400)⟩
  data := momentData0110
  roots := ![83895571835682024867,1539137430223442427,1448361956738731146447,5148313116162385364,6533634980643085801]
  phase_lower := by decide +kernel
  phase_upper := by decide +kernel
  accepted := by decide +kernel

def leaf1374 : Leaf 80 where
  rectangle := ⟨(993/3200),(497/1600),(4213/6400),(2109/3200)⟩
  data := momentData0110
  roots := ![99269772996717208910,448707868748181365,1448407087978278025834,5148255584518279409,6533635143321244667]
  phase_lower := by decide +kernel
  phase_upper := by decide +kernel
  accepted := by decide +kernel

def leaf1375 : Leaf 80 where
  rectangle := ⟨(993/3200),(497/1600),(263/400),(4213/6400)⟩
  data := momentData0110
  roots := ![109337002531545899157,443864964409519046,1448420155818936294291,5148255584518279409,6533635143321244667]
  phase_lower := by decide +kernel
  phase_upper := by decide +kernel
  accepted := by decide +kernel

def leaf1376 : Leaf 80 where
  rectangle := ⟨(31/100),(993/3200),(4213/6400),(2109/3200)⟩
  data := momentData0110
  roots := ![93787002559192877857,1540529387418723129,1448375198926303413893,5148313116162385364,6533634980643085801]
  phase_lower := by decide +kernel
  phase_upper := by decide +kernel
  accepted := by decide +kernel

def leaf1377 : Leaf 80 where
  rectangle := ⟨(31/100),(993/3200),(263/400),(4213/6400)⟩
  data := momentData0110
  roots := ![103777522512631488382,1541905906120306972,1448388265879067924180,5148313116162385364,6533634980643085801]
  phase_lower := by decide +kernel
  phase_upper := by decide +kernel
  accepted := by decide +kernel

def leaf1378 : Leaf 80 where
  rectangle := ⟨(503/1600),(63/200),(2099/3200),(263/400)⟩
  data := momentData0110
  roots := ![247043002356072167223,3992654139655450485,1456843116815517851555,5147490421109305299,6533637511679260313]
  phase_lower := by decide +kernel
  phase_upper := by decide +kernel
  accepted := by decide +kernel

def leaf1379 : Leaf 80 where
  rectangle := ⟨(503/1600),(63/200),(1047/1600),(2099/3200)⟩
  data := momentData0110
  roots := ![269966894534259552928,3837053746383465964,1456893390855169684981,5147490421109305299,6533637511679260313]
  phase_lower := by decide +kernel
  phase_upper := by decide +kernel
  accepted := by decide +kernel

def leaf1380 : Leaf 80 where
  rectangle := ⟨(251/800),(503/1600),(2099/3200),(263/400)⟩
  data := momentData0110
  roots := ![235404638825342775000,3523631062819435479,1456776321334288671069,5147611353490958868,6533637163576725544]
  phase_lower := by decide +kernel
  phase_upper := by decide +kernel
  accepted := by decide +kernel

def leaf1381 : Leaf 80 where
  rectangle := ⟨(251/800),(503/1600),(1047/1600),(2099/3200)⟩
  data := momentData0110
  roots := ![258017016758612592816,3389211664117726490,1456826588044189868058,5147611353490958868,6533637163576725544]
  phase_lower := by decide +kernel
  phase_upper := by decide +kernel
  accepted := by decide +kernel

def leaf1382 : Leaf 80 where
  rectangle := ⟨(503/1600),(63/200),(2089/3200),(1047/1600)⟩
  data := momentData0110
  roots := ![293291114944852395757,3681067651392298590,1456942220086829286403,5147490421109305299,6533637511679260313]
  phase_lower := by decide +kernel
  phase_upper := by decide +kernel
  accepted := by decide +kernel

def leaf1383 : Leaf 80 where
  rectangle := ⟨(503/1600),(63/200),(521/800),(2089/3200)⟩
  data := momentData0110
  roots := ![317016809790266555224,3524701784568227011,1456989582778433989171,5147490421109305299,6533637511679260313]
  phase_lower := by decide +kernel
  phase_upper := by decide +kernel
  accepted := by decide +kernel

def leaf1384 : Leaf 80 where
  rectangle := ⟨(251/800),(503/1600),(2089/3200),(1047/1600)⟩
  data := momentData0110
  roots := ![281029501893235814934,3254455850909459856,1456875409974818738009,5147611353490958868,6533637163576725544]
  phase_lower := by decide +kernel
  phase_upper := by decide +kernel
  accepted := by decide +kernel

def leaf1385 : Leaf 80 where
  rectangle := ⟨(251/800),(503/1600),(521/800),(2089/3200)⟩
  data := momentData0110
  roots := ![304443247174109969359,3119368732189310627,1456922765395850818566,5147611353490958868,6533637163576725544]
  phase_lower := by decide +kernel
  phase_upper := by decide +kernel
  accepted := by decide +kernel

def leaf1386 : Leaf 80 where
  rectangle := ⟨(501/1600),(251/800),(2099/3200),(263/400)⟩
  data := momentData0110
  roots := ![223789263419279000392,3056464187361677428,1456709924607154777528,5147731326913585491,6533636818917137886]
  phase_lower := by decide +kernel
  phase_upper := by decide +kernel
  accepted := by decide +kernel

def leaf1387 : Leaf 80 where
  rectangle := ⟨(501/1600),(251/800),(1047/1600),(2099/3200)⟩
  data := momentData0110
  roots := ![246090746331048902400,2943141721599397772,1456760184030152718853,5147731326913585491,6533636818917137886]
  phase_lower := by decide +kernel
  phase_upper := by decide +kernel
  accepted := by decide +kernel

def leaf1388 : Leaf 80 where
  rectangle := ⟨(5/16),(501/1600),(2099/3200),(263/400)⟩
  data := momentData0110
  roots := ![212196876137880843399,2591149832998699445,1456643925028767342179,5147850347080766252,6533636477673298317]
  phase_lower := by decide +kernel
  phase_upper := by decide +kernel
  accepted := by decide +kernel

def leaf1389 : Leaf 80 where
  rectangle := ⟨(5/16),(501/1600),(1047/1600),(2099/3200)⟩
  data := momentData0110
  roots := ![234188083251568481676,2498840405685851870,1456694177207542847996,5147850347080766252,6533636477673298317]
  phase_lower := by decide +kernel
  phase_upper := by decide +kernel
  accepted := by decide +kernel

def leaf1390 : Leaf 80 where
  rectangle := ⟨(501/1600),(251/800),(2089/3200),(1047/1600)⟩
  data := momentData0110
  roots := ![268792115855282803182,2829531933161195981,1456808998702443329500,5147731326913585491,6533636818917137886]
  phase_lower := by decide +kernel
  phase_upper := by decide +kernel
  accepted := by decide +kernel

def leaf1391 : Leaf 80 where
  rectangle := ⟨(501/1600),(251/800),(521/800),(2089/3200)⟩
  data := momentData0110
  roots := ![291894531665969262406,2715639113409000290,1456856346895430299038,5147731326913585491,6533636818917137886]
  phase_lower := by decide +kernel
  phase_upper := by decide +kernel
  accepted := by decide +kernel

def leaf1392 : Leaf 80 where
  rectangle := ⟨(5/16),(501/1600),(2089/3200),(1047/1600)⟩
  data := momentData0110
  roots := ![256578956830993360503,2406292552533758301,1456742984664021641438,5147850347080766252,6533636477673298317]
  phase_lower := by decide +kernel
  phase_upper := by decide +kernel
  accepted := by decide +kernel

def leaf1393 : Leaf 80 where
  rectangle := ⟨(5/16),(501/1600),(521/800),(2089/3200)⟩
  data := momentData0110
  roots := ![279370663265844434369,2313509750523975387,1456790325671325550182,5147850347080766252,6533636477673298317]
  phase_lower := by decide +kernel
  phase_upper := by decide +kernel
  accepted := by decide +kernel

def leaf1394 : Leaf 80 where
  rectangle := ⟨(503/1600),(63/200),(2079/3200),(521/800)⟩
  data := momentData0110
  roots := ![341145117301027753866,3367962140855633663,1457035457293643652238,5147490421109305299,6533637511679260313]
  phase_lower := by decide +kernel
  phase_upper := by decide +kernel
  accepted := by decide +kernel

def leaf1395 : Leaf 80 where
  rectangle := ⟨(503/1600),(63/200),(1037/1600),(2079/3200)⟩
  data := momentData0110
  roots := ![365677167606166421319,3210854780332809261,1457079822099044462402,5147490421109305299,6533637511679260313]
  phase_lower := by decide +kernel
  phase_upper := by decide +kernel
  accepted := by decide +kernel

def leaf1396 : Leaf 80 where
  rectangle := ⟨(251/800),(503/1600),(2079/3200),(521/800)⟩
  data := momentData0110
  roots := ![328259397626914486679,2983955473266622275,1456968632672693962339,5147611353490958868,6533637163576725544]
  phase_lower := by decide +kernel
  phase_upper := by decide +kernel
  accepted := by decide +kernel

def leaf1397 : Leaf 80 where
  rectangle := ⟨(251/800),(503/1600),(1037/1600),(2079/3200)⟩
  data := momentData0110
  roots := ![352479090228563559672,2848221295833048749,1457012990273691733129,5147611353490958868,6533637163576725544]
  phase_lower := by decide +kernel
  phase_upper := by decide +kernel
  accepted := by decide +kernel

def leaf1398 : Leaf 80 where
  rectangle := ⟨(503/1600),(63/200),(2069/3200),(1037/1600)⟩
  data := momentData0110
  roots := ![390614082602954660437,3053385828281495501,1457122655771423673260,5147490421109305299,6533637511679260313]
  phase_lower := by decide +kernel
  phase_upper := by decide +kernel
  accepted := by decide +kernel

def leaf1399 : Leaf 80 where
  rectangle := ⟨(503/1600),(63/200),(129/200),(2069/3200)⟩
  data := momentData0110
  roots := ![415956975825990967173,2895561475250078775,1457163937005113727259,5147490421109305299,6533637511679260313]
  phase_lower := by decide +kernel
  phase_upper := by decide +kernel
  accepted := by decide +kernel

def leaf1400 : Leaf 80 where
  rectangle := ⟨(251/800),(503/1600),(2069/3200),(1037/1600)⟩
  data := momentData0110
  roots := ![377103453776997665012,2712171478024797859,1457055816777397730419,5147611353490958868,6533637163576725544]
  phase_lower := by decide +kernel
  phase_upper := by decide +kernel
  accepted := by decide +kernel

def leaf1401 : Leaf 80 where
  rectangle := ⟨(251/800),(503/1600),(129/200),(2069/3200)⟩
  data := momentData0110
  roots := ![402133608760319333970,2575811354479400474,1457097090879919288542,5147611353490958868,6533637163576725544]
  phase_lower := by decide +kernel
  phase_upper := by decide +kernel
  accepted := by decide +kernel

def leaf1402 : Leaf 80 where
  rectangle := ⟨(501/1600),(251/800),(2079/3200),(521/800)⟩
  data := momentData0110
  roots := ![315399145570446051256,2601467601310664402,1456902206976259360048,5147731326913585491,6533636818917137886]
  phase_lower := by decide +kernel
  phase_upper := by decide +kernel
  accepted := by decide +kernel

def leaf1403 : Leaf 80 where
  rectangle := ⟨(501/1600),(251/800),(1037/1600),(2079/3200)⟩
  data := momentData0110
  roots := ![339307101379910911342,2487021783499479388,1456946557415021280633,5147731326913585491,6533636818917137886]
  phase_lower := by decide +kernel
  phase_upper := by decide +kernel
  accepted := by decide +kernel

def leaf1404 : Leaf 80 where
  rectangle := ⟨(5/16),(501/1600),(2079/3200),(521/800)⟩
  data := momentData0110
  roots := ![302564361131622447599,2220495515569865766,1456836178598328111910,5147850347080766252,6533636477673298317]
  phase_lower := by decide +kernel
  phase_upper := by decide +kernel
  accepted := by decide +kernel

def leaf1405 : Leaf 80 where
  rectangle := ⟨(5/16),(501/1600),(1037/1600),(2079/3200)⟩
  data := momentData0110
  roots := ![326161201060208476329,2127253402568011971,1456880521916857165364,5147850347080766252,6533636477673298317]
  phase_lower := by decide +kernel
  phase_upper := by decide +kernel
  accepted := by decide +kernel

def leaf1406 : Leaf 80 where
  rectangle := ⟨(501/1600),(251/800),(2069/3200),(1037/1600)⟩
  data := momentData0110
  roots := ![363619534779267522631,2372306094329146547,1456989376792025776771,5147731326913585491,6533636818917137886]
  phase_lower := by decide +kernel
  phase_upper := by decide +kernel
  accepted := by decide +kernel

def leaf1407 : Leaf 80 where
  rectangle := ⟨(501/1600),(251/800),(129/200),(2069/3200)⟩
  data := momentData0110
  roots := ![388337573196312222562,2257325015924147429,1457030643805144791003,5147731326913585491,6533636818917137886]
  phase_lower := by decide +kernel
  phase_upper := by decide +kernel
  accepted := by decide +kernel

end Erdos513.Certificates.ArithmeticA8Data
