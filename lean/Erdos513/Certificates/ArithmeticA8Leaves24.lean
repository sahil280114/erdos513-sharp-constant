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

def leaf1536 : Leaf 80 where
  rectangle := ⟨(253/800),(507/1600),(1999/3200),(501/800)⟩
  data := momentData0110
  roots := ![836769973385732761556,926342900020870001,1457753104971579974613,5147121812840944635,6533638576920237989]
  phase_lower := by decide +kernel
  phase_upper := by decide +kernel
  accepted := by decide +kernel

def leaf1537 : Leaf 80 where
  rectangle := ⟨(253/800),(507/1600),(997/1600),(1999/3200)⟩
  data := momentData0110
  roots := ![868856015793585421233,697701656688813141,1457770518296951494530,5147121812840944635,6533638576920237989]
  phase_lower := by decide +kernel
  phase_upper := by decide +kernel
  accepted := by decide +kernel

def leaf1538 : Leaf 80 where
  rectangle := ⟨(507/1600),(127/400),(1989/3200),(997/1600)⟩
  data := momentData0110
  roots := ![920042606549572987849,461562682983375361,1457854640795415477969,5146996987140673127,6533638939071084481]
  phase_lower := by decide +kernel
  phase_upper := by decide +kernel
  accepted := by decide +kernel

def leaf1539 : Leaf 80 where
  rectangle := ⟨(507/1600),(127/400),(31/50),(1989/3200)⟩
  data := momentData0110
  roots := ![953290459786778788482,209819464832048335,1457868336314855684053,5146996987140673127,6533638939071084481]
  phase_lower := by decide +kernel
  phase_upper := by decide +kernel
  accepted := by decide +kernel

def leaf1540 : Leaf 80 where
  rectangle := ⟨(253/800),(507/1600),(1989/3200),(997/1600)⟩
  data := momentData0110
  roots := ![901363874280484699450,468711371550065815,1457786078693322581891,5147121812840944635,6533638576920237989]
  phase_lower := by decide +kernel
  phase_upper := by decide +kernel
  accepted := by decide +kernel

def leaf1541 : Leaf 80 where
  rectangle := ⟨(253/800),(507/1600),(31/50),(1989/3200)⟩
  data := momentData0110
  roots := ![934294486764495348210,239382295110991884,1457799767778635568218,5147121812840944635,6533638576920237989]
  phase_lower := by decide +kernel
  phase_upper := by decide +kernel
  accepted := by decide +kernel

def leaf1542 : Leaf 80 where
  rectangle := ⟨(101/320),(253/800),(1999/3200),(501/800)⟩
  data := momentData0110
  roots := ![818760948954830472614,888899196457135137,1457684961979054201040,5147245656544011886,6533638218323262447]
  phase_lower := by decide +kernel
  phase_upper := by decide +kernel
  accepted := by decide +kernel

def leaf1543 : Leaf 80 where
  rectangle := ⟨(101/320),(253/800),(997/1600),(1999/3200)⟩
  data := momentData0110
  roots := ![850530521632251815312,682521702174595863,1457702368774158491830,5147245656544011886,6533638218323262447]
  phase_lower := by decide +kernel
  phase_upper := by decide +kernel
  accepted := by decide +kernel

def leaf1544 : Leaf 80 where
  rectangle := ⟨(63/200),(101/320),(1999/3200),(501/800)⟩
  data := momentData0110
  roots := ![800787365353575123600,851598037015368667,1457617223402754886403,5147368524043188488,6533637863252218755]
  phase_lower := by decide +kernel
  phase_upper := by decide +kernel
  accepted := by decide +kernel

def leaf1545 : Leaf 80 where
  rectangle := ⟨(63/200),(101/320),(997/1600),(1999/3200)⟩
  data := momentData0110
  roots := ![832241093703168679462,667396460571730078,1457634623705820026696,5147368524043188488,6533637863252218755]
  phase_lower := by decide +kernel
  phase_upper := by decide +kernel
  accepted := by decide +kernel

def leaf1546 : Leaf 80 where
  rectangle := ⟨(101/320),(253/800),(1989/3200),(997/1600)⟩
  data := momentData0110
  roots := ![882721833800603675577,475826741524858262,1457717922706205515775,5147245656544011886,6533638218323262447]
  phase_lower := by decide +kernel
  phase_upper := by decide +kernel
  accepted := by decide +kernel

def leaf1547 : Leaf 80 where
  rectangle := ⟨(101/320),(253/800),(31/50),(1989/3200)⟩
  data := momentData0110
  roots := ![915335831227230165303,268823556832657944,1457731605395017658217,5147245656544011886,6533638218323262447]
  phase_lower := by decide +kernel
  phase_upper := by decide +kernel
  accepted := by decide +kernel

def leaf1548 : Leaf 80 where
  rectangle := ⟨(63/200),(101/320),(1989/3200),(997/1600)⟩
  data := momentData0110
  roots := ![864116485109929916227,482908868870754364,1457650171211402278012,5147368524043188488,6533637863252218755]
  phase_lower := by decide +kernel
  phase_upper := by decide +kernel
  accepted := by decide +kernel

def leaf1549 : Leaf 80 where
  rectangle := ⟨(63/200),(101/320),(31/50),(1989/3200)⟩
  data := momentData0110
  roots := ![896414493174983239759,298143500033843089,1457663847541193165901,5147368524043188488,6533637863252218755]
  phase_lower := by decide +kernel
  phase_upper := by decide +kernel
  accepted := by decide +kernel

def leaf1550 : Leaf 80 where
  rectangle := ⟨(503/1600),(63/200),(2059/3200),(129/200)⟩
  data := momentData0110
  roots := ![441706952315638491864,2737387977110347572,1457203644619404150041,5147490421109305299,6533637511679260313]
  phase_lower := by decide +kernel
  phase_upper := by decide +kernel
  accepted := by decide +kernel

def leaf1551 : Leaf 80 where
  rectangle := ⟨(503/1600),(63/200),(1027/1600),(2059/3200)⟩
  data := momentData0110
  roots := ![467865108485822786819,2578871655107726026,1457241757566019548708,5147490421109305299,6533637511679260313]
  phase_lower := by decide +kernel
  phase_upper := by decide +kernel
  accepted := by decide +kernel

def leaf1552 : Leaf 80 where
  rectangle := ⟨(251/800),(503/1600),(2059/3200),(129/200)⟩
  data := momentData0110
  roots := ![427570667225278914793,2439146316386929916,1457136791402328939760,5147611353490958868,6533637163576725544]
  phase_lower := by decide +kernel
  phase_upper := by decide +kernel
  accepted := by decide +kernel

def leaf1553 : Leaf 80 where
  rectangle := ⟨(251/800),(503/1600),(1027/1600),(2059/3200)⟩
  data := momentData0110
  roots := ![453415732645116226593,2302181811535595791,1457174897298141972911,5147611353490958868,6533637163576725544]
  phase_lower := by decide +kernel
  phase_upper := by decide +kernel
  accepted := by decide +kernel

def leaf1554 : Leaf 80 where
  rectangle := ⟨(503/1600),(63/200),(2049/3200),(1027/1600)⟩
  data := momentData0110
  roots := ![494432531991195143619,2420018895904896045,1457278254936661987634,5147490421109305299,6533637511679260313]
  phase_lower := by decide +kernel
  phase_upper := by decide +kernel
  accepted := by decide +kernel

def leaf1555 : Leaf 80 where
  rectangle := ⟨(503/1600),(63/200),(511/800),(2049/3200)⟩
  data := momentData0110
  roots := ![521410301593667783375,2260836151618720250,1457313115970615957103,5147490421109305299,6533637511679260313]
  phase_lower := by decide +kernel
  phase_upper := by decide +kernel
  accepted := by decide +kernel

def leaf1556 : Leaf 80 where
  rectangle := ⟨(251/800),(503/1600),(2049/3200),(1027/1600)⟩
  data := momentData0110
  roots := ![479669899786764162970,2164923344351636394,1457211387660858361336,5147611353490958868,6533637163576725544]
  phase_lower := by decide +kernel
  phase_upper := by decide +kernel
  accepted := by decide +kernel

def leaf1557 : Leaf 80 where
  rectangle := ⟨(251/800),(503/1600),(511/800),(2049/3200)⟩
  data := momentData0110
  roots := ![506334254577420463325,2027376475933433724,1457246241731567275357,5147611353490958868,6533637163576725544]
  phase_lower := by decide +kernel
  phase_upper := by decide +kernel
  accepted := by decide +kernel

def leaf1558 : Leaf 80 where
  rectangle := ⟨(501/1600),(251/800),(2059/3200),(129/200)⟩
  data := momentData0110
  roots := ![413462335670267174158,2142083078225447065,1457070337277223526674,5147731326913585491,6533636818917137886]
  phase_lower := by decide +kernel
  phase_upper := by decide +kernel
  accepted := by decide +kernel

def leaf1559 : Leaf 80 where
  rectangle := ⟨(501/1600),(251/800),(1027/1600),(2059/3200)⟩
  data := momentData0110
  roots := ![438994932719665838003,2026584859031466322,1457108436163557569482,5147731326913585491,6533636818917137886]
  phase_lower := by decide +kernel
  phase_upper := by decide +kernel
  accepted := by decide +kernel

def leaf1560 : Leaf 80 where
  rectangle := ⟨(5/16),(501/1600),(2059/3200),(129/200)⟩
  data := momentData0110
  roots := ![399381957650603269956,1846195929966265535,1457004280637423628894,5147850347080766252,6533636477673298317]
  phase_lower := by decide +kernel
  phase_upper := by decide +kernel
  accepted := by decide +kernel

def leaf1561 : Leaf 80 where
  rectangle := ⟨(5/16),(501/1600),(1027/1600),(2059/3200)⟩
  data := momentData0110
  roots := ![424602708709471621050,1752078634995446402,1457042372555440833574,5147850347080766252,6533636477673298317]
  phase_lower := by decide +kernel
  phase_upper := by decide +kernel
  accepted := by decide +kernel

def leaf1562 : Leaf 80 where
  rectangle := ⟨(501/1600),(251/800),(2049/3200),(1027/1600)⟩
  data := momentData0110
  roots := ![464936466209596761208,1910834984034259241,1457144919559434370016,5147731326913585491,6533636818917137886]
  phase_lower := by decide +kernel
  phase_upper := by decide +kernel
  accepted := by decide +kernel

def leaf1563 : Leaf 80 where
  rectangle := ⟨(501/1600),(251/800),(511/800),(2049/3200)⟩
  data := momentData0110
  roots := ![491288029218311856090,1794838126850831117,1457179766707737302699,5147731326913585491,6533636818917137886]
  phase_lower := by decide +kernel
  phase_upper := by decide +kernel
  accepted := by decide +kernel

def leaf1564 : Leaf 80 where
  rectangle := ⟨(5/16),(501/1600),(2049/3200),(1027/1600)⟩
  data := momentData0110
  roots := ![450232231259692938331,1657751822746859539,1457078849025404131574,5147850347080766252,6533636477673298317]
  phase_lower := by decide +kernel
  phase_upper := by decide +kernel
  accepted := by decide +kernel

def leaf1565 : Leaf 80 where
  rectangle := ⟨(5/16),(501/1600),(511/800),(2049/3200)⟩
  data := momentData0110
  roots := ![476271625516341961672,1563219282886202796,1457113689291980665850,5147850347080766252,6533636477673298317]
  phase_lower := by decide +kernel
  phase_upper := by decide +kernel
  accepted := by decide +kernel

def leaf1566 : Leaf 80 where
  rectangle := ⟨(503/1600),(63/200),(2039/3200),(511/800)⟩
  data := momentData0110
  roots := ![548799487028327324275,2101329939850377932,1457346320062414091333,5147490421109305299,6533637511679260313]
  phase_lower := by decide +kernel
  phase_upper := by decide +kernel
  accepted := by decide +kernel

def leaf1567 : Leaf 80 where
  rectangle := ⟨(503/1600),(63/200),(1017/1600),(2039/3200)⟩
  data := momentData0110
  roots := ![576601148868733113101,1941506843708626100,1457377846769561733334,5147490421109305299,6533637511679260313]
  phase_lower := by decide +kernel
  phase_upper := by decide +kernel
  accepted := by decide +kernel

def leaf1568 : Leaf 80 where
  rectangle := ⟨(251/800),(503/1600),(2039/3200),(511/800)⟩
  data := momentData0110
  roots := ![533409873970494030775,1889546824079775053,1457279438906612335967,5147611353490958868,6533637163576725544]
  phase_lower := by decide +kernel
  phase_upper := by decide +kernel
  accepted := by decide +kernel

def leaf1569 : Leaf 80 where
  rectangle := ⟨(251/800),(503/1600),(1017/1600),(2039/3200)⟩
  data := momentData0110
  roots := ![560897825810932337885,1751440063312184938,1457310958745315707220,5147611353490958868,6533637163576725544]
  phase_lower := by decide +kernel
  phase_upper := by decide +kernel
  accepted := by decide +kernel

def leaf1570 : Leaf 80 where
  rectangle := ⟨(503/1600),(63/200),(2029/3200),(1017/1600)⟩
  data := momentData0110
  roots := ![604816338391607171019,1781373511826097688,1457407675820318384735,5147490421109305299,6533637511679260313]
  phase_lower := by decide +kernel
  phase_upper := by decide +kernel
  accepted := by decide +kernel

def leaf1571 : Leaf 80 where
  rectangle := ⟨(503/1600),(63/200),(253/400),(2029/3200)⟩
  data := momentData0110
  roots := ![633446097440922668758,1620936658368548890,1457435787121534018947,5147490421109305299,6533637511679260313]
  phase_lower := by decide +kernel
  phase_upper := by decide +kernel
  accepted := by decide +kernel

def leaf1572 : Leaf 80 where
  rectangle := ⟨(251/800),(503/1600),(2029/3200),(1017/1600)⟩
  data := momentData0110
  roots := ![588799168699936624901,1613061924891251474,1457340780977759065510,5147611353490958868,6533637163576725544]
  phase_lower := by decide +kernel
  phase_upper := by decide +kernel
  accepted := by decide +kernel

def leaf1573 : Leaf 80 where
  rectangle := ⟨(251/800),(503/1600),(253/400),(2029/3200)⟩
  data := momentData0110
  roots := ![617114951859071759944,1474418196826870596,1457368885512619424199,5147611353490958868,6533637163576725544]
  phase_lower := by decide +kernel
  phase_upper := by decide +kernel
  accepted := by decide +kernel

def leaf1574 : Leaf 80 where
  rectangle := ⟨(501/1600),(251/800),(2039/3200),(511/800)⟩
  data := momentData0110
  roots := ![518050705903205502221,1678599009049532964,1457212957006610457756,5147731326913585491,6533636818917137886]
  phase_lower := by decide +kernel
  phase_upper := by decide +kernel
  accepted := by decide +kernel

def leaf1575 : Leaf 80 where
  rectangle := ⟨(501/1600),(251/800),(1017/1600),(2039/3200)⟩
  data := momentData0110
  roots := ![545225571366170967592,1562122400171468005,1457244470017182263843,5147731326913585491,6533636818917137886]
  phase_lower := by decide +kernel
  phase_upper := by decide +kernel
  accepted := by decide +kernel

def leaf1576 : Leaf 80 where
  rectangle := ⟨(5/16),(501/1600),(2039/3200),(511/800)⟩
  data := momentData0110
  roots := ![502721982826461738612,1468484844316242755,1457146872755104518892,5147850347080766252,6533636477673298317]
  phase_lower := by decide +kernel
  phase_upper := by decide +kernel
  accepted := by decide +kernel

def leaf1577 : Leaf 80 where
  rectangle := ⟨(5/16),(501/1600),(1017/1600),(2039/3200)⟩
  data := momentData0110
  roots := ![529584385534449002221,1373552375197299220,1457178378977699868237,5147850347080766252,6533636477673298317]
  phase_lower := by decide +kernel
  phase_upper := by decide +kernel
  accepted := by decide +kernel

def leaf1578 : Leaf 80 where
  rectangle := ⟨(501/1600),(251/800),(2029/3200),(1017/1600)⟩
  data := momentData0110
  roots := ![572813691518340808133,1445413117746845726,1457274285471345979499,5147731326913585491,6533636818917137886]
  phase_lower := by decide +kernel
  phase_upper := by decide +kernel
  accepted := by decide +kernel

def leaf1579 : Leaf 80 where
  rectangle := ⟨(501/1600),(251/800),(253/400),(2029/3200)⟩
  data := momentData0110
  roots := ![600816122944218069429,1328476027306219018,1457302383279595032021,5147731326913585491,6533636818917137886]
  phase_lower := by decide +kernel
  phase_upper := by decide +kernel
  accepted := by decide +kernel

def leaf1580 : Leaf 80 where
  rectangle := ⟨(5/16),(501/1600),(2029/3200),(1017/1600)⟩
  data := momentData0110
  roots := ![556859906846819720712,1278425782963626793,1457208187693461002853,5147850347080766252,6533636477673298317]
  phase_lower := by decide +kernel
  phase_upper := by decide +kernel
  accepted := by decide +kernel

def leaf1581 : Leaf 80 where
  rectangle := ⟨(5/16),(501/1600),(253/400),(2029/3200)⟩
  data := momentData0110
  roots := ![584549610696361597212,1183109014335640754,1457236278814687179017,5147850347080766252,6533636477673298317]
  phase_lower := by decide +kernel
  phase_upper := by decide +kernel
  accepted := by decide +kernel

def leaf1582 : Leaf 80 where
  rectangle := ⟨(499/1600),(5/16),(2059/3200),(129/200)⟩
  data := momentData0110
  roots := ![385329533166287202190,1551482538949751841,1456938619879712836957,5147968419673065987,6533636139818007801]
  phase_lower := by decide +kernel
  phase_upper := by decide +kernel
  accepted := by decide +kernel

def leaf1583 : Leaf 80 where
  rectangle := ⟨(499/1600),(5/16),(1027/1600),(2059/3200)⟩
  data := momentData0110
  roots := ![410239060614533575735,1478660976827644819,1456976704870414440053,5147968419673065987,6533636139818007801]
  phase_lower := by decide +kernel
  phase_upper := by decide +kernel
  accepted := by decide +kernel

def leaf1584 : Leaf 80 where
  rectangle := ⟨(249/800),(499/1600),(2059/3200),(129/200)⟩
  data := momentData0110
  roots := ![371305062217318970859,1257940572516272495,1456873353404320212238,5148085550349220582,6533635805324344840]
  phase_lower := by decide +kernel
  phase_upper := by decide +kernel
  accepted := by decide +kernel

def leaf1585 : Leaf 80 where
  rectangle := ⟨(249/800),(499/1600),(1027/1600),(2059/3200)⟩
  data := momentData0110
  roots := ![395903988434851702057,1206329721928170356,1456911431508546842014,5148085550349220582,6533635805324344840]
  phase_lower := by decide +kernel
  phase_upper := by decide +kernel
  accepted := by decide +kernel

def leaf1586 : Leaf 80 where
  rectangle := ⟨(499/1600),(5/16),(2049/3200),(1027/1600)⟩
  data := momentData0110
  roots := ![435557194937052694343,1405671868283532240,1457013174455230249736,5147968419673065987,6533636139818007801]
  phase_lower := by decide +kernel
  phase_upper := by decide +kernel
  accepted := by decide +kernel

def leaf1587 : Leaf 80 where
  rectangle := ⟨(499/1600),(5/16),(511/800),(2049/3200)⟩
  data := momentData0110
  roots := ![461285043471510780073,1332518122554839127,1457048007880600782218,5147968419673065987,6533636139818007801]
  phase_lower := by decide +kernel
  phase_upper := by decide +kernel
  accepted := by decide +kernel

def leaf1588 : Leaf 80 where
  rectangle := ⟨(249/800),(499/1600),(2049/3200),(1027/1600)⟩
  data := momentData0110
  roots := ![420911357241676029241,1154593128438372299,1456947894248821412649,5148085550349220582,6533635805324344840]
  phase_lower := by decide +kernel
  phase_upper := by decide +kernel
  accepted := by decide +kernel

def leaf1589 : Leaf 80 where
  rectangle := ⟨(249/800),(499/1600),(511/800),(2049/3200)⟩
  data := momentData0110
  roots := ![446328283083818311288,1102732824372030476,1456982720873347458573,5148085550349220582,6533635805324344840]
  phase_lower := by decide +kernel
  phase_upper := by decide +kernel
  accepted := by decide +kernel

def leaf1590 : Leaf 80 where
  rectangle := ⟨(497/1600),(249/800),(2059/3200),(129/200)⟩
  data := momentData0110
  roots := ![357308544803698575963,965567698006194016,1456808479614917898101,5148201744744975733,6533635474165480437]
  phase_lower := by decide +kernel
  phase_upper := by decide +kernel
  accepted := by decide +kernel

def leaf1591 : Leaf 80 where
  rectangle := ⟨(199/640),(249/800),(1027/1600),(2059/3200)⟩
  data := momentData0110
  roots := ![366331293314573980769,619623897041918764,1456846121731313108744,5148139824485856666,6533635471141702048]
  phase_lower := by decide +kernel
  phase_upper := by decide +kernel
  accepted := by decide +kernel

def leaf1592 : Leaf 80 where
  rectangle := ⟨(497/1600),(199/640),(1027/1600),(2059/3200)⟩
  data := momentData0110
  roots := ![359204111777888229324,485040392212508482,1456813829490032888319,5148197820859424663,6533635306819642411]
  phase_lower := by decide +kernel
  phase_upper := by decide +kernel
  accepted := by decide +kernel

def leaf1593 : Leaf 80 where
  rectangle := ⟨(993/3200),(497/1600),(4123/6400),(129/200)⟩
  data := momentData0110
  roots := ![295790353299719933234,360313558181461659,1448614171759641467119,5148255584518279409,6533635143321244667]
  phase_lower := by decide +kernel
  phase_upper := by decide +kernel
  accepted := by decide +kernel

def leaf1594 : Leaf 80 where
  rectangle := ⟨(993/3200),(497/1600),(2059/3200),(4123/6400)⟩
  data := momentData0110
  roots := ![307667224495622823379,355329344261977423,1448623852211869321686,5148255584518279409,6533635143321244667]
  phase_lower := by decide +kernel
  phase_upper := by decide +kernel
  accepted := by decide +kernel

def leaf1595 : Leaf 80 where
  rectangle := ⟨(31/100),(993/3200),(4123/6400),(129/200)⟩
  data := momentData0110
  roots := ![288922743623215905985,1562896594067047719,1448582267005135248936,5148313116162385364,6533634980643085801]
  phase_lower := by decide +kernel
  phase_upper := by decide +kernel
  accepted := by decide +kernel

def leaf1596 : Leaf 80 where
  rectangle := ⟨(31/100),(993/3200),(2059/3200),(4123/6400)⟩
  data := momentData0110
  roots := ![300722450831820014604,1563986765796642784,1448591946605395362484,5148313116162385364,6533634980643085801]
  phase_lower := by decide +kernel
  phase_upper := by decide +kernel
  accepted := by decide +kernel

def leaf1597 : Leaf 80 where
  rectangle := ⟨(993/3200),(497/1600),(4113/6400),(2059/3200)⟩
  data := momentData0110
  roots := ![319646017715884619919,350337698302622233,1448633331739251374810,5148255584518279409,6533635143321244667]
  phase_lower := by decide +kernel
  phase_upper := by decide +kernel
  accepted := by decide +kernel

def leaf1598 : Leaf 80 where
  rectangle := ⟨(993/3200),(497/1600),(1027/1600),(4113/6400)⟩
  data := momentData0110
  roots := ![331726875505384292977,345338666186102924,1448642609027861931773,5148255584518279409,6533635143321244667]
  phase_lower := by decide +kernel
  phase_upper := by decide +kernel
  accepted := by decide +kernel

def leaf1599 : Leaf 80 where
  rectangle := ⟨(31/100),(993/3200),(4113/6400),(2059/3200)⟩
  data := momentData0110
  roots := ![312624058877878760231,1565060565131705793,1448601425283316005332,5148313116162385364,6533634980643085801]
  phase_lower := by decide +kernel
  phase_upper := by decide +kernel
  accepted := by decide +kernel

end Erdos513.Certificates.ArithmeticA8Data
