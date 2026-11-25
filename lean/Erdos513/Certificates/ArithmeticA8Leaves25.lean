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

def leaf1600 : Leaf 80 where
  rectangle := ⟨(31/100),(993/3200),(1027/1600),(4113/6400)⟩
  data := momentData0110
  roots := ![324627710744277254297,1566117943828869027,1448610701725026041364,5148313116162385364,6533634980643085801]
  phase_lower := by decide +kernel
  phase_upper := by decide +kernel
  accepted := by decide +kernel

def leaf1601 : Leaf 80 where
  rectangle := ⟨(199/640),(249/800),(2049/3200),(1027/1600)⟩
  data := momentData0110
  roots := ![391097918512486317494,588539087542131481,1456882555243573705682,5148139824485856666,6533635471141702048]
  phase_lower := by decide +kernel
  phase_upper := by decide +kernel
  accepted := by decide +kernel

def leaf1602 : Leaf 80 where
  rectangle := ⟨(497/1600),(199/640),(2049/3200),(1027/1600)⟩
  data := momentData0110
  roots := ![383815829307958369234,464508539122157430,1456850259683548515223,5148197820859424663,6533635306819642411]
  phase_lower := by decide +kernel
  phase_upper := by decide +kernel
  accepted := by decide +kernel

def leaf1603 : Leaf 80 where
  rectangle := ⟨(199/640),(249/800),(511/800),(2049/3200)⟩
  data := momentData0110
  roots := ![416274341266405303560,557384610168113871,1456917353330372387272,5148139824485856666,6533635471141702048]
  phase_lower := by decide +kernel
  phase_upper := by decide +kernel
  accepted := by decide +kernel

def leaf1604 : Leaf 80 where
  rectangle := ⟨(497/1600),(199/640),(4093/6400),(2049/3200)⟩
  data := momentData0110
  roots := ![375921519897726623171,442761102968659733,1448701221038498356463,5148197820859424663,6533635306819642411]
  phase_lower := by decide +kernel
  phase_upper := by decide +kernel
  accepted := by decide +kernel

def leaf1605 : Leaf 80 where
  rectangle := ⟨(497/1600),(199/640),(511/800),(4093/6400)⟩
  data := momentData0110
  roots := ![388489413079412751394,432445086944559724,1448709677166054587787,5148197820859424663,6533635306819642411]
  phase_lower := by decide +kernel
  phase_upper := by decide +kernel
  accepted := by decide +kernel

def leaf1606 : Leaf 80 where
  rectangle := ⟨(993/3200),(497/1600),(4103/6400),(1027/1600)⟩
  data := momentData0110
  roots := ![343909939878884916903,340332294071163255,1448651682768418157222,5148255584518279409,6533635143321244667]
  phase_lower := by decide +kernel
  phase_upper := by decide +kernel
  accepted := by decide +kernel

def leaf1607 : Leaf 80 where
  rectangle := ⟨(993/3200),(497/1600),(2049/3200),(4103/6400)⟩
  data := momentData0110
  roots := ![356195352316856448774,335318628392824793,1448660551656401829388,5148255584518279409,6533635143321244667]
  phase_lower := by decide +kernel
  phase_upper := by decide +kernel
  accepted := by decide +kernel

def leaf1608 : Leaf 80 where
  rectangle := ⟨(31/100),(993/3200),(4103/6400),(1027/1600)⟩
  data := momentData0110
  roots := ![336733548885417508822,1567158853745824711,1448619774621297300181,5148313116162385364,6533634980643085801]
  phase_lower := by decide +kernel
  phase_upper := by decide +kernel
  accepted := by decide +kernel

def leaf1609 : Leaf 80 where
  rectangle := ⟨(31/100),(993/3200),(2049/3200),(4103/6400)⟩
  data := momentData0110
  roots := ![348941715223041754430,1568183246842800317,1448628642667666327772,5148313116162385364,6533634980643085801]
  phase_lower := by decide +kernel
  phase_upper := by decide +kernel
  accepted := by decide +kernel

def leaf1610 : Leaf 80 where
  rectangle := ⟨(993/3200),(497/1600),(4093/6400),(2049/3200)⟩
  data := momentData0110
  roots := ![368583253761288371005,330297715862621520,1448669214392181572018,5148255584518279409,6533635143321244667]
  phase_lower := by decide +kernel
  phase_upper := by decide +kernel
  accepted := by decide +kernel

def leaf1611 : Leaf 80 where
  rectangle := ⟨(993/3200),(497/1600),(511/800),(4093/6400)⟩
  data := momentData0110
  roots := ![381073784611492246927,325269603468828106,1448677669681135556077,5148255584518279409,6533635143321244667]
  phase_lower := by decide +kernel
  phase_upper := by decide +kernel
  accepted := by decide +kernel

def leaf1612 : Leaf 80 where
  rectangle := ⟨(31/100),(993/3200),(4093/6400),(2049/3200)⟩
  data := momentData0110
  roots := ![361252351142045593696,1569191075184038917,1448637304564556614878,5148313116162385364,6533634980643085801]
  phase_lower := by decide +kernel
  phase_upper := by decide +kernel
  accepted := by decide +kernel

def leaf1613 : Leaf 80 where
  rectangle := ⟨(31/100),(993/3200),(511/800),(4093/6400)⟩
  data := momentData0110
  roots := ![373665597486281038468,1570182290939284575,1448645759017401295083,5148313116162385364,6533634980643085801]
  phase_lower := by decide +kernel
  phase_upper := by decide +kernel
  accepted := by decide +kernel

def leaf1614 : Leaf 80 where
  rectangle := ⟨(499/1600),(5/16),(2039/3200),(511/800)⟩
  data := momentData0110
  roots := ![487423704740262739951,1259202679436495523,1457081184548239675764,5147968419673065987,6533636139818007801]
  phase_lower := by decide +kernel
  phase_upper := by decide +kernel
  accepted := by decide +kernel

def leaf1615 : Leaf 80 where
  rectangle := ⟨(499/1600),(5/16),(1017/1600),(2039/3200)⟩
  data := momentData0110
  roots := ![513974268315766441772,1185728509300502504,1457112684022856381747,5147968419673065987,6533636139818007801]
  phase_lower := by decide +kernel
  phase_upper := by decide +kernel
  accepted := by decide +kernel

def leaf1616 : Leaf 80 where
  rectangle := ⟨(249/800),(499/1600),(2039/3200),(511/800)⟩
  data := momentData0110
  roots := ![472155871644608506235,1050750863966882357,1457015890785607777741,5148085550349220582,6533635805324344840]
  phase_lower := by decide +kernel
  phase_upper := by decide +kernel
  accepted := by decide +kernel

def leaf1617 : Leaf 80 where
  rectangle := ⟨(249/800),(499/1600),(1017/1600),(2039/3200)⟩
  data := momentData0110
  roots := ![498395219710123286243,998649323391901774,1457047383552086660901,5148085550349220582,6533635805324344840]
  phase_lower := by decide +kernel
  phase_upper := by decide +kernel
  accepted := by decide +kernel

def leaf1618 : Leaf 80 where
  rectangle := ⟨(499/1600),(5/16),(2029/3200),(1017/1600)⟩
  data := momentData0110
  roots := ![540937814685373362640,1112098613112341018,1457142486039935708672,5147968419673065987,6533636139818007801]
  phase_lower := by decide +kernel
  phase_upper := by decide +kernel
  accepted := by decide +kernel

def leaf1619 : Leaf 80 where
  rectangle := ⟨(499/1600),(5/16),(253/400),(2029/3200)⟩
  data := momentData0110
  roots := ![568315415115502343296,1038316022444182400,1457170570513572197814,5147968419673065987,6533636139818007801]
  phase_lower := by decide +kernel
  phase_upper := by decide +kernel
  accepted := by decide +kernel

def leaf1620 : Leaf 80 where
  rectangle := ⟨(997/3200),(499/1600),(2029/3200),(1017/1600)⟩
  data := momentData0110
  roots := ![510102189783335720973,627246603868974621,1457076640955184626905,5148023130789006405,6533635802270036472]
  phase_lower := by decide +kernel
  phase_upper := by decide +kernel
  accepted := by decide +kernel

def leaf1621 : Leaf 80 where
  rectangle := ⟨(249/800),(997/3200),(2029/3200),(1017/1600)⟩
  data := momentData0110
  roots := ![502183872366189009909,545299398730168464,1457044136467015108792,5148081594696491182,6533635636290754074]
  phase_lower := by decide +kernel
  phase_upper := by decide +kernel
  accepted := by decide +kernel

def leaf1622 : Leaf 80 where
  rectangle := ⟨(997/3200),(499/1600),(253/400),(2029/3200)⟩
  data := momentData0110
  roots := ![537239839793924082193,574461912203523752,1457104699607706648078,5148023130789006405,6533635802270036472]
  phase_lower := by decide +kernel
  phase_upper := by decide +kernel
  accepted := by decide +kernel

def leaf1623 : Leaf 80 where
  rectangle := ⟨(249/800),(997/3200),(4053/6400),(2029/3200)⟩
  data := momentData0110
  roots := ![495289738594570439472,500382049304392685,1448827271676291854497,5148081594696491182,6533635636290754074]
  phase_lower := by decide +kernel
  phase_upper := by decide +kernel
  accepted := by decide +kernel

def leaf1624 : Leaf 80 where
  rectangle := ⟨(249/800),(997/3200),(253/400),(4053/6400)⟩
  data := momentData0110
  roots := ![508839020780595489545,479288937506636034,1448834023876452655314,5148081594696491182,6533635636290754074]
  phase_lower := by decide +kernel
  phase_upper := by decide +kernel
  accepted := by decide +kernel

def leaf1625 : Leaf 80 where
  rectangle := ⟨(199/640),(249/800),(2039/3200),(511/800)⟩
  data := momentData0110
  roots := ![441861674341461469626,526161718818391520,1456950495406473400881,5148139824485856666,6533635471141702048]
  phase_lower := by decide +kernel
  phase_upper := by decide +kernel
  accepted := by decide +kernel

def leaf1626 : Leaf 80 where
  rectangle := ⟨(497/1600),(199/640),(4083/6400),(511/800)⟩
  data := momentData0110
  roots := ![401160094072418282555,422117002750251024,1448717924554452746540,5148197820859424663,6533635306819642411]
  phase_lower := by decide +kernel
  phase_upper := by decide +kernel
  accepted := by decide +kernel

def leaf1627 : Leaf 80 where
  rectangle := ⟨(497/1600),(199/640),(2039/3200),(4083/6400)⟩
  data := momentData0110
  roots := ![413933701729805324641,411776953443408175,1448725961919404736092,5148197820859424663,6533635306819642411]
  phase_lower := by decide +kernel
  phase_upper := by decide +kernel
  accepted := by decide +kernel

def leaf1628 : Leaf 80 where
  rectangle := ⟨(199/640),(249/800),(4073/6400),(2039/3200)⟩
  data := momentData0110
  roots := ![434465874264064588790,492895033220932089,1448765894991551508178,5148139824485856666,6533635471141702048]
  phase_lower := by decide +kernel
  phase_upper := by decide +kernel
  accepted := by decide +kernel

def leaf1629 : Leaf 80 where
  rectangle := ⟨(199/640),(249/800),(1017/1600),(4073/6400)⟩
  data := momentData0110
  roots := ![447523261322971589217,477213459223698904,1448773509307754769573,5148139824485856666,6533635471141702048]
  phase_lower := by decide +kernel
  phase_upper := by decide +kernel
  accepted := by decide +kernel

def leaf1630 : Leaf 80 where
  rectangle := ⟨(497/1600),(199/640),(4073/6400),(2039/3200)⟩
  data := momentData0110
  roots := ![426810374347668463555,401425042627026277,1448733787982002764527,5148197820859424663,6533635306819642411]
  phase_lower := by decide +kernel
  phase_upper := by decide +kernel
  accepted := by decide +kernel

def leaf1631 : Leaf 80 where
  rectangle := ⟨(497/1600),(199/640),(1017/1600),(4073/6400)⟩
  data := momentData0110
  roots := ![439790249660897107182,391061374449613338,1448741401468843847238,5148197820859424663,6533635306819642411]
  phase_lower := by decide +kernel
  phase_upper := by decide +kernel
  accepted := by decide +kernel

def leaf1632 : Leaf 80 where
  rectangle := ⟨(993/3200),(497/1600),(4083/6400),(511/800)⟩
  data := momentData0110
  roots := ![393667084719894238790,320234338476681818,1448685916233774663140,5148255584518279409,6533635143321244667]
  phase_lower := by decide +kernel
  phase_upper := by decide +kernel
  accepted := by decide +kernel

def leaf1633 : Leaf 80 where
  rectangle := ⟨(993/3200),(497/1600),(2039/3200),(4083/6400)⟩
  data := momentData0110
  roots := ![406363293387817638315,315191968428597996,1448693952765866102312,5148255584518279409,6533635143321244667]
  phase_lower := by decide +kernel
  phase_upper := by decide +kernel
  accepted := by decide +kernel

def leaf1634 : Leaf 80 where
  rectangle := ⟨(31/100),(993/3200),(4083/6400),(511/800)⟩
  data := momentData0110
  roots := ![386181594554349480497,1571156846385272759,1448654004736766304567,5148313116162385364,6533634980643085801]
  phase_lower := by decide +kernel
  phase_upper := by decide +kernel
  accepted := by decide +kernel

def leaf1635 : Leaf 80 where
  rectangle := ⟨(31/100),(993/3200),(2039/3200),(4083/6400)⟩
  data := momentData0110
  roots := ![398800482095384645288,1572114693907225742,1448662040438473995354,5148313116162385364,6533634980643085801]
  phase_lower := by decide +kernel
  phase_upper := by decide +kernel
  accepted := by decide +kernel

def leaf1636 : Leaf 80 where
  rectangle := ⟨(993/3200),(497/1600),(4073/6400),(2039/3200)⟩
  data := momentData0110
  roots := ![419162549361255460551,310142541144379082,1448701777998557472307,5148255584518279409,6533635143321244667]
  phase_lower := by decide +kernel
  phase_upper := by decide +kernel
  accepted := by decide +kernel

def leaf1637 : Leaf 80 where
  rectangle := ⟨(993/3200),(497/1600),(1017/1600),(4073/6400)⟩
  data := momentData0110
  roots := ![432064990826633152458,305086104721417114,1448709390658501260318,5148255584518279409,6533635143321244667]
  phase_lower := by decide +kernel
  phase_upper := by decide +kernel
  accepted := by decide +kernel

def leaf1638 : Leaf 80 where
  rectangle := ⟨(31/100),(993/3200),(4073/6400),(2039/3200)⟩
  data := momentData0110
  roots := ![411522399304825579778,1573055786000352989,1448669864843727193700,5148313116162385364,6533634980643085801]
  phase_lower := by decide +kernel
  phase_upper := by decide +kernel
  accepted := by decide +kernel

def leaf1639 : Leaf 80 where
  rectangle := ⟨(31/100),(993/3200),(1017/1600),(4073/6400)⟩
  data := momentData0110
  roots := ![424347484820179725047,1573980075271356487,1448677476679233695203,5148313116162385364,6533634980643085801]
  phase_lower := by decide +kernel
  phase_upper := by decide +kernel
  accepted := by decide +kernel

def leaf1640 : Leaf 80 where
  rectangle := ⟨(199/640),(249/800),(4063/6400),(1017/1600)⟩
  data := momentData0110
  roots := ![460684005013875799472,461515531224947743,1448780909777354267777,5148139824485856666,6533635471141702048]
  phase_lower := by decide +kernel
  phase_upper := by decide +kernel
  accepted := by decide +kernel

def leaf1641 : Leaf 80 where
  rectangle := ⟨(199/640),(249/800),(2029/3200),(4063/6400)⟩
  data := momentData0110
  roots := ![473948241481234568836,445801411165455598,1448788095138276057778,5148139824485856666,6533635471141702048]
  phase_lower := by decide +kernel
  phase_upper := by decide +kernel
  accepted := by decide +kernel

def leaf1642 : Leaf 80 where
  rectangle := ⟨(497/1600),(199/640),(4063/6400),(1017/1600)⟩
  data := momentData0110
  roots := ![452873464838928026065,380686053605368627,1448748801112154737737,5148197820859424663,6533635306819642411]
  phase_lower := by decide +kernel
  phase_upper := by decide +kernel
  accepted := by decide +kernel

def leaf1643 : Leaf 80 where
  rectangle := ⟨(497/1600),(199/640),(2029/3200),(4063/6400)⟩
  data := momentData0110
  roots := ![466060156481488143603,370299185334346951,1448755985649917277983,5148197820859424663,6533635306819642411]
  phase_lower := by decide +kernel
  phase_upper := by decide +kernel
  accepted := by decide +kernel

def leaf1644 : Leaf 80 where
  rectangle := ⟨(199/640),(249/800),(4053/6400),(2029/3200)⟩
  data := momentData0110
  roots := ![487316106293888320510,430071261800391673,1448795064134326974077,5148139824485856666,6533635471141702048]
  phase_lower := by decide +kernel
  phase_upper := by decide +kernel
  accepted := by decide +kernel

def leaf1645 : Leaf 80 where
  rectangle := ⟨(199/640),(249/800),(253/400),(4053/6400)⟩
  data := momentData0110
  roots := ![500787734440783757821,414325246699413018,1448801815515320797382,5148139824485856666,6533635471141702048]
  phase_lower := by decide +kernel
  phase_upper := by decide +kernel
  accepted := by decide +kernel

def leaf1646 : Leaf 80 where
  rectangle := ⟨(497/1600),(199/640),(4053/6400),(2029/3200)⟩
  data := momentData0110
  roots := ![479350460614327629253,359900875422608760,1448762953825994159430,5148197820859424663,6533635306819642411]
  phase_lower := by decide +kernel
  phase_upper := by decide +kernel
  accepted := by decide +kernel

def leaf1647 : Leaf 80 where
  rectangle := ⟨(497/1600),(199/640),(253/400),(4053/6400)⟩
  data := momentData0110
  roots := ![492744512684943348953,349491230202355997,1448769704390255085838,5148197820859424663,6533635306819642411]
  phase_lower := by decide +kernel
  phase_upper := by decide +kernel
  accepted := by decide +kernel

def leaf1648 : Leaf 80 where
  rectangle := ⟨(993/3200),(497/1600),(4063/6400),(1017/1600)⟩
  data := momentData0110
  roots := ![445070755406561468223,300022707534889676,1448716789477979769025,5148255584518279409,6533635143321244667]
  phase_lower := by decide +kernel
  phase_upper := by decide +kernel
  accepted := by decide +kernel

def leaf1649 : Leaf 80 where
  rectangle := ⟨(993/3200),(497/1600),(2029/3200),(4063/6400)⟩
  data := momentData0110
  roots := ![458179980155579564043,294952398237949225,1448723973195030463136,5148255584518279409,6533635143321244667]
  phase_lower := by decide +kernel
  phase_upper := by decide +kernel
  accepted := by decide +kernel

def leaf1650 : Leaf 80 where
  rectangle := ⟨(31/100),(993/3200),(4063/6400),(1017/1600)⟩
  data := momentData0110
  roots := ![437275876716776125947,1574887514439941019,1448684874677331188071,5148313116162385364,6533634980643085801]
  phase_lower := by decide +kernel
  phase_upper := by decide +kernel
  accepted := by decide +kernel

def leaf1651 : Leaf 80 where
  rectangle := ⟨(31/100),(993/3200),(2029/3200),(4063/6400)⟩
  data := momentData0110
  roots := ![450307712503508830158,1575778056340329345,1448692057576112595856,5148313116162385364,6533634980643085801]
  phase_lower := by decide +kernel
  phase_upper := by decide +kernel
  accepted := by decide +kernel

def leaf1652 : Leaf 80 where
  rectangle := ⟨(993/3200),(497/1600),(4053/6400),(2029/3200)⟩
  data := momentData0110
  roots := ![471392801555888365702,289875225761905780,1448730940553571726587,5148255584518279409,6533635143321244667]
  phase_lower := by decide +kernel
  phase_upper := by decide +kernel
  accepted := by decide +kernel

def leaf1653 : Leaf 80 where
  rectangle := ⟨(993/3200),(497/1600),(253/400),(4053/6400)⟩
  data := momentData0110
  roots := ![484709355513074262943,284791239316402898,1448737690303529021480,5148255584518279409,6533635143321244667]
  phase_lower := by decide +kernel
  phase_upper := by decide +kernel
  accepted := by decide +kernel

def leaf1654 : Leaf 80 where
  rectangle := ⟨(31/100),(993/3200),(4053/6400),(2029/3200)⟩
  data := momentData0110
  roots := ![463443129118570529855,1576651653922782274,1448699024119551830822,5148313116162385364,6533634980643085801]
  phase_lower := by decide +kernel
  phase_upper := by decide +kernel
  accepted := by decide +kernel

def leaf1655 : Leaf 80 where
  rectangle := ⟨(31/100),(993/3200),(253/400),(4053/6400)⟩
  data := momentData0110
  roots := ![476682262925176499791,1577508260255123591,1448705773057629949027,5148313116162385364,6533634980643085801]
  phase_lower := by decide +kernel
  phase_upper := by decide +kernel
  accepted := by decide +kernel

def leaf1656 : Leaf 80 where
  rectangle := ⟨(503/1600),(63/200),(2019/3200),(253/400)⟩
  data := momentData0110
  roots := ![662491458291398012422,1460203063036967607,1457462160766538176130,5147490421109305299,6533637511679260313]
  phase_lower := by decide +kernel
  phase_upper := by decide +kernel
  accepted := by decide +kernel

def leaf1657 : Leaf 80 where
  rectangle := ⟨(503/1600),(63/200),(1007/1600),(2019/3200)⟩
  data := momentData0110
  roots := ![691953443511403788380,1299179571062454958,1457486777043079698173,5147490421109305299,6533637511679260313]
  phase_lower := by decide +kernel
  phase_upper := by decide +kernel
  accepted := by decide +kernel

def leaf1658 : Leaf 80 where
  rectangle := ⟨(251/800),(503/1600),(2019/3200),(253/400)⟩
  data := momentData0110
  roots := ![645846214993777796642,1335514723882332163,1457395252445057732106,5147611353490958868,6533637163576725544]
  phase_lower := by decide +kernel
  phase_upper := by decide +kernel
  accepted := by decide +kernel

def leaf1659 : Leaf 80 where
  rectangle := ⟨(251/800),(503/1600),(1007/1600),(2019/3200)⟩
  data := momentData0110
  roots := ![674993988156290431834,1196357407572171562,1457419862064658104163,5147611353490958868,6533637163576725544]
  phase_lower := by decide +kernel
  phase_upper := by decide +kernel
  accepted := by decide +kernel

def leaf1660 : Leaf 80 where
  rectangle := ⟨(503/1600),(63/200),(2009/3200),(1007/1600)⟩
  data := momentData0110
  roots := ![721833065825289984241,1137873093193791835,1457509616441314901509,5147490421109305299,6533637511679260313]
  phase_lower := by decide +kernel
  phase_upper := by decide +kernel
  accepted := by decide +kernel

def leaf1661 : Leaf 80 where
  rectangle := ⟨(503/1600),(63/200),(501/800),(2009/3200)⟩
  data := momentData0110
  roots := ![752131327975141072529,976290605677602477,1457530659661841924859,5147490421109305299,6533637511679260313]
  phase_lower := by decide +kernel
  phase_upper := by decide +kernel
  accepted := by decide +kernel

def leaf1662 : Leaf 80 where
  rectangle := ⟨(251/800),(503/1600),(2009/3200),(1007/1600)⟩
  data := momentData0110
  roots := ![704559291607977734436,1056952206153710588,1457442694863415482123,5147611353490958868,6533637163576725544]
  phase_lower := by decide +kernel
  phase_upper := by decide +kernel
  accepted := by decide +kernel

def leaf1663 : Leaf 80 where
  rectangle := ⟨(251/800),(503/1600),(501/800),(2009/3200)⟩
  data := momentData0110
  roots := ![734543135681100686129,917305134612211358,1457463731543769462515,5147611353490958868,6533637163576725544]
  phase_lower := by decide +kernel
  phase_upper := by decide +kernel
  accepted := by decide +kernel

end Erdos513.Certificates.ArithmeticA8Data
