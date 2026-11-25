import Erdos513.Certificates.ArithmeticA8Moments13
import Erdos513.Certificates.ArithmeticA8Moments14

/- Original A8 rows, Howe--Huffman--Kohlmeyer--Kruer, Hexagon 2611.00583v1.
AI-assisted certificate generation. Every proof field is kernel checked;
the external arithmetic only proposes witnesses. -/
set_option maxHeartbeats 0
set_option maxRecDepth 300000
set_option Elab.async false

namespace Erdos513.Certificates.ArithmeticA8Data
open ArithmeticA6Certificate ArithmeticRows EndpointInterval
open ArithmeticGroupedMoments

def leaf1728 : Leaf 80 where
  rectangle := ⟨(499/1600),(999/3200),(4023/6400),(1007/1600)⟩
  data := momentData0110
  roots := ![595051687121785091643,450077414496542233,1448929194629465945215,5147964432059138060,6533635969082972254]
  phase_lower := by decide +kernel
  phase_upper := by decide +kernel
  accepted := by decide +kernel

def leaf1729 : Leaf 80 where
  rectangle := ⟨(499/1600),(999/3200),(2009/3200),(4023/6400)⟩
  data := momentData0110
  roots := ![609382141506480420767,418087962158079289,1448934616821187475709,5147964432059138060,6533635969082972254]
  phase_lower := by decide +kernel
  phase_upper := by decide +kernel
  accepted := by decide +kernel

def leaf1730 : Leaf 80 where
  rectangle := ⟨(999/3200),(5/16),(4013/6400),(2009/3200)⟩
  data := momentData0110
  roots := ![632438413456551417431,413646524862810382,1448972319761225624654,5147905497801853166,6533636136732984430]
  phase_lower := by decide +kernel
  phase_upper := by decide +kernel
  accepted := by decide +kernel

def leaf1731 : Leaf 80 where
  rectangle := ⟨(999/3200),(5/16),(501/800),(4013/6400)⟩
  data := momentData0110
  roots := ![647056447752515995997,376189425419485177,1448977289156560010223,5147905497801853166,6533636136732984430]
  phase_lower := by decide +kernel
  phase_upper := by decide +kernel
  accepted := by decide +kernel

def leaf1732 : Leaf 80 where
  rectangle := ⟨(499/1600),(999/3200),(4013/6400),(2009/3200)⟩
  data := momentData0110
  roots := ![623817324045556441755,386071395404259482,1448939812814456601627,5147964432059138060,6533635969082972254]
  phase_lower := by decide +kernel
  phase_upper := by decide +kernel
  accepted := by decide +kernel

def leaf1733 : Leaf 80 where
  rectangle := ⟨(499/1600),(999/3200),(501/800),(4013/6400)⟩
  data := momentData0110
  roots := ![638357363515831762786,354028063183745035,1448944781411559914748,5147964432059138060,6533635969082972254]
  phase_lower := by decide +kernel
  phase_upper := by decide +kernel
  accepted := by decide +kernel

def leaf1734 : Leaf 80 where
  rectangle := ⟨(997/3200),(499/1600),(4023/6400),(1007/1600)⟩
  data := momentData0110
  roots := ![586595006355240402669,411763231628775702,1448896787132927779606,5148023130789006405,6533635802270036472]
  phase_lower := by decide +kernel
  phase_upper := by decide +kernel
  accepted := by decide +kernel

def leaf1735 : Leaf 80 where
  rectangle := ⟨(997/3200),(499/1600),(2009/3200),(4023/6400)⟩
  data := momentData0110
  roots := ![600847567866857058108,385168484095188927,1448902208521399907851,5148023130789006405,6533635802270036472]
  phase_lower := by decide +kernel
  phase_upper := by decide +kernel
  accepted := by decide +kernel

def leaf1736 : Leaf 80 where
  rectangle := ⟨(249/800),(997/3200),(4023/6400),(1007/1600)⟩
  data := momentData0110
  roots := ![578146780204173405501,373525107689262774,1448864477280625369643,5148081594696491182,6533635636290754074]
  phase_lower := by decide +kernel
  phase_upper := by decide +kernel
  accepted := by decide +kernel

def leaf1737 : Leaf 80 where
  rectangle := ⟨(249/800),(997/3200),(2009/3200),(4023/6400)⟩
  data := momentData0110
  roots := ![592321526889193386148,352314264348987242,1448869897868233118182,5148081594696491182,6533635636290754074]
  phase_lower := by decide +kernel
  phase_upper := by decide +kernel
  accepted := by decide +kernel

def leaf1738 : Leaf 80 where
  rectangle := ⟨(997/3200),(499/1600),(4013/6400),(2009/3200)⟩
  data := momentData0110
  roots := ![615204845355298814476,358550769264339956,1448907403715084793754,5148023130789006405,6533635802270036472]
  phase_lower := by decide +kernel
  phase_upper := by decide +kernel
  accepted := by decide +kernel

def leaf1739 : Leaf 80 where
  rectangle := ⟨(997/3200),(499/1600),(501/800),(4013/6400)⟩
  data := momentData0110
  roots := ![629666968070484359487,331910376344535703,1448912371516325837993,5148023130789006405,6533635802270036472]
  phase_lower := by decide +kernel
  phase_upper := by decide +kernel
  accepted := by decide +kernel

def leaf1740 : Leaf 80 where
  rectangle := ⟨(249/800),(997/3200),(4013/6400),(2009/3200)⟩
  data := momentData0110
  roots := ![606600977385778535591,331084592534042920,1448875092264708419281,5148081594696491182,6533635636290754074]
  phase_lower := by decide +kernel
  phase_upper := by decide +kernel
  accepted := by decide +kernel

def leaf1741 : Leaf 80 where
  rectangle := ⟨(249/800),(997/3200),(501/800),(4013/6400)⟩
  data := momentData0110
  roots := ![620985261416473786097,309836321832001608,1448880059272451315363,5148081594696491182,6533635636290754074]
  phase_lower := by decide +kernel
  phase_upper := by decide +kernel
  accepted := by decide +kernel

def leaf1742 : Leaf 80 where
  rectangle := ⟨(199/640),(249/800),(4043/6400),(253/400)⟩
  data := momentData0110
  roots := ![514363260326687513061,398563530246738184,1448808348037204814033,5148139824485856666,6533635471141702048]
  phase_lower := by decide +kernel
  phase_upper := by decide +kernel
  accepted := by decide +kernel

def leaf1743 : Leaf 80 where
  rectangle := ⟨(199/640),(249/800),(2019/3200),(4043/6400)⟩
  data := momentData0110
  roots := ![528042817767890294645,382786277641198772,1448814660462186758975,5148139824485856666,6533635471141702048]
  phase_lower := by decide +kernel
  phase_upper := by decide +kernel
  accepted := by decide +kernel

def leaf1744 : Leaf 80 where
  rectangle := ⟨(497/1600),(199/640),(4043/6400),(253/400)⟩
  data := momentData0110
  roots := ![506242447558292727557,339070356552053590,1448776236098703328786,5148197820859424663,6533635306819642411]
  phase_lower := by decide +kernel
  phase_upper := by decide +kernel
  accepted := by decide +kernel

def leaf1745 : Leaf 80 where
  rectangle := ⟨(497/1600),(199/640),(2019/3200),(4043/6400)⟩
  data := momentData0110
  roots := ![519844399512498078810,328638361896536499,1448782547713602666695,5148197820859424663,6533635306819642411]
  phase_lower := by decide +kernel
  phase_upper := by decide +kernel
  accepted := by decide +kernel

def leaf1746 : Leaf 80 where
  rectangle := ⟨(199/640),(249/800),(4033/6400),(2019/3200)⟩
  data := momentData0110
  roots := ![541826539987901588903,366993654896268739,1448820751558862132942,5148139824485856666,6533635471141702048]
  phase_lower := by decide +kernel
  phase_upper := by decide +kernel
  accepted := by decide +kernel

def leaf1747 : Leaf 80 where
  rectangle := ⟨(199/640),(249/800),(1007/1600),(4033/6400)⟩
  data := momentData0110
  roots := ![555714559613134973497,351185828840071310,1448826620102341884439,5148139824485856666,6533635471141702048]
  phase_lower := by decide +kernel
  phase_upper := by decide +kernel
  accepted := by decide +kernel

def leaf1748 : Leaf 80 where
  rectangle := ⟨(497/1600),(199/640),(4033/6400),(2019/3200)⟩
  data := momentData0110
  roots := ![533550502234541458985,318195354207102227,1448788638003604698051,5148197820859424663,6533635306819642411]
  phase_lower := by decide +kernel
  phase_upper := by decide +kernel
  accepted := by decide +kernel

def leaf1749 : Leaf 80 where
  rectangle := ⟨(497/1600),(199/640),(1007/1600),(4033/6400)⟩
  data := momentData0110
  roots := ![547360888815950101011,307741442001588702,1448794505743876519367,5148197820859424663,6533635306819642411]
  phase_lower := by decide +kernel
  phase_upper := by decide +kernel
  accepted := by decide +kernel

def leaf1750 : Leaf 80 where
  rectangle := ⟨(993/3200),(497/1600),(4043/6400),(253/400)⟩
  data := momentData0110
  roots := ![498129777351823185299,279700488389586902,1448744221200961439697,5148255584518279409,6533635143321244667]
  phase_lower := by decide +kernel
  phase_upper := by decide +kernel
  accepted := by decide +kernel

def leaf1751 : Leaf 80 where
  rectangle := ⟨(993/3200),(497/1600),(2019/3200),(4043/6400)⟩
  data := momentData0110
  roots := ![511654201811625114686,274603022748269318,1448750532008188637998,5148255584518279409,6533635143321244667]
  phase_lower := by decide +kernel
  phase_upper := by decide +kernel
  accepted := by decide +kernel

def leaf1752 : Leaf 80 where
  rectangle := ⟨(31/100),(993/3200),(4043/6400),(253/400)⟩
  data := momentData0110
  roots := ![490025249707278886290,1578347828524269858,1448712303146461698050,5148313116162385364,6533634980643085801]
  phase_lower := by decide +kernel
  phase_upper := by decide +kernel
  accepted := by decide +kernel

def leaf1753 : Leaf 80 where
  rectangle := ⟨(31/100),(993/3200),(2019/3200),(4043/6400)⟩
  data := momentData0110
  roots := ![503472224665271402273,1579170312037764993,1448718613148422448164,5148313116162385364,6533634980643085801]
  phase_lower := by decide +kernel
  phase_upper := by decide +kernel
  accepted := by decide +kernel

def leaf1754 : Leaf 80 where
  rectangle := ⟨(993/3200),(497/1600),(4033/6400),(2019/3200)⟩
  data := momentData0110
  roots := ![525282763042469090729,269498892438082461,1448756621493918147267,5148255584518279409,6533635143321244667]
  phase_lower := by decide +kernel
  phase_upper := by decide +kernel
  accepted := by decide +kernel

def leaf1755 : Leaf 80 where
  rectangle := ⟨(993/3200),(497/1600),(1007/1600),(4033/6400)⟩
  data := momentData0110
  roots := ![539015594600528765483,264388147783628144,1448762488433373046493,5148255584518279409,6533635143321244667]
  phase_lower := by decide +kernel
  phase_upper := by decide +kernel
  accepted := by decide +kernel

def leaf1756 : Leaf 80 where
  rectangle := ⟨(31/100),(993/3200),(4033/6400),(2019/3200)⟩
  data := momentData0110
  roots := ![517023322411684484137,1579975664225319691,1448724701832275497631,5148313116162385364,6533634980643085801]
  phase_lower := by decide +kernel
  phase_upper := by decide +kernel
  accepted := by decide +kernel

def leaf1757 : Leaf 80 where
  rectangle := ⟨(31/100),(993/3200),(1007/1600),(4033/6400)⟩
  data := momentData0110
  roots := ![530678676966870966912,1580763838640355580,1448730567973299742700,5148313116162385364,6533634980643085801]
  phase_lower := by decide +kernel
  phase_upper := by decide +kernel
  accepted := by decide +kernel

def leaf1758 : Leaf 80 where
  rectangle := ⟨(199/640),(249/800),(4023/6400),(1007/1600)⟩
  data := momentData0110
  roots := ![569707008668584100135,335362967115363373,1448832264874380446921,5148139824485856666,6533635471141702048]
  phase_lower := by decide +kernel
  phase_upper := by decide +kernel
  accepted := by decide +kernel

def leaf1759 : Leaf 80 where
  rectangle := ⟨(199/640),(249/800),(2009/3200),(4023/6400)⟩
  data := momentData0110
  roots := ![583804018573489404885,319525238179497220,1448837684663504121490,5148139824485856666,6533635471141702048]
  phase_lower := by decide +kernel
  phase_upper := by decide +kernel
  accepted := by decide +kernel

def leaf1760 : Leaf 80 where
  rectangle := ⟨(497/1600),(199/640),(4023/6400),(1007/1600)⟩
  data := momentData0110
  roots := ![561275691748472486573,297276734344437432,1448800149716228758335,5148197820859424663,6533635306819642411]
  phase_lower := by decide +kernel
  phase_upper := by decide +kernel
  accepted := by decide +kernel

def leaf1761 : Leaf 80 where
  rectangle := ⟨(497/1600),(199/640),(2009/3200),(4023/6400)⟩
  data := momentData0110
  roots := ![575295042919745114320,286801340846741852,1448805568709243952462,5148197820859424663,6533635306819642411]
  phase_lower := by decide +kernel
  phase_upper := by decide +kernel
  accepted := by decide +kernel

def leaf1762 : Leaf 80 where
  rectangle := ⟨(199/640),(249/800),(4013/6400),(2009/3200)⟩
  data := momentData0110
  roots := ![598005720136995605100,303672811304359486,1448842878265139795295,5148139824485856666,6533635471141702048]
  phase_lower := by decide +kernel
  phase_upper := by decide +kernel
  accepted := by decide +kernel

def leaf1763 : Leaf 80 where
  rectangle := ⟨(199/640),(249/800),(501/800),(4013/6400)⟩
  data := momentData0110
  roots := ![612312243553800042619,287805856576287163,1448847844481743985670,5148139824485856666,6533635471141702048]
  phase_lower := by decide +kernel
  phase_upper := by decide +kernel
  accepted := by decide +kernel

def leaf1764 : Leaf 80 where
  rectangle := ⟨(497/1600),(199/640),(4013/6400),(2009/3200)⟩
  data := momentData0110
  roots := ![589419073608950023003,276315371666280768,1448810761518405263357,5148197820859424663,6533635306819642411]
  phase_lower := by decide +kernel
  phase_upper := by decide +kernel
  accepted := by decide +kernel

def leaf1765 : Leaf 80 where
  rectangle := ⟨(497/1600),(199/640),(501/800),(4013/6400)⟩
  data := momentData0110
  roots := ![603647914482463129051,265818937507536790,1448815726946225516769,5148197820859424663,6533635306819642411]
  phase_lower := by decide +kernel
  phase_upper := by decide +kernel
  accepted := by decide +kernel

def leaf1766 : Leaf 80 where
  rectangle := ⟨(993/3200),(497/1600),(4023/6400),(1007/1600)⟩
  data := momentData0110
  roots := ![552852829443838564815,259270839388619431,1448768131608419991891,5148255584518279409,6533635143321244667]
  phase_lower := by decide +kernel
  phase_upper := by decide +kernel
  accepted := by decide +kernel

def leaf1767 : Leaf 80 where
  rectangle := ⟨(993/3200),(497/1600),(2009/3200),(4023/6400)⟩
  data := momentData0110
  roots := ![566794599927960514453,254147018136015419,1448773549807697591486,5148255584518279409,6533635143321244667]
  phase_lower := by decide +kernel
  phase_upper := by decide +kernel
  accepted := by decide +kernel

def leaf1768 : Leaf 80 where
  rectangle := ⟨(31/100),(993/3200),(2009/3200),(1007/1600)⟩
  data := momentData0112
  roots := ![1117616997941270532,1286964577155517828,25402785140156917,216043997444360697311,8042586574950065022]
  phase_lower := by decide +kernel
  phase_upper := by decide +kernel
  accepted := by decide +kernel

def leaf1769 : Leaf 80 where
  rectangle := ⟨(31/100),(497/1600),(501/800),(2009/3200)⟩
  data := momentData0112
  roots := ![1165485127217532309,2835639760741461770,72924935834636981,216044014828944996477,8042586574955852171]
  phase_lower := by decide +kernel
  phase_upper := by decide +kernel
  accepted := by decide +kernel

def leaf1770 : Leaf 80 where
  rectangle := ⟨(31/100),(5/16),(31/50),(501/800)⟩
  data := momentData0112
  roots := ![1471230427555976364,13431493502092130211,375512227628095866,216044120618256141783,8042586574991101167]
  phase_lower := by decide +kernel
  phase_upper := by decide +kernel
  accepted := by decide +kernel

end Erdos513.Certificates.ArithmeticA8Data
