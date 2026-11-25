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

def leaf1664 : Leaf 80 where
  rectangle := ⟨(501/1600),(251/800),(2019/3200),(253/400)⟩
  data := momentData0110
  roots := ![629233912765205280463,1211316042386539883,1457328743538911122307,5147731326913585491,6533636818917137886]
  phase_lower := by decide +kernel
  phase_upper := by decide +kernel
  accepted := by decide +kernel

def leaf1665 : Leaf 80 where
  rectangle := ⟨(501/1600),(251/800),(1007/1600),(2019/3200)⟩
  data := momentData0110
  roots := ![658068098502538396271,1093938124531969200,1457353346540702954064,5147731326913585491,6533636818917137886]
  phase_lower := by decide +kernel
  phase_upper := by decide +kernel
  accepted := by decide +kernel

def leaf1666 : Leaf 80 where
  rectangle := ⟨(5/16),(501/1600),(2019/3200),(253/400)⟩
  data := momentData0110
  roots := ![612654551605680463885,1087606055327934409,1457262632440170234327,5147850347080766252,6533636477673298317]
  phase_lower := by decide +kernel
  phase_upper := by decide +kernel
  accepted := by decide +kernel

def leaf1667 : Leaf 80 where
  rectangle := ⟨(5/16),(501/1600),(1007/1600),(2019/3200)⟩
  data := momentData0110
  roots := ![641175774550147681688,991920931253035077,1457287228863132818327,5147850347080766252,6533636477673298317]
  phase_lower := by decide +kernel
  phase_upper := by decide +kernel
  accepted := by decide +kernel

def leaf1668 : Leaf 80 where
  rectangle := ⟨(501/1600),(251/800),(2009/3200),(1007/1600)⟩
  data := momentData0110
  roots := ![687319707939633014799,976347283289375988,1457376172778793385324,5147731326913585491,6533636818917137886]
  phase_lower := by decide +kernel
  phase_upper := by decide +kernel
  accepted := by decide +kernel

def leaf1669 : Leaf 80 where
  rectangle := ⟨(501/1600),(251/800),(501/800),(2009/3200)⟩
  data := momentData0110
  roots := ![716989758983850362777,858548576198461692,1457397202957452739594,5147731326913585491,6533636818917137886]
  phase_lower := by decide +kernel
  phase_upper := by decide +kernel
  accepted := by decide +kernel

def leaf1670 : Leaf 80 where
  rectangle := ⟨(5/16),(501/1600),(2009/3200),(1007/1600)⟩
  data := momentData0110
  roots := ![670114314820255825336,896057706720845854,1457310048579215037759,5147850347080766252,6533636477673298317]
  phase_lower := by decide +kernel
  phase_upper := by decide +kernel
  accepted := by decide +kernel

def leaf1671 : Leaf 80 where
  rectangle := ⟨(1001/3200),(501/1600),(501/800),(2009/3200)⟩
  data := momentData0110
  roots := ![684829052908699356316,476138872130955759,1457330437691065906942,5147786919876828888,6533636474557282399]
  phase_lower := by decide +kernel
  phase_upper := by decide +kernel
  accepted := by decide +kernel

def leaf1672 : Leaf 80 where
  rectangle := ⟨(5/16),(1001/3200),(4013/6400),(2009/3200)⟩
  data := momentData0110
  roots := ![641068113588283741500,441276211549001546,1449004924754007818012,5147846327310527726,6533636305223218464]
  phase_lower := by decide +kernel
  phase_upper := by decide +kernel
  accepted := by decide +kernel

def leaf1673 : Leaf 80 where
  rectangle := ⟨(5/16),(1001/3200),(501/800),(4013/6400)⟩
  data := momentData0110
  roots := ![655764220780537059116,398394506121611718,1449009894949946767002,5147846327310527726,6533636305223218464]
  phase_lower := by decide +kernel
  phase_upper := by decide +kernel
  accepted := by decide +kernel

def leaf1674 : Leaf 80 where
  rectangle := ⟨(503/1600),(63/200),(1999/3200),(501/800)⟩
  data := momentData0110
  roots := ![782849222581966714512,814439150231027126,1457549887623778928268,5147490421109305299,6533637511679260313]
  phase_lower := by decide +kernel
  phase_upper := by decide +kernel
  accepted := by decide +kernel

def leaf1675 : Leaf 80 where
  rectangle := ⟨(503/1600),(63/200),(997/1600),(1999/3200)⟩
  data := momentData0110
  roots := ![813987732006336013681,652325834006815860,1457567281472883758729,5147490421109305299,6533637511679260313]
  phase_lower := by decide +kernel
  phase_upper := by decide +kernel
  accepted := by decide +kernel

def leaf1676 : Leaf 80 where
  rectangle := ⟨(251/800),(503/1600),(1999/3200),(501/800)⟩
  data := momentData0110
  roots := ![764946520640005245353,777422264639567042,1457482953026681968285,5147611353490958868,6533637163576725544]
  phase_lower := by decide +kernel
  phase_upper := by decide +kernel
  accepted := by decide +kernel

def leaf1677 : Leaf 80 where
  rectangle := ⟨(251/800),(503/1600),(997/1600),(1999/3200)⟩
  data := momentData0110
  roots := ![795770436541753817974,637309724606453279,1457500340459756379538,5147611353490958868,6533637163576725544]
  phase_lower := by decide +kernel
  phase_upper := by decide +kernel
  accepted := by decide +kernel

def leaf1678 : Leaf 80 where
  rectangle := ⟨(503/1600),(63/200),(1989/3200),(997/1600)⟩
  data := momentData0110
  roots := ![845547828208463421403,489957829550755784,1457582822589712636685,5147490421109305299,6533637511679260313]
  phase_lower := by decide +kernel
  phase_upper := by decide +kernel
  accepted := by decide +kernel

def leaf1679 : Leaf 80 where
  rectangle := ⟨(503/1600),(63/200),(31/50),(1989/3200)⟩
  data := momentData0110
  roots := ![877530472607754571579,327342374751343897,1457596492597815356418,5147490421109305299,6533637511679260313]
  phase_lower := by decide +kernel
  phase_upper := by decide +kernel
  accepted := by decide +kernel

def leaf1680 : Leaf 80 where
  rectangle := ⟨(201/640),(503/1600),(1989/3200),(997/1600)⟩
  data := momentData0110
  roots := ![812538696093616886486,169379485882279260,1457515187115117179825,5147546906507779023,6533637160397799391]
  phase_lower := by decide +kernel
  phase_upper := by decide +kernel
  accepted := by decide +kernel

def leaf1681 : Leaf 80 where
  rectangle := ⟨(251/800),(201/640),(1989/3200),(997/1600)⟩
  data := momentData0110
  roots := ![803300885270040381103,173526964163693980,1457481865471514071776,5147607268819802186,6533636987655203442]
  phase_lower := by decide +kernel
  phase_upper := by decide +kernel
  accepted := by decide +kernel

def leaf1682 : Leaf 80 where
  rectangle := ⟨(201/640),(503/1600),(3973/6400),(1989/3200)⟩
  data := momentData0110
  roots := ![807995617772017388044,17411793000084519,1449202754316396082770,5147546906507779023,6533637160397799391]
  phase_lower := by decide +kernel
  phase_upper := by decide +kernel
  accepted := by decide +kernel

def leaf1683 : Leaf 80 where
  rectangle := ⟨(201/640),(503/1600),(31/50),(3973/6400)⟩
  data := momentData0110
  roots := ![823927213161528785933,-5476608742721679,1449205866925179941015,5147546906507779023,6533637160397799391]
  phase_lower := by decide +kernel
  phase_upper := by decide +kernel
  accepted := by decide +kernel

def leaf1684 : Leaf 80 where
  rectangle := ⟨(251/800),(201/640),(3973/6400),(1989/3200)⟩
  data := momentData0110
  roots := ![798694868367593989949,33451119913603262,1449169649717639150379,5147607268819802186,6533636987655203442]
  phase_lower := by decide +kernel
  phase_upper := by decide +kernel
  accepted := by decide +kernel

def leaf1685 : Leaf 80 where
  rectangle := ⟨(251/800),(201/640),(31/50),(3973/6400)⟩
  data := momentData0110
  roots := ![814547923560064712406,-3257105999197501,1449172761546340978204,5147607268819802186,6533636987655203442]
  phase_lower := by decide +kernel
  phase_upper := by decide +kernel
  accepted := by decide +kernel

def leaf1686 : Leaf 80 where
  rectangle := ⟨(501/1600),(251/800),(1999/3200),(501/800)⟩
  data := momentData0110
  roots := ![747079259527690716123,740547108776444947,1457416417999475953102,5147731326913585491,6533636818917137886]
  phase_lower := by decide +kernel
  phase_upper := by decide +kernel
  accepted := by decide +kernel

def leaf1687 : Leaf 80 where
  rectangle := ⟨(1003/3200),(251/800),(997/1600),(1999/3200)⟩
  data := momentData0110
  roots := ![763066108487749270092,296413740368180767,1457433129498757032550,5147667391343016151,6533636815769851879]
  phase_lower := by decide +kernel
  phase_upper := by decide +kernel
  accepted := by decide +kernel

def leaf1688 : Leaf 80 where
  rectangle := ⟨(501/1600),(1003/3200),(3993/6400),(1999/3200)⟩
  data := momentData0110
  roots := ![718393977319347416189,281392314320039678,1449088940552076461753,5147727274791184219,6533636644738229180]
  phase_lower := by decide +kernel
  phase_upper := by decide +kernel
  accepted := by decide +kernel

def leaf1689 : Leaf 80 where
  rectangle := ⟨(501/1600),(1003/3200),(997/1600),(3993/6400)⟩
  data := momentData0110
  roots := ![733667336109286102494,227461994813098005,1449092990877425579874,5147727274791184219,6533636644738229180]
  phase_lower := by decide +kernel
  phase_upper := by decide +kernel
  accepted := by decide +kernel

def leaf1690 : Leaf 80 where
  rectangle := ⟨(1001/3200),(501/1600),(4003/6400),(501/800)⟩
  data := momentData0110
  roots := ![679359959600518564477,372287641931190894,1449047341391355615513,5147786919876828888,6533636474557282399]
  phase_lower := by decide +kernel
  phase_upper := by decide +kernel
  accepted := by decide +kernel

def leaf1691 : Leaf 80 where
  rectangle := ⟨(1001/3200),(501/1600),(1999/3200),(4003/6400)⟩
  data := momentData0110
  roots := ![694344381535550123366,323893923836226372,1449051854010597456873,5147786919876828888,6533636474557282399]
  phase_lower := by decide +kernel
  phase_upper := by decide +kernel
  accepted := by decide +kernel

def leaf1692 : Leaf 80 where
  rectangle := ⟨(5/16),(1001/3200),(4003/6400),(501/800)⟩
  data := momentData0110
  roots := ![670565335550524166273,355478306860980976,1449014636551575589960,5147846327310527726,6533636305223218464]
  phase_lower := by decide +kernel
  phase_upper := by decide +kernel
  accepted := by decide +kernel

def leaf1693 : Leaf 80 where
  rectangle := ⟨(5/16),(1001/3200),(1999/3200),(4003/6400)⟩
  data := momentData0110
  roots := ![685471584468994677120,312528086876303143,1449019148375514122678,5147846327310527726,6533636305223218464]
  phase_lower := by decide +kernel
  phase_upper := by decide +kernel
  accepted := by decide +kernel

def leaf1694 : Leaf 80 where
  rectangle := ⟨(1001/3200),(501/1600),(3993/6400),(1999/3200)⟩
  data := momentData0110
  roots := ![709434073860477939037,275462730255550481,1449056135672261556226,5147786919876828888,6533636474557282399]
  phase_lower := by decide +kernel
  phase_upper := by decide +kernel
  accepted := by decide +kernel

def leaf1695 : Leaf 80 where
  rectangle := ⟨(1001/3200),(501/1600),(997/1600),(3993/6400)⟩
  data := momentData0110
  roots := ![724629161388965909697,226994599798347832,1449060185207877621281,5147786919876828888,6533636474557282399]
  phase_lower := by decide +kernel
  phase_upper := by decide +kernel
  accepted := by decide +kernel

def leaf1696 : Leaf 80 where
  rectangle := ⟨(5/16),(1001/3200),(3993/6400),(1999/3200)⟩
  data := momentData0110
  roots := ![700483093470911584254,269544321435859523,1449023429245800708132,5147846327310527726,6533636305223218464]
  phase_lower := by decide +kernel
  phase_upper := by decide +kernel
  accepted := by decide +kernel

def leaf1697 : Leaf 80 where
  rectangle := ⟨(5/16),(1001/3200),(997/1600),(3993/6400)⟩
  data := momentData0110
  roots := ![715599987851064273290,226527487966164658,1449027477994022463012,5147846327310527726,6533636305223218464]
  phase_lower := by decide +kernel
  phase_upper := by decide +kernel
  accepted := by decide +kernel

def leaf1698 : Leaf 80 where
  rectangle := ⟨(1003/3200),(251/800),(3983/6400),(997/1600)⟩
  data := momentData0110
  roots := ![758171758260914044692,168482227718805554,1449129713024419433363,5147667391343016151,6533636815769851879]
  phase_lower := by decide +kernel
  phase_upper := by decide +kernel
  accepted := by decide +kernel

def leaf1699 : Leaf 80 where
  rectangle := ⟨(1003/3200),(251/800),(1989/3200),(3983/6400)⟩
  data := momentData0110
  roots := ![773734665140703279810,108991416637489231,1449133296398839379552,5147667391343016151,6533636815769851879]
  phase_lower := by decide +kernel
  phase_upper := by decide +kernel
  accepted := by decide +kernel

def leaf1700 : Leaf 80 where
  rectangle := ⟨(501/1600),(1003/3200),(3983/6400),(997/1600)⟩
  data := momentData0110
  roots := ![749046223622205086395,173491464472198167,1449096807911883590036,5147727274791184219,6533636644738229180]
  phase_lower := by decide +kernel
  phase_upper := by decide +kernel
  accepted := by decide +kernel

def leaf1701 : Leaf 80 where
  rectangle := ⟨(501/1600),(1003/3200),(1989/3200),(3983/6400)⟩
  data := momentData0110
  roots := ![764530762890014074820,119481328607248899,1449100390502412010556,5147727274791184219,6533636644738229180]
  phase_lower := by decide +kernel
  phase_upper := by decide +kernel
  accepted := by decide +kernel

def leaf1702 : Leaf 80 where
  rectangle := ⟨(1003/3200),(251/800),(3973/6400),(1989/3200)⟩
  data := momentData0110
  roots := ![789403354539566305943,49457909647181192,1449136644180053316641,5147667391343016151,6533636815769851879]
  phase_lower := by decide +kernel
  phase_upper := by decide +kernel
  accepted := by decide +kernel

def leaf1703 : Leaf 80 where
  rectangle := ⟨(1003/3200),(251/800),(31/50),(3973/6400)⟩
  data := momentData0110
  roots := ![805177947682914423042,-1042082752517296,1449139755230978629352,5147667391343016151,6533636815769851879]
  phase_lower := by decide +kernel
  phase_upper := by decide +kernel
  accepted := by decide +kernel

def leaf1704 : Leaf 80 where
  rectangle := ⟨(501/1600),(1003/3200),(3973/6400),(1989/3200)⟩
  data := momentData0110
  roots := ![780121076287934336024,65432195224037726,1449103737503913526475,5147727274791184219,6533636644738229180]
  phase_lower := by decide +kernel
  phase_upper := by decide +kernel
  accepted := by decide +kernel

def leaf1705 : Leaf 80 where
  rectangle := ⟨(501/1600),(1003/3200),(31/50),(3973/6400)⟩
  data := momentData0110
  roots := ![795817285530077917843,11344675022776515,1449106847779363297304,5147727274791184219,6533636644738229180]
  phase_lower := by decide +kernel
  phase_upper := by decide +kernel
  accepted := by decide +kernel

def leaf1706 : Leaf 80 where
  rectangle := ⟨(1001/3200),(501/1600),(3983/6400),(997/1600)⟩
  data := momentData0110
  roots := ![739929768288458023635,178490073501460427,1449064001456654660899,5147786919876828888,6533636474557282399]
  phase_lower := by decide +kernel
  phase_upper := by decide +kernel
  accepted := by decide +kernel

def leaf1707 : Leaf 80 where
  rectangle := ⟨(1001/3200),(501/1600),(1989/3200),(3983/6400)⟩
  data := momentData0110
  roots := ![755336018075774278062,129949694828250944,1449067583265611793822,5147786919876828888,6533636474557282399]
  phase_lower := by decide +kernel
  phase_upper := by decide +kernel
  accepted := by decide +kernel

def leaf1708 : Leaf 80 where
  rectangle := ⟨(5/16),(1001/3200),(3983/6400),(997/1600)⟩
  data := momentData0110
  roots := ![730822392259672856409,183478066051047435,1449031293459445818531,5147846327310527726,6533636305223218464]
  phase_lower := by decide +kernel
  phase_upper := by decide +kernel
  accepted := by decide +kernel

def leaf1709 : Leaf 80 where
  rectangle := ⟨(5/16),(1001/3200),(1989/3200),(3983/6400)⟩
  data := momentData0110
  roots := ![746150430697983889532,140396537430667167,1449034874489147324772,5147846327310527726,6533636305223218464]
  phase_lower := by decide +kernel
  phase_upper := by decide +kernel
  accepted := by decide +kernel

def leaf1710 : Leaf 80 where
  rectangle := ⟨(1001/3200),(501/1600),(3973/6400),(1989/3200)⟩
  data := momentData0110
  roots := ![770848033612698080194,81374009667392294,1449070929489709310165,5147786919876828888,6533636474557282399]
  phase_lower := by decide +kernel
  phase_upper := by decide +kernel
  accepted := by decide +kernel

def leaf1711 : Leaf 80 where
  rectangle := ⟨(1001/3200),(501/1600),(31/50),(3973/6400)⟩
  data := momentData0110
  roots := ![786465937101555196807,32763566331583056,1449074038991979974715,5147786919876828888,6533636474557282399]
  phase_lower := by decide +kernel
  phase_upper := by decide +kernel
  accepted := by decide +kernel

def leaf1712 : Leaf 80 where
  rectangle := ⟨(5/16),(1001/3200),(3973/6400),(1989/3200)⟩
  data := momentData0110
  roots := ![761584226513857538451,97283386000464313,1449038219938144707789,5147846327310527726,6533636305223218464]
  phase_lower := by decide +kernel
  phase_upper := by decide +kernel
  accepted := by decide +kernel

def leaf1713 : Leaf 80 where
  rectangle := ⟨(5/16),(1001/3200),(31/50),(3973/6400)⟩
  data := momentData0110
  roots := ![777123902397346259937,54139097810045451,1449041328669528168462,5147846327310527726,6533636305223218464]
  phase_lower := by decide +kernel
  phase_upper := by decide +kernel
  accepted := by decide +kernel

def leaf1714 : Leaf 80 where
  rectangle := ⟨(499/1600),(5/16),(2019/3200),(253/400)⟩
  data := momentData0110
  roots := ![596108131515203346910,964383799484859380,1457196917544357249220,5147968419673065987,6533636139818007801]
  phase_lower := by decide +kernel
  phase_upper := by decide +kernel
  accepted := by decide +kernel

def leaf1715 : Leaf 80 where
  rectangle := ⟨(999/3200),(5/16),(1007/1600),(2019/3200)⟩
  data := momentData0110
  roots := ![609558008146940920206,568523951912650513,1457220910325489272998,5147905497801853166,6533636136732984430]
  phase_lower := by decide +kernel
  phase_upper := by decide +kernel
  accepted := by decide +kernel

def leaf1716 : Leaf 80 where
  rectangle := ⟨(499/1600),(999/3200),(4033/6400),(2019/3200)⟩
  data := momentData0110
  roots := ![566704444615708548626,513973588237745980,1448917676476537884300,5147964432059138060,6533635969082972254]
  phase_lower := by decide +kernel
  phase_upper := by decide +kernel
  accepted := by decide +kernel

def leaf1717 : Leaf 80 where
  rectangle := ⟨(499/1600),(999/3200),(1007/1600),(4033/6400)⟩
  data := momentData0110
  roots := ![580825831495270812699,482039405091907055,1448923547444034945867,5147964432059138060,6533635969082972254]
  phase_lower := by decide +kernel
  phase_upper := by decide +kernel
  accepted := by decide +kernel

def leaf1718 : Leaf 80 where
  rectangle := ⟨(997/3200),(499/1600),(4043/6400),(253/400)⟩
  data := momentData0110
  roots := ![530629313549252813804,517906811934713437,1448872863827625684824,5148023130789006405,6533635802270036472]
  phase_lower := by decide +kernel
  phase_upper := by decide +kernel
  accepted := by decide +kernel

def leaf1719 : Leaf 80 where
  rectangle := ⟨(997/3200),(499/1600),(2019/3200),(4043/6400)⟩
  data := momentData0110
  roots := ![544464315942232481445,491406798637967549,1448879177880023373380,5148023130789006405,6533635802270036472]
  phase_lower := by decide +kernel
  phase_upper := by decide +kernel
  accepted := by decide +kernel

def leaf1720 : Leaf 80 where
  rectangle := ⟨(249/800),(997/3200),(4043/6400),(253/400)⟩
  data := momentData0110
  roots := ![522492215657007541810,458175642451670465,1448840557214197192751,5148081594696491182,6533635636290754074]
  phase_lower := by decide +kernel
  phase_upper := by decide +kernel
  accepted := by decide +kernel

def leaf1721 : Leaf 80 where
  rectangle := ⟨(249/800),(997/3200),(2019/3200),(4043/6400)⟩
  data := momentData0110
  roots := ![536249456577801762189,437042387228473061,1448846870451676992804,5148081594696491182,6533635636290754074]
  phase_lower := by decide +kernel
  phase_upper := by decide +kernel
  accepted := by decide +kernel

def leaf1722 : Leaf 80 where
  rectangle := ⟨(997/3200),(499/1600),(4033/6400),(2019/3200)⟩
  data := momentData0110
  roots := ![558403511178485133724,464882674729016428,1448885270597266950320,5148023130789006405,6533635802270036472]
  phase_lower := by decide +kernel
  phase_upper := by decide +kernel
  accepted := by decide +kernel

def leaf1723 : Leaf 80 where
  rectangle := ⟨(997/3200),(499/1600),(1007/1600),(4033/6400)⟩
  data := momentData0110
  roots := ![572447030952795329341,438334724008351756,1448891140754354570216,5148023130789006405,6533635802270036472]
  phase_lower := by decide +kernel
  phase_upper := by decide +kernel
  accepted := by decide +kernel

def leaf1724 : Leaf 80 where
  rectangle := ⟨(249/800),(997/3200),(4033/6400),(2019/3200)⟩
  data := momentData0110
  roots := ![550110876302549480483,415889396009382078,1448852962357431292791,5148081594696491182,6533635636290754074]
  phase_lower := by decide +kernel
  phase_upper := by decide +kernel
  accepted := by decide +kernel

def leaf1725 : Leaf 80 where
  rectangle := ⟨(249/800),(997/3200),(1007/1600),(4033/6400)⟩
  data := momentData0110
  roots := ![564076606992083382940,394716894050032751,1448858831706514727346,5148081594696491182,6533635636290754074]
  phase_lower := by decide +kernel
  phase_upper := by decide +kernel
  accepted := by decide +kernel

def leaf1726 : Leaf 80 where
  rectangle := ⟨(999/3200),(5/16),(4023/6400),(1007/1600)⟩
  data := momentData0110
  roots := ![603516822503807472420,488467731855202433,1448961699968632224523,5147905497801853166,6533636136732984430]
  phase_lower := by decide +kernel
  phase_upper := by decide +kernel
  accepted := by decide +kernel

def leaf1727 : Leaf 80 where
  rectangle := ⟨(999/3200),(5/16),(2009/3200),(4023/6400)⟩
  data := momentData0110
  roots := ![617925247808063474123,451072763277635334,1448967122965992901220,5147905497801853166,6533636136732984430]
  phase_lower := by decide +kernel
  phase_upper := by decide +kernel
  accepted := by decide +kernel

end Erdos513.Certificates.ArithmeticA8Data
