import Erdos513.Certificates.ArithmeticA3Moments01
import Erdos513.Certificates.ArithmeticA3Moments02

/- Original A3 integer rows with proposed endpoint enclosures. All proof
fields below are checked in the Lean kernel; no external computation is trusted. -/
set_option maxHeartbeats 0
set_option maxRecDepth 300000
set_option Elab.async false

namespace Erdos513.Certificates.ArithmeticA3Data
open ArithmeticA3Certificate ArithmeticRows EndpointInterval
open ArithmeticA2Certificate (MomentData)

def leaf0128 : Leaf 80 where
  rectangle := ⟨(1/10),(11/100),(3/10),(3/8)⟩
  data := momentData0044
  roots := ![70418485406095110736,28332835239139692881,4695315320260656725785,102267416647398380823241,90677264011649124940405]
  phase_lower := by decide +kernel
  phase_upper := by decide +kernel
  accepted := by decide +kernel

def leaf0129 : Leaf 80 where
  rectangle := ⟨(9/100),(1/10),(33/80),(9/20)⟩
  data := momentData0045
  roots := ![117737947130884091953,24742286866335258167,21275175162502545591293,89176006251325052653771,92593038695584918491754]
  phase_lower := by decide +kernel
  phase_upper := by decide +kernel
  accepted := by decide +kernel

def leaf0130 : Leaf 80 where
  rectangle := ⟨(9/100),(1/10),(3/8),(33/80)⟩
  data := momentData0045
  roots := ![117737947130884091953,24742286866335258167,21275175162502545591293,89176006251325052653771,92593038695584918491754]
  phase_lower := by decide +kernel
  phase_upper := by decide +kernel
  accepted := by decide +kernel

def leaf0131 : Leaf 80 where
  rectangle := ⟨(2/25),(9/100),(33/80),(9/20)⟩
  data := momentData0045
  roots := ![105681753638079534531,20122297123615507735,21275362163139071436194,89175976363133772545547,92593038617877746888061]
  phase_lower := by decide +kernel
  phase_upper := by decide +kernel
  accepted := by decide +kernel

def leaf0132 : Leaf 80 where
  rectangle := ⟨(2/25),(9/100),(3/8),(33/80)⟩
  data := momentData0045
  roots := ![105681753638079534531,20122297123615507735,21275362163139071436194,89175976363133772545547,92593038617877746888061]
  phase_lower := by decide +kernel
  phase_upper := by decide +kernel
  accepted := by decide +kernel

def leaf0133 : Leaf 80 where
  rectangle := ⟨(9/100),(1/10),(27/80),(3/8)⟩
  data := momentData0046
  roots := ![91045016210961279380,23644681217876945537,14392766490828781216175,93931165103327289657271,92053109047816412595394]
  phase_lower := by decide +kernel
  phase_upper := by decide +kernel
  accepted := by decide +kernel

def leaf0134 : Leaf 80 where
  rectangle := ⟨(9/100),(1/10),(3/10),(27/80)⟩
  data := momentData0046
  roots := ![91045016210961279380,23644681217876945537,14392766490828781216175,93931165103327289657271,92053109047816412595394]
  phase_lower := by decide +kernel
  phase_upper := by decide +kernel
  accepted := by decide +kernel

def leaf0135 : Leaf 80 where
  rectangle := ⟨(2/25),(9/100),(27/80),(3/8)⟩
  data := momentData0046
  roots := ![81738976671508221843,19450030117919590099,14393622409902623345812,93931150830593697419373,92053109050507492544439]
  phase_lower := by decide +kernel
  phase_upper := by decide +kernel
  accepted := by decide +kernel

def leaf0136 : Leaf 80 where
  rectangle := ⟨(2/25),(9/100),(3/10),(27/80)⟩
  data := momentData0046
  roots := ![81738976671508221843,19450030117919590099,14393622409902623345812,93931150830593697419373,92053109050507492544439]
  phase_lower := by decide +kernel
  phase_upper := by decide +kernel
  accepted := by decide +kernel

def leaf0137 : Leaf 80 where
  rectangle := ⟨(1/10),(3/25),(9/40),(3/10)⟩
  data := momentData0047
  roots := ![98969450369261591067,58903869879326602848,3978808840731955295,104551133332807575082742,89525324777815659685568]
  phase_lower := by decide +kernel
  phase_upper := by decide +kernel
  accepted := by decide +kernel

def leaf0138 : Leaf 80 where
  rectangle := ⟨(1/10),(3/25),(3/20),(9/40)⟩
  data := momentData0047
  roots := ![98969450369261591067,58903869879326602848,3978808840731955295,104551133332807575082742,89525324777815659685568]
  phase_lower := by decide +kernel
  phase_upper := by decide +kernel
  accepted := by decide +kernel

def leaf0139 : Leaf 80 where
  rectangle := ⟨(2/25),(1/10),(9/40),(3/10)⟩
  data := momentData0047
  roots := ![80776984266247878010,39455137087429700347,2053739037714117056,104551193726188029476653,89525323790118692015010]
  phase_lower := by decide +kernel
  phase_upper := by decide +kernel
  accepted := by decide +kernel

def leaf0140 : Leaf 80 where
  rectangle := ⟨(2/25),(1/10),(3/20),(9/40)⟩
  data := momentData0047
  roots := ![80776984266247878010,39455137087429700347,2053739037714117056,104551193726188029476653,89525323790118692015010]
  phase_lower := by decide +kernel
  phase_upper := by decide +kernel
  accepted := by decide +kernel

def leaf0141 : Leaf 80 where
  rectangle := ⟨(2/25),(3/25),0,(3/20)⟩
  data := momentData0048
  roots := ![4803594095229080451222,56090781013645986918,3593025425737144963,102679935151875575370699,86272325778399745299876]
  phase_lower := by decide +kernel
  phase_upper := by decide +kernel
  accepted := by decide +kernel

def leaf0142 : Leaf 80 where
  rectangle := ⟨(63/400),(4/25),(189/320),(3/5)⟩
  data := momentData0053
  roots := ![79366127195989927013,19175482085756525319,47347569520622078396415,64699054533016009578678,85828469113939464281007]
  phase_lower := by decide +kernel
  phase_upper := by decide +kernel
  accepted := by decide +kernel

def leaf0143 : Leaf 80 where
  rectangle := ⟨(63/400),(4/25),(93/160),(189/320)⟩
  data := momentData0053
  roots := ![79366127195989927013,19175482085756525319,47347569520622078396415,64699054533016009578678,85828469113939464281007]
  phase_lower := by decide +kernel
  phase_upper := by decide +kernel
  accepted := by decide +kernel

def leaf0144 : Leaf 80 where
  rectangle := ⟨(31/200),(63/400),(93/160),(3/5)⟩
  data := momentData0053
  roots := ![77153243489797087790,18417331235877325955,47346220009099860029783,64699080710265450012904,85828470443983931935827]
  phase_lower := by decide +kernel
  phase_upper := by decide +kernel
  accepted := by decide +kernel

def leaf0145 : Leaf 80 where
  rectangle := ⟨(31/200),(4/25),(9/16),(93/160)⟩
  data := momentData0052
  roots := ![145762974119812478901,37223854047162890556,44200809932924692624379,69087577782149344712226,87690339185677231525804]
  phase_lower := by decide +kernel
  phase_upper := by decide +kernel
  accepted := by decide +kernel

def leaf0146 : Leaf 80 where
  rectangle := ⟨(3/20),(31/200),(93/160),(3/5)⟩
  data := momentData0054
  roots := ![80050754986837715820,18103905310413719164,51195044836162790671997,60248913490863283501588,83256953650664642656979]
  phase_lower := by decide +kernel
  phase_upper := by decide +kernel
  accepted := by decide +kernel

def leaf0147 : Leaf 80 where
  rectangle := ⟨(3/20),(31/200),(9/16),(93/160)⟩
  data := momentData0053
  roots := ![228090661328560675950,53658978760127336652,47344955917410943229089,64699128237210769249794,85828472801473038099839]
  phase_lower := by decide +kernel
  phase_upper := by decide +kernel
  accepted := by decide +kernel

def leaf0148 : Leaf 80 where
  rectangle := ⟨(31/200),(4/25),(87/160),(9/16)⟩
  data := momentData0055
  roots := ![120831591396735655547,35514376193755244010,35446259069297469909292,82894491895329171453997,91549323525690045744439]
  phase_lower := by decide +kernel
  phase_upper := by decide +kernel
  accepted := by decide +kernel

def leaf0149 : Leaf 80 where
  rectangle := ⟨(31/200),(4/25),(21/40),(87/160)⟩
  data := momentData0055
  roots := ![120831591396735655547,35514376193755244010,35446259069297469909292,82894491895329171453997,91549323525690045744439]
  phase_lower := by decide +kernel
  phase_upper := by decide +kernel
  accepted := by decide +kernel

def leaf0150 : Leaf 80 where
  rectangle := ⟨(3/20),(31/200),(87/160),(9/16)⟩
  data := momentData0055
  roots := ![116633928583588234694,33415641624748277905,35445417257244558442579,82894459131222104107026,91549324851665763595087]
  phase_lower := by decide +kernel
  phase_upper := by decide +kernel
  accepted := by decide +kernel

def leaf0151 : Leaf 80 where
  rectangle := ⟨(3/20),(31/200),(21/40),(87/160)⟩
  data := momentData0055
  roots := ![116633928583588234694,33415641624748277905,35445417257244558442579,82894459131222104107026,91549324851665763595087]
  phase_lower := by decide +kernel
  phase_upper := by decide +kernel
  accepted := by decide +kernel

def leaf0152 : Leaf 80 where
  rectangle := ⟨(29/200),(3/20),(93/160),(3/5)⟩
  data := momentData0056
  roots := ![143535890157740889834,32919892814787075545,44804467369447012664177,64885321460626779137483,86001852403745962387457]
  phase_lower := by decide +kernel
  phase_upper := by decide +kernel
  accepted := by decide +kernel

def leaf0153 : Leaf 80 where
  rectangle := ⟨(29/200),(3/20),(9/16),(93/160)⟩
  data := momentData0056
  roots := ![143535890157740889834,32919892814787075545,44804467369447012664177,64885321460626779137483,86001852403745962387457]
  phase_lower := by decide +kernel
  phase_upper := by decide +kernel
  accepted := by decide +kernel

def leaf0154 : Leaf 80 where
  rectangle := ⟨(7/50),(29/200),(93/160),(3/5)⟩
  data := momentData0056
  roots := ![139395104711111748694,30579165402557889458,44802230417055008993472,64885360077063009940047,86001853928170501299025]
  phase_lower := by decide +kernel
  phase_upper := by decide +kernel
  accepted := by decide +kernel

def leaf0155 : Leaf 80 where
  rectangle := ⟨(7/50),(29/200),(9/16),(93/160)⟩
  data := momentData0056
  roots := ![139395104711111748694,30579165402557889458,44802230417055008993472,64885360077063009940047,86001853928170501299025]
  phase_lower := by decide +kernel
  phase_upper := by decide +kernel
  accepted := by decide +kernel

def leaf0156 : Leaf 80 where
  rectangle := ⟨(29/200),(3/20),(87/160),(9/16)⟩
  data := momentData0057
  roots := ![121069697482248600479,31389191122213812122,45089955870629744221034,69115565153287327947010,86856558117369047878633]
  phase_lower := by decide +kernel
  phase_upper := by decide +kernel
  accepted := by decide +kernel

def leaf0157 : Leaf 80 where
  rectangle := ⟨(29/200),(3/20),(21/40),(87/160)⟩
  data := momentData0057
  roots := ![121069697482248600479,31389191122213812122,45089955870629744221034,69115565153287327947010,86856558117369047878633]
  phase_lower := by decide +kernel
  phase_upper := by decide +kernel
  accepted := by decide +kernel

def leaf0158 : Leaf 80 where
  rectangle := ⟨(7/50),(29/200),(87/160),(9/16)⟩
  data := momentData0057
  roots := ![120934500728094664043,30277420639157683745,45088613767106431528599,69115558008565842354316,86856559532396712112716]
  phase_lower := by decide +kernel
  phase_upper := by decide +kernel
  accepted := by decide +kernel

def leaf0159 : Leaf 80 where
  rectangle := ⟨(7/50),(29/200),(21/40),(87/160)⟩
  data := momentData0057
  roots := ![120934500728094664043,30277420639157683745,45088613767106431528599,69115558008565842354316,86856559532396712112716]
  phase_lower := by decide +kernel
  phase_upper := by decide +kernel
  accepted := by decide +kernel

def leaf0160 : Leaf 80 where
  rectangle := ⟨(3/20),(4/25),(39/80),(21/40)⟩
  data := momentData0058
  roots := ![158646264987490702823,63952896220818234999,26355704819580237612562,88372622232900150862418,91473030616269099460760]
  phase_lower := by decide +kernel
  phase_upper := by decide +kernel
  accepted := by decide +kernel

def leaf0161 : Leaf 80 where
  rectangle := ⟨(3/20),(4/25),(9/20),(39/80)⟩
  data := momentData0058
  roots := ![158646264987490702823,63952896220818234999,26355704819580237612562,88372622232900150862418,91473030616269099460760]
  phase_lower := by decide +kernel
  phase_upper := by decide +kernel
  accepted := by decide +kernel

def leaf0162 : Leaf 80 where
  rectangle := ⟨(7/50),(3/20),(39/80),(21/40)⟩
  data := momentData0058
  roots := ![149856496997939682233,56957628478134749507,26357414539967791911761,88372405465224950777984,91473030188391204870138]
  phase_lower := by decide +kernel
  phase_upper := by decide +kernel
  accepted := by decide +kernel

def leaf0163 : Leaf 80 where
  rectangle := ⟨(7/50),(3/20),(9/20),(39/80)⟩
  data := momentData0058
  roots := ![149856496997939682233,56957628478134749507,26357414539967791911761,88372405465224950777984,91473030188391204870138]
  phase_lower := by decide +kernel
  phase_upper := by decide +kernel
  accepted := by decide +kernel

def leaf0164 : Leaf 80 where
  rectangle := ⟨(27/200),(7/50),(93/160),(3/5)⟩
  data := momentData0060
  roots := ![146866450759516989633,28907175372978306752,45829530658399084232970,64437988705908724838481,86155987009995922819096]
  phase_lower := by decide +kernel
  phase_upper := by decide +kernel
  accepted := by decide +kernel

def leaf0165 : Leaf 80 where
  rectangle := ⟨(27/200),(7/50),(9/16),(93/160)⟩
  data := momentData0060
  roots := ![146866450759516989633,28907175372978306752,45829530658399084232970,64437988705908724838481,86155987009995922819096]
  phase_lower := by decide +kernel
  phase_upper := by decide +kernel
  accepted := by decide +kernel

def leaf0166 : Leaf 80 where
  rectangle := ⟨(13/100),(27/200),(93/160),(3/5)⟩
  data := momentData0060
  roots := ![138848244959610658420,27037365210874433024,45827727169520019022669,64438021728195203538928,86155987794372198357098]
  phase_lower := by decide +kernel
  phase_upper := by decide +kernel
  accepted := by decide +kernel

def leaf0167 : Leaf 80 where
  rectangle := ⟨(13/100),(27/200),(9/16),(93/160)⟩
  data := momentData0060
  roots := ![138848244959610658420,27037365210874433024,45827727169520019022669,64438021728195203538928,86155987794372198357098]
  phase_lower := by decide +kernel
  phase_upper := by decide +kernel
  accepted := by decide +kernel

def leaf0168 : Leaf 80 where
  rectangle := ⟨(27/200),(7/50),(87/160),(9/16)⟩
  data := momentData0061
  roots := ![121063892243114709363,27742301198032530864,37901100305931198017477,74118721788207373239450,89952305651203752666949]
  phase_lower := by decide +kernel
  phase_upper := by decide +kernel
  accepted := by decide +kernel

def leaf0169 : Leaf 80 where
  rectangle := ⟨(27/200),(7/50),(21/40),(87/160)⟩
  data := momentData0061
  roots := ![121063892243114709363,27742301198032530864,37901100305931198017477,74118721788207373239450,89952305651203752666949]
  phase_lower := by decide +kernel
  phase_upper := by decide +kernel
  accepted := by decide +kernel

def leaf0170 : Leaf 80 where
  rectangle := ⟨(13/100),(27/200),(87/160),(9/16)⟩
  data := momentData0059
  roots := ![124830480104681095571,26177289380918896384,44568822026340970860316,64634781218935408094907,85396866871391579046321]
  phase_lower := by decide +kernel
  phase_upper := by decide +kernel
  accepted := by decide +kernel

def leaf0171 : Leaf 80 where
  rectangle := ⟨(13/100),(27/200),(21/40),(87/160)⟩
  data := momentData0059
  roots := ![124830480104681095571,26177289380918896384,44568822026340970860316,64634781218935408094907,85396866871391579046321]
  phase_lower := by decide +kernel
  phase_upper := by decide +kernel
  accepted := by decide +kernel

def leaf0172 : Leaf 80 where
  rectangle := ⟨(1/8),(13/100),(93/160),(3/5)⟩
  data := momentData0062
  roots := ![135742489220747105223,24873412703367869525,45780437261931957962732,65056429727088640091724,86361071519791477129310]
  phase_lower := by decide +kernel
  phase_upper := by decide +kernel
  accepted := by decide +kernel

def leaf0173 : Leaf 80 where
  rectangle := ⟨(1/8),(13/100),(9/16),(93/160)⟩
  data := momentData0062
  roots := ![135742489220747105223,24873412703367869525,45780437261931957962732,65056429727088640091724,86361071519791477129310]
  phase_lower := by decide +kernel
  phase_upper := by decide +kernel
  accepted := by decide +kernel

def leaf0174 : Leaf 80 where
  rectangle := ⟨(3/25),(1/8),(93/160),(3/5)⟩
  data := momentData0062
  roots := ![128772558262936491824,23075033188025996266,45779002589623019442918,65056454829119169186024,86361071991133908665359]
  phase_lower := by decide +kernel
  phase_upper := by decide +kernel
  accepted := by decide +kernel

def leaf0175 : Leaf 80 where
  rectangle := ⟨(3/25),(1/8),(9/16),(93/160)⟩
  data := momentData0062
  roots := ![128772558262936491824,23075033188025996266,45779002589623019442918,65056454829119169186024,86361071991133908665359]
  phase_lower := by decide +kernel
  phase_upper := by decide +kernel
  accepted := by decide +kernel

def leaf0176 : Leaf 80 where
  rectangle := ⟨(1/8),(13/100),(87/160),(9/16)⟩
  data := momentData0063
  roots := ![116307737415193372562,24268167873623743899,36583332426278781309799,74501692749337755847587,90286124474629732730407]
  phase_lower := by decide +kernel
  phase_upper := by decide +kernel
  accepted := by decide +kernel

def leaf0177 : Leaf 80 where
  rectangle := ⟨(1/8),(13/100),(21/40),(87/160)⟩
  data := momentData0063
  roots := ![116307737415193372562,24268167873623743899,36583332426278781309799,74501692749337755847587,90286124474629732730407]
  phase_lower := by decide +kernel
  phase_upper := by decide +kernel
  accepted := by decide +kernel

def leaf0178 : Leaf 80 where
  rectangle := ⟨(3/25),(1/8),(87/160),(9/16)⟩
  data := momentData0063
  roots := ![112336393945563321451,22202242022910263550,36581974254303003334880,74501704559087607564805,90286125243591760998141]
  phase_lower := by decide +kernel
  phase_upper := by decide +kernel
  accepted := by decide +kernel

def leaf0179 : Leaf 80 where
  rectangle := ⟨(3/25),(1/8),(21/40),(87/160)⟩
  data := momentData0063
  roots := ![112336393945563321451,22202242022910263550,36581974254303003334880,74501704559087607564805,90286125243591760998141]
  phase_lower := by decide +kernel
  phase_upper := by decide +kernel
  accepted := by decide +kernel

def leaf0180 : Leaf 80 where
  rectangle := ⟨(13/100),(7/50),(39/80),(21/40)⟩
  data := momentData0064
  roots := ![176195442074936734865,51076350908050607566,22877437231229837851928,88972377033322879891170,92704217875603140962128]
  phase_lower := by decide +kernel
  phase_upper := by decide +kernel
  accepted := by decide +kernel

def leaf0181 : Leaf 80 where
  rectangle := ⟨(13/100),(7/50),(9/20),(39/80)⟩
  data := momentData0064
  roots := ![176195442074936734865,51076350908050607566,22877437231229837851928,88972377033322879891170,92704217875603140962128]
  phase_lower := by decide +kernel
  phase_upper := by decide +kernel
  accepted := by decide +kernel

def leaf0182 : Leaf 80 where
  rectangle := ⟨(3/25),(13/100),(39/80),(21/40)⟩
  data := momentData0064
  roots := ![160297046783918839008,42997008557627242749,22876910067595184533308,88972281718872623776474,92704218011189989098706]
  phase_lower := by decide +kernel
  phase_upper := by decide +kernel
  accepted := by decide +kernel

def leaf0183 : Leaf 80 where
  rectangle := ⟨(3/25),(13/100),(9/20),(39/80)⟩
  data := momentData0064
  roots := ![160297046783918839008,42997008557627242749,22876910067595184533308,88972281718872623776474,92704218011189989098706]
  phase_lower := by decide +kernel
  phase_upper := by decide +kernel
  accepted := by decide +kernel

def leaf0184 : Leaf 80 where
  rectangle := ⟨(3/20),(4/25),(33/80),(9/20)⟩
  data := momentData0066
  roots := ![107787172021433440631,60613397141303720222,25700365928514486546787,93249523017730073144171,89828651724927117690536]
  phase_lower := by decide +kernel
  phase_upper := by decide +kernel
  accepted := by decide +kernel

def leaf0185 : Leaf 80 where
  rectangle := ⟨(3/20),(4/25),(3/8),(33/80)⟩
  data := momentData0066
  roots := ![107787172021433440631,60613397141303720222,25700365928514486546787,93249523017730073144171,89828651724927117690536]
  phase_lower := by decide +kernel
  phase_upper := by decide +kernel
  accepted := by decide +kernel

def leaf0186 : Leaf 80 where
  rectangle := ⟨(7/50),(3/20),(33/80),(9/20)⟩
  data := momentData0066
  roots := ![100880739771088965940,53991990988832204467,25704713921818601735043,93249398135891256485109,89828652836241141671726]
  phase_lower := by decide +kernel
  phase_upper := by decide +kernel
  accepted := by decide +kernel

def leaf0187 : Leaf 80 where
  rectangle := ⟨(7/50),(3/20),(3/8),(33/80)⟩
  data := momentData0066
  roots := ![100880739771088965940,53991990988832204467,25704713921818601735043,93249398135891256485109,89828652836241141671726]
  phase_lower := by decide +kernel
  phase_upper := by decide +kernel
  accepted := by decide +kernel

def leaf0188 : Leaf 80 where
  rectangle := ⟨(7/50),(4/25),(3/10),(3/8)⟩
  data := momentData0065
  roots := ![165213024334247187635,111808831403770278914,21367430896609021952412,97077321583441907091955,90405797651053432705077]
  phase_lower := by decide +kernel
  phase_upper := by decide +kernel
  accepted := by decide +kernel

def leaf0189 : Leaf 80 where
  rectangle := ⟨(13/100),(7/50),(33/80),(9/20)⟩
  data := momentData0067
  roots := ![119491402940654037668,48374280898906208932,21457090065364644877961,92383214721647118163893,91073900661277130557929]
  phase_lower := by decide +kernel
  phase_upper := by decide +kernel
  accepted := by decide +kernel

def leaf0190 : Leaf 80 where
  rectangle := ⟨(13/100),(7/50),(3/8),(33/80)⟩
  data := momentData0067
  roots := ![119491402940654037668,48374280898906208932,21457090065364644877961,92383214721647118163893,91073900661277130557929]
  phase_lower := by decide +kernel
  phase_upper := by decide +kernel
  accepted := by decide +kernel

def leaf0191 : Leaf 80 where
  rectangle := ⟨(3/25),(13/100),(33/80),(9/20)⟩
  data := momentData0067
  roots := ![109351353852048415045,40378349310850030960,21459811207723966334414,92383111780826206146001,91073900734166842400158]
  phase_lower := by decide +kernel
  phase_upper := by decide +kernel
  accepted := by decide +kernel

end Erdos513.Certificates.ArithmeticA3Data
