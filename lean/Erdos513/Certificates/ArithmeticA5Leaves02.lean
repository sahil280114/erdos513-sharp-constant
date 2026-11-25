import Erdos513.Certificates.ArithmeticA5Moments02
import Erdos513.Certificates.ArithmeticA5Moments03

/- Original A5 integer rows with proposed endpoint enclosures. All proof
fields below are checked in the Lean kernel; no external computation is trusted. -/
set_option maxHeartbeats 0
set_option maxRecDepth 300000
set_option Elab.async false

namespace Erdos513.Certificates.ArithmeticA5Data
open ArithmeticA5Certificate ArithmeticRows EndpointInterval
open ArithmeticGroupedMoments

def leaf0128 : Leaf 80 where
  rectangle := ⟨(3/25),(1/8),(59/80),(3/4)⟩
  data := momentData0036
  roots := ![2879897729370019703118,0,6816960052953090438352,887116480356642,19910148015252383028]
  phase_lower := by decide +kernel
  phase_upper := by decide +kernel
  accepted := by decide +kernel

def leaf0129 : Leaf 80 where
  rectangle := ⟨(3/25),(1/8),(29/40),(59/80)⟩
  data := momentData0036
  roots := ![1740982120622071702919,484644731352147763650,6816960052953090438352,887116480356642,19910148015252383028]
  phase_lower := by decide +kernel
  phase_upper := by decide +kernel
  accepted := by decide +kernel

def leaf0130 : Leaf 80 where
  rectangle := ⟨(1/8),(13/100),(57/80),(23/32)⟩
  data := momentData0038
  roots := ![735529080628159028522,441470555987460899009,6707561559701876382180,982220882949067,19633823064216692315]
  phase_lower := by decide +kernel
  phase_upper := by decide +kernel
  accepted := by decide +kernel

def leaf0131 : Leaf 80 where
  rectangle := ⟨(1/8),(13/100),(23/32),(29/40)⟩
  data := momentData0038
  roots := ![1198234041599020848950,101383430576663760077,6707561559701876382180,982220882949067,19633823064216692315]
  phase_lower := by decide +kernel
  phase_upper := by decide +kernel
  accepted := by decide +kernel

def leaf0132 : Leaf 80 where
  rectangle := ⟨(51/400),(13/100),(113/160),(57/80)⟩
  data := momentData0039
  roots := ![1000282060375823908983,113659471685660448675,6540398446942166111382,9034168682166716490,19421383456848937258]
  phase_lower := by decide +kernel
  phase_upper := by decide +kernel
  accepted := by decide +kernel

def leaf0133 : Leaf 80 where
  rectangle := ⟨(51/400),(13/100),(7/10),(113/160)⟩
  data := momentData0039
  roots := ![574886129274490728683,491889546212319648368,6540398446942166111382,9034168682166716490,19421383456848937258]
  phase_lower := by decide +kernel
  phase_upper := by decide +kernel
  accepted := by decide +kernel

def leaf0134 : Leaf 80 where
  rectangle := ⟨(1/8),(51/400),(7/10),(113/160)⟩
  data := momentData0039
  roots := ![464377331097670164523,489508914848511695442,6540399750843887964431,9034180660150191466,19421383474934754065]
  phase_lower := by decide +kernel
  phase_upper := by decide +kernel
  accepted := by decide +kernel

def leaf0135 : Leaf 80 where
  rectangle := ⟨(1/8),(51/400),(113/160),(57/80)⟩
  data := momentData0039
  roots := ![989492278805420699153,111371957808971802914,6540399750843887964431,9034180660150191466,19421383474934754065]
  phase_lower := by decide +kernel
  phase_upper := by decide +kernel
  accepted := by decide +kernel

def leaf0136 : Leaf 80 where
  rectangle := ⟨(3/25),(1/8),(57/80),(29/40)⟩
  data := momentData0037
  roots := ![2028163301172603157588,231295374165299016206,6518264126425822895799,169417581169401,19163465890434460383]
  phase_lower := by decide +kernel
  phase_upper := by decide +kernel
  accepted := by decide +kernel

def leaf0137 : Leaf 80 where
  rectangle := ⟨(3/25),(1/8),(7/10),(113/160)⟩
  data := momentData0037
  roots := ![908799568247597211335,887889369668582485173,6518264126425822895799,169417581169401,19163465890434460383]
  phase_lower := by decide +kernel
  phase_upper := by decide +kernel
  accepted := by decide +kernel

def leaf0138 : Leaf 80 where
  rectangle := ⟨(3/25),(1/8),(113/160),(57/80)⟩
  data := momentData0037
  roots := ![539210596842430751426,499197703920184083766,6518264126425822895799,169417581169401,19163465890434460383]
  phase_lower := by decide +kernel
  phase_upper := by decide +kernel
  accepted := by decide +kernel

def leaf0139 : Leaf 80 where
  rectangle := ⟨(11/80),(7/50),(111/160),(7/10)⟩
  data := momentData0042
  roots := ![1471338233803159976493,0,5731541691863499333291,65996374507894119606,17871840960261451229]
  phase_lower := by decide +kernel
  phase_upper := by decide +kernel
  accepted := by decide +kernel

def leaf0140 : Leaf 80 where
  rectangle := ⟨(11/80),(7/50),(11/16),(111/160)⟩
  data := momentData0042
  roots := ![1000355261084688230994,106250704871260470691,5731541691863499333291,65996374507894119606,17871840960261451229]
  phase_lower := by decide +kernel
  phase_upper := by decide +kernel
  accepted := by decide +kernel

def leaf0141 : Leaf 80 where
  rectangle := ⟨(27/200),(11/80),(111/160),(7/10)⟩
  data := momentData0042
  roots := ![1440858770770422447433,0,5731548602362496709520,65996376641234324082,17871840981526477861]
  phase_lower := by decide +kernel
  phase_upper := by decide +kernel
  accepted := by decide +kernel

def leaf0142 : Leaf 80 where
  rectangle := ⟨(27/200),(11/80),(11/16),(111/160)⟩
  data := momentData0042
  roots := ![938205253520441073018,102712570417158685735,5731548602362496709520,65996376641234324082,17871840981526477861]
  phase_lower := by decide +kernel
  phase_upper := by decide +kernel
  accepted := by decide +kernel

def leaf0143 : Leaf 80 where
  rectangle := ⟨(11/80),(7/50),(109/160),(11/16)⟩
  data := momentData0043
  roots := ![905590867705990506680,92134232319448257228,5203142608846252131234,98276422309061180981,16933069333081503450]
  phase_lower := by decide +kernel
  phase_upper := by decide +kernel
  accepted := by decide +kernel

def leaf0144 : Leaf 80 where
  rectangle := ⟨(11/80),(7/50),(27/40),(109/160)⟩
  data := momentData0043
  roots := ![1086085055934536173117,353851287877490175159,5203142608846252131234,98276422309061180981,16933069333081503450]
  phase_lower := by decide +kernel
  phase_upper := by decide +kernel
  accepted := by decide +kernel

def leaf0145 : Leaf 80 where
  rectangle := ⟨(27/200),(11/80),(109/160),(11/16)⟩
  data := momentData0043
  roots := ![852957975263464858872,88224867496671965801,5203152086014580624284,98276419235994260140,16933069349945531916]
  phase_lower := by decide +kernel
  phase_upper := by decide +kernel
  accepted := by decide +kernel

def leaf0146 : Leaf 80 where
  rectangle := ⟨(27/200),(11/80),(27/40),(109/160)⟩
  data := momentData0043
  roots := ![907099234050477749413,349848387861699260382,5203152086014580624284,98276419235994260140,16933069349945531916]
  phase_lower := by decide +kernel
  phase_upper := by decide +kernel
  accepted := by decide +kernel

def leaf0147 : Leaf 80 where
  rectangle := ⟨(53/400),(27/200),(111/160),(7/10)⟩
  data := momentData0042
  roots := ![1410902775609499427065,0,5731555139425573672931,65996378598349290137,17871841000911131879]
  phase_lower := by decide +kernel
  phase_upper := by decide +kernel
  accepted := by decide +kernel

def leaf0148 : Leaf 80 where
  rectangle := ⟨(53/400),(27/200),(11/16),(111/160)⟩
  data := momentData0042
  roots := ![903922569677320215432,99300136355869310901,5731555139425573672931,65996378598349290137,17871841000911131879]
  phase_lower := by decide +kernel
  phase_upper := by decide +kernel
  accepted := by decide +kernel

def leaf0149 : Leaf 80 where
  rectangle := ⟨(13/100),(53/400),(111/160),(7/10)⟩
  data := momentData0044
  roots := ![953617313620451972684,112285420677745090664,5700642689164209050287,65726387523923846955,17877860801761647707]
  phase_lower := by decide +kernel
  phase_upper := by decide +kernel
  accepted := by decide +kernel

def leaf0150 : Leaf 80 where
  rectangle := ⟨(13/100),(53/400),(11/16),(111/160)⟩
  data := momentData0044
  roots := ![1143751654134392485086,443784663221471826480,5700642689164209050287,65726387523923846955,17877860801761647707]
  phase_lower := by decide +kernel
  phase_upper := by decide +kernel
  accepted := by decide +kernel

def leaf0151 : Leaf 80 where
  rectangle := ⟨(53/400),(27/200),(109/160),(11/16)⟩
  data := momentData0043
  roots := ![811271773715226905204,84454596919494253178,5203161051045363789773,98276416357794776746,16933069365318346158]
  phase_lower := by decide +kernel
  phase_upper := by decide +kernel
  accepted := by decide +kernel

def leaf0152 : Leaf 80 where
  rectangle := ⟨(53/400),(27/200),(27/40),(109/160)⟩
  data := momentData0043
  roots := ![731326025774322761701,345987945521278227181,5203161051045363789773,98276416357794776746,16933069365318346158]
  phase_lower := by decide +kernel
  phase_upper := by decide +kernel
  accepted := by decide +kernel

def leaf0153 : Leaf 80 where
  rectangle := ⟨(13/100),(53/400),(109/160),(11/16)⟩
  data := momentData0043
  roots := ![770327560489227440935,80820901235337852183,5203169522729869114057,98276413665173835060,16933069379307251920]
  phase_lower := by decide +kernel
  phase_upper := by decide +kernel
  accepted := by decide +kernel

def leaf0154 : Leaf 80 where
  rectangle := ⟨(13/100),(53/400),(27/40),(109/160)⟩
  data := momentData0043
  roots := ![558765431106071209982,342267379911926108507,5203169522729869114057,98276413665173835060,16933069379307251920]
  phase_lower := by decide +kernel
  phase_upper := by decide +kernel
  accepted := by decide +kernel

def leaf0155 : Leaf 80 where
  rectangle := ⟨(11/80),(7/50),(107/160),(27/40)⟩
  data := momentData0046
  roots := ![702150034334956190156,59885315834055844652,3534158236593639289248,204748202501943248681,14360274941753314326]
  phase_lower := by decide +kernel
  phase_upper := by decide +kernel
  accepted := by decide +kernel

def leaf0156 : Leaf 80 where
  rectangle := ⟨(11/80),(7/50),(53/80),(107/160)⟩
  data := momentData0046
  roots := ![841339210692642980956,223617522557158780402,3534158236593639289248,204748202501943248681,14360274941753314326]
  phase_lower := by decide +kernel
  phase_upper := by decide +kernel
  accepted := by decide +kernel

def leaf0157 : Leaf 80 where
  rectangle := ⟨(27/200),(11/80),(107/160),(27/40)⟩
  data := momentData0046
  roots := ![633840854932691445998,55155661911929469510,3534174081497527696805,204748192296974695824,14360274939946779335]
  phase_lower := by decide +kernel
  phase_upper := by decide +kernel
  accepted := by decide +kernel

def leaf0158 : Leaf 80 where
  rectangle := ⟨(27/200),(11/80),(53/80),(107/160)⟩
  data := momentData0046
  roots := ![680148167188064054873,218817341625931507695,3534174081497527696805,204748192296974695824,14360274939946779335]
  phase_lower := by decide +kernel
  phase_upper := by decide +kernel
  accepted := by decide +kernel

def leaf0159 : Leaf 80 where
  rectangle := ⟨(11/80),(7/50),(21/32),(53/80)⟩
  data := momentData0047
  roots := ![477786969389049904915,50726068114918306448,1712341954528609163060,289439604531542750726,11485980198837795786]
  phase_lower := by decide +kernel
  phase_upper := by decide +kernel
  accepted := by decide +kernel

def leaf0160 : Leaf 80 where
  rectangle := ⟨(11/80),(7/50),(13/20),(21/32)⟩
  data := momentData0047
  roots := ![570911214845151124956,185804085724763108287,1712341954528609163060,289439604531542750726,11485980198837795786]
  phase_lower := by decide +kernel
  phase_upper := by decide +kernel
  accepted := by decide +kernel

def leaf0161 : Leaf 80 where
  rectangle := ⟨(27/200),(11/80),(21/32),(53/80)⟩
  data := momentData0048
  roots := ![413492676520147403439,24711725591651616013,1387749007686747963716,322202553855822256715,11663747775553708566]
  phase_lower := by decide +kernel
  phase_upper := by decide +kernel
  accepted := by decide +kernel

def leaf0162 : Leaf 80 where
  rectangle := ⟨(27/200),(11/80),(13/20),(21/32)⟩
  data := momentData0048
  roots := ![494869423636961707526,86613857072915902735,1387749007686747963716,322202553855822256715,11663747775553708566]
  phase_lower := by decide +kernel
  phase_upper := by decide +kernel
  accepted := by decide +kernel

def leaf0163 : Leaf 80 where
  rectangle := ⟨(53/400),(27/200),(107/160),(27/40)⟩
  data := momentData0046
  roots := ![575099823263635282200,50594645919417390361,3534189070155841242571,204748182800813973310,14360274938295987376]
  phase_lower := by decide +kernel
  phase_upper := by decide +kernel
  accepted := by decide +kernel

def leaf0164 : Leaf 80 where
  rectangle := ⟨(53/400),(27/200),(53/80),(107/160)⟩
  data := momentData0046
  roots := ![521853210644976509363,214188333542176984015,3534189070155841242571,204748182800813973310,14360274938295987376]
  phase_lower := by decide +kernel
  phase_upper := by decide +kernel
  accepted := by decide +kernel

def leaf0165 : Leaf 80 where
  rectangle := ⟨(13/100),(53/400),(107/160),(27/40)⟩
  data := momentData0046
  roots := ![517421368880660225163,46199206615837155814,3534203233985928968826,204748173975889420000,14360274936789994344]
  phase_lower := by decide +kernel
  phase_upper := by decide +kernel
  accepted := by decide +kernel

def leaf0166 : Leaf 80 where
  rectangle := ⟨(13/100),(53/400),(53/80),(107/160)⟩
  data := momentData0046
  roots := ![366454341063380344428,209727390667094149359,3534203233985928968826,204748173975889420000,14360274936789994344]
  phase_lower := by decide +kernel
  phase_upper := by decide +kernel
  accepted := by decide +kernel

def leaf0167 : Leaf 80 where
  rectangle := ⟨(53/400),(27/200),(21/32),(53/80)⟩
  data := momentData0048
  roots := ![341481245680757851235,19706795971401700332,1387767810156096189215,322202551381652332234,11663747755655752282]
  phase_lower := by decide +kernel
  phase_upper := by decide +kernel
  accepted := by decide +kernel

def leaf0168 : Leaf 80 where
  rectangle := ⟨(53/400),(27/200),(13/20),(21/32)⟩
  data := momentData0048
  roots := ![371215908648557988602,81576522583590871963,1387767810156096189215,322202551381652332234,11663747755655752282]
  phase_lower := by decide +kernel
  phase_upper := by decide +kernel
  accepted := by decide +kernel

def leaf0169 : Leaf 80 where
  rectangle := ⟨(13/100),(53/400),(13/20),(53/80)⟩
  data := momentData0048
  roots := ![505061848221703732882,98772380531737131035,1387785578001406867011,322202549084117716927,11663747737517326878]
  phase_lower := by decide +kernel
  phase_upper := by decide +kernel
  accepted := by decide +kernel

def leaf0170 : Leaf 80 where
  rectangle := ⟨(51/400),(13/100),(111/160),(7/10)⟩
  data := momentData0049
  roots := ![1365325476811894743543,0,5219562258602768807037,89564771429146352845,16776899749956516755]
  phase_lower := by decide +kernel
  phase_upper := by decide +kernel
  accepted := by decide +kernel

def leaf0171 : Leaf 80 where
  rectangle := ⟨(51/400),(13/100),(11/16),(111/160)⟩
  data := momentData0049
  roots := ![925889875229757424357,106744425263356284790,5219562258602768807037,89564771429146352845,16776899749956516755]
  phase_lower := by decide +kernel
  phase_upper := by decide +kernel
  accepted := by decide +kernel

def leaf0172 : Leaf 80 where
  rectangle := ⟨(1/8),(51/400),(11/16),(111/160)⟩
  data := momentData0049
  roots := ![864490560872447529365,103435810447615375253,5219569878755262409795,89564770121818764801,16776899762413167696]
  phase_lower := by decide +kernel
  phase_upper := by decide +kernel
  accepted := by decide +kernel

def leaf0173 : Leaf 80 where
  rectangle := ⟨(1/8),(51/400),(111/160),(7/10)⟩
  data := momentData0049
  roots := ![1330997657066582611028,0,5219569878755262409795,89564770121818764801,16776899762413167696]
  phase_lower := by decide +kernel
  phase_upper := by decide +kernel
  accepted := by decide +kernel

def leaf0174 : Leaf 80 where
  rectangle := ⟨(51/400),(13/100),(109/160),(11/16)⟩
  data := momentData0050
  roots := ![825229493034515443391,93199670036921431257,4661379458271113863701,133867284607746554736,16068178320196543465]
  phase_lower := by decide +kernel
  phase_upper := by decide +kernel
  accepted := by decide +kernel

def leaf0175 : Leaf 80 where
  rectangle := ⟨(51/400),(13/100),(27/40),(109/160)⟩
  data := momentData0050
  roots := ![989458536651058129365,359463222594078396070,4661379458271113863701,133867284607746554736,16068178320196543465]
  phase_lower := by decide +kernel
  phase_upper := by decide +kernel
  accepted := by decide +kernel

def leaf0176 : Leaf 80 where
  rectangle := ⟨(1/8),(51/400),(27/40),(109/160)⟩
  data := momentData0050
  roots := ![828831832856262900123,355787502712268156451,4661388996379484506473,133867280215412294592,16068178327979763479]
  phase_lower := by decide +kernel
  phase_upper := by decide +kernel
  accepted := by decide +kernel

def leaf0177 : Leaf 80 where
  rectangle := ⟨(1/8),(51/400),(109/160),(11/16)⟩
  data := momentData0050
  roots := ![772027627170271260544,89599970086784814872,4661388996379484506473,133867280215412294592,16068178327979763479]
  phase_lower := by decide +kernel
  phase_upper := by decide +kernel
  accepted := by decide +kernel

def leaf0178 : Leaf 80 where
  rectangle := ⟨(3/25),(1/8),(11/16),(7/10)⟩
  data := momentData0049
  roots := ![1688128533986415461840,201823483098335162234,5219583806596758925218,89564779503285138954,16776899783862739834]
  phase_lower := by decide +kernel
  phase_upper := by decide +kernel
  accepted := by decide +kernel

def leaf0179 : Leaf 80 where
  rectangle := ⟨(3/25),(1/8),(27/40),(11/16)⟩
  data := momentData0050
  roots := ![1271324606134698007112,444556739822046908861,4661406429969186820746,133867284003399475076,16068178341382041136]
  phase_lower := by decide +kernel
  phase_upper := by decide +kernel
  accepted := by decide +kernel

def leaf0180 : Leaf 80 where
  rectangle := ⟨(51/400),(13/100),(107/160),(27/40)⟩
  data := momentData0051
  roots := ![629812626403303259790,64907274201567046691,3011924188095078109222,225723825646309310848,13472289956075826539]
  phase_lower := by decide +kernel
  phase_upper := by decide +kernel
  accepted := by decide +kernel

def leaf0181 : Leaf 80 where
  rectangle := ⟨(51/400),(13/100),(53/80),(107/160)⟩
  data := momentData0051
  roots := ![754757807195228516602,243960960243062702975,3011924188095078109222,225723825646309310848,13472289956075826539]
  phase_lower := by decide +kernel
  phase_upper := by decide +kernel
  accepted := by decide +kernel

def leaf0182 : Leaf 80 where
  rectangle := ⟨(1/8),(51/400),(53/80),(27/40)⟩
  data := momentData0051
  roots := ![1004666646321040471821,302803465499767628702,3011938291735222686291,225723818530811702895,13472289951194373134]
  phase_lower := by decide +kernel
  phase_upper := by decide +kernel
  accepted := by decide +kernel

def leaf0183 : Leaf 80 where
  rectangle := ⟨(1/8),(13/100),(13/20),(53/80)⟩
  data := momentData0048
  roots := ![418489998346107057074,94318159004893072788,1387818168231879745563,322202546955734495003,11663747721011670680]
  phase_lower := by decide +kernel
  phase_upper := by decide +kernel
  accepted := by decide +kernel

def leaf0184 : Leaf 80 where
  rectangle := ⟨(3/25),(1/8),(53/80),(27/40)⟩
  data := momentData0048
  roots := ![687196450823304340524,0,1387847069342560269278,322202543158617194229,11663747692426444979]
  phase_lower := by decide +kernel
  phase_upper := by decide +kernel
  accepted := by decide +kernel

def leaf0185 : Leaf 80 where
  rectangle := ⟨(3/25),(1/8),(13/20),(53/80)⟩
  data := momentData0048
  roots := ![257179387831475649938,85398542055092151631,1387847069342560269278,322202543158617194229,11663747692426444979]
  phase_lower := by decide +kernel
  phase_upper := by decide +kernel
  accepted := by decide +kernel

def leaf0186 : Leaf 80 where
  rectangle := ⟨(11/80),(7/50),(51/80),(103/160)⟩
  data := momentData0054
  roots := ![384260099928857899739,5152681249138296317,328409212507532052494,359545081480876634382,11372133425977373701]
  phase_lower := by decide +kernel
  phase_upper := by decide +kernel
  accepted := by decide +kernel

def leaf0187 : Leaf 80 where
  rectangle := ⟨(11/80),(7/50),(103/160),(13/20)⟩
  data := momentData0054
  roots := ![323021394231089685481,3384981430502689432,328409212507532052494,359545081480876634382,11372133425977373701]
  phase_lower := by decide +kernel
  phase_upper := by decide +kernel
  accepted := by decide +kernel

def leaf0188 : Leaf 80 where
  rectangle := ⟨(27/200),(11/80),(51/80),(13/20)⟩
  data := momentData0053
  roots := ![553732343723128176941,5358454956912778502,389391433897302129285,356221370880161417616,11341476954771386434]
  phase_lower := by decide +kernel
  phase_upper := by decide +kernel
  accepted := by decide +kernel

def leaf0189 : Leaf 80 where
  rectangle := ⟨(27/200),(7/50),(5/8),(51/80)⟩
  data := momentData0053
  roots := ![770273317860668140136,6371188069522357853,389395593104652035938,356221370880161470219,11341476976740325457]
  phase_lower := by decide +kernel
  phase_upper := by decide +kernel
  accepted := by decide +kernel

def leaf0190 : Leaf 80 where
  rectangle := ⟨(13/100),(27/200),(51/80),(13/20)⟩
  data := momentData0053
  roots := ![487601906993818186156,14793342553228099466,389406764772879943946,356221381008827977597,11341476934711427358]
  phase_lower := by decide +kernel
  phase_upper := by decide +kernel
  accepted := by decide +kernel

def leaf0191 : Leaf 80 where
  rectangle := ⟨(13/100),(27/200),(5/8),(51/80)⟩
  data := momentData0053
  roots := ![561931058638082934129,14561595241292584086,389406764772879943946,356221381008827977597,11341476934711427358]
  phase_lower := by decide +kernel
  phase_upper := by decide +kernel
  accepted := by decide +kernel

end Erdos513.Certificates.ArithmeticA5Data
