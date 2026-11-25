import Erdos513.Certificates.ArithmeticA8Moments01
import Erdos513.Certificates.ArithmeticA8Moments02
import Erdos513.Certificates.ArithmeticA8Moments03
import Erdos513.Certificates.ArithmeticA8Moments04
import Erdos513.Certificates.ArithmeticA8Moments05
import Erdos513.Certificates.ArithmeticA8Moments06

/- Original A8 rows, Howe--Huffman--Kohlmeyer--Kruer, Hexagon 2611.00583v1.
AI-assisted certificate generation. Every proof field is kernel checked;
the external arithmetic only proposes witnesses. -/
set_option maxHeartbeats 0
set_option maxRecDepth 300000
set_option Elab.async false

namespace Erdos513.Certificates.ArithmeticA8Data
open ArithmeticA6Certificate ArithmeticRows EndpointInterval
open ArithmeticGroupedMoments

def leaf0896 : Leaf 80 where
  rectangle := ⟨(999/3200),(5/16),(4303/6400),(1077/1600)⟩
  data := momentData0012
  roots := ![104509273167835632778,223983997583763905,119638597339611147,31079587171453934418,16017907148334929066]
  phase_lower := by decide +kernel
  phase_upper := by decide +kernel
  accepted := by decide +kernel

def leaf0897 : Leaf 80 where
  rectangle := ⟨(999/3200),(5/16),(2149/3200),(4303/6400)⟩
  data := momentData0012
  roots := ![120272905639351801112,207968509122056797,119790368015251272,31079587171453934418,16017907148334929066]
  phase_lower := by decide +kernel
  phase_upper := by decide +kernel
  accepted := by decide +kernel

def leaf0898 : Leaf 80 where
  rectangle := ⟨(499/1600),(999/3200),(4303/6400),(1077/1600)⟩
  data := momentData0012
  roots := ![98481544909510395578,356986955513825548,86854794507269037,31079601337794112023,16017906959954506005]
  phase_lower := by decide +kernel
  phase_upper := by decide +kernel
  accepted := by decide +kernel

def leaf0899 : Leaf 80 where
  rectangle := ⟨(499/1600),(999/3200),(2149/3200),(4303/6400)⟩
  data := momentData0012
  roots := ![114150737539980638796,345784835806019635,86945632220600853,31079601337794112023,16017906959954506005]
  phase_lower := by decide +kernel
  phase_upper := by decide +kernel
  accepted := by decide +kernel

def leaf0900 : Leaf 80 where
  rectangle := ⟨(999/3200),(5/16),(4293/6400),(2149/3200)⟩
  data := momentData0012
  roots := ![136193793956295213912,191939342020586664,119940033762463449,31079587171453934418,16017907148334929066]
  phase_lower := by decide +kernel
  phase_upper := by decide +kernel
  accepted := by decide +kernel

def leaf0901 : Leaf 80 where
  rectangle := ⟨(999/3200),(5/16),(67/100),(4293/6400)⟩
  data := momentData0012
  roots := ![152272183836123730084,175896655930768105,120087587027076625,31079587171453934418,16017907148334929066]
  phase_lower := by decide +kernel
  phase_upper := by decide +kernel
  accepted := by decide +kernel

def leaf0902 : Leaf 80 where
  rectangle := ⟨(499/1600),(999/3200),(4293/6400),(2149/3200)⟩
  data := momentData0012
  roots := ![129977145834136783640,334571055736211459,87034928055853287,31079601337794112023,16017906959954506005]
  phase_lower := by decide +kernel
  phase_upper := by decide +kernel
  accepted := by decide +kernel

def leaf0903 : Leaf 80 where
  rectangle := ⟨(499/1600),(999/3200),(67/100),(4293/6400)⟩
  data := momentData0012
  roots := ![145961015990002775960,323345722452376047,87122676884878427,31079601337794112023,16017906959954506005]
  phase_lower := by decide +kernel
  phase_upper := by decide +kernel
  accepted := by decide +kernel

def leaf0904 : Leaf 80 where
  rectangle := ⟨(997/3200),(499/1600),(4303/6400),(1077/1600)⟩
  data := momentData0012
  roots := ![92459827706743957609,489722555713714649,54169292910772004,31079615447470947468,16017906772514554716]
  phase_lower := by decide +kernel
  phase_upper := by decide +kernel
  accepted := by decide +kernel

def leaf0905 : Leaf 80 where
  rectangle := ⟨(997/3200),(499/1600),(2149/3200),(4303/6400)⟩
  data := momentData0012
  roots := ![108034675021220789359,483324176380973722,54199380549484431,31079615447470947468,16017906772514554716]
  phase_lower := by decide +kernel
  phase_upper := by decide +kernel
  accepted := by decide +kernel

def leaf0906 : Leaf 80 where
  rectangle := ⟨(249/800),(997/3200),(4303/6400),(1077/1600)⟩
  data := momentData0013
  roots := ![63579931084512018688,830788150042861295,618492626485695770288,16828215281907482260,12454724979934968521]
  phase_lower := by decide +kernel
  phase_upper := by decide +kernel
  accepted := by decide +kernel

def leaf0907 : Leaf 80 where
  rectangle := ⟨(249/800),(997/3200),(2149/3200),(4303/6400)⟩
  data := momentData0013
  roots := ![61527605655351736743,830542608426336111,618498624112246824993,16828215281907482260,12454724979934968521]
  phase_lower := by decide +kernel
  phase_upper := by decide +kernel
  accepted := by decide +kernel

def leaf0908 : Leaf 80 where
  rectangle := ⟨(997/3200),(499/1600),(4293/6400),(2149/3200)⟩
  data := momentData0013
  roots := ![79964044047280464386,454481323386336740,618532327968695536859,16828173315401938626,12454725163873136836]
  phase_lower := by decide +kernel
  phase_upper := by decide +kernel
  accepted := by decide +kernel

def leaf0909 : Leaf 80 where
  rectangle := ⟨(997/3200),(499/1600),(67/100),(4293/6400)⟩
  data := momentData0013
  roots := ![93151952242123459479,447628038924752161,618538186115034725782,16828173315401938626,12454725163873136836]
  phase_lower := by decide +kernel
  phase_upper := by decide +kernel
  accepted := by decide +kernel

def leaf0910 : Leaf 80 where
  rectangle := ⟨(249/800),(997/3200),(4293/6400),(2149/3200)⟩
  data := momentData0013
  roots := ![74495284597611670273,830293158721899409,618504552026355369788,16828215281907482260,12454724979934968521]
  phase_lower := by decide +kernel
  phase_upper := by decide +kernel
  accepted := by decide +kernel

def leaf0911 : Leaf 80 where
  rectangle := ⟨(249/800),(997/3200),(67/100),(4293/6400)⟩
  data := momentData0013
  roots := ![87595900340091792809,830039799824085434,618510409655216909900,16828215281907482260,12454724979934968521]
  phase_lower := by decide +kernel
  phase_upper := by decide +kernel
  accepted := by decide +kernel

def leaf0912 : Leaf 80 where
  rectangle := ⟨(199/640),(249/800),(4323/6400),(541/800)⟩
  data := momentData0010
  roots := ![103424935210294617068,143974485620308856,96346339143402073,16647828565085327636,17003482046308385685]
  phase_lower := by decide +kernel
  phase_upper := by decide +kernel
  accepted := by decide +kernel

def leaf0913 : Leaf 80 where
  rectangle := ⟨(199/640),(249/800),(2159/3200),(4323/6400)⟩
  data := momentData0010
  roots := ![119620968539234176635,130463290514144074,96461586482232271,16647828565085327636,17003482046308385685]
  phase_lower := by decide +kernel
  phase_upper := by decide +kernel
  accepted := by decide +kernel

def leaf0914 : Leaf 80 where
  rectangle := ⟨(497/1600),(199/640),(4323/6400),(541/800)⟩
  data := momentData0014
  roots := ![74996446821803987744,981977621191920539,22468232516877396,24249963952394191659,16781083657335619831]
  phase_lower := by decide +kernel
  phase_upper := by decide +kernel
  accepted := by decide +kernel

def leaf0915 : Leaf 80 where
  rectangle := ⟨(497/1600),(199/640),(2159/3200),(4323/6400)⟩
  data := momentData0014
  roots := ![72821868466422394904,980792463935885533,22464183603370145,24249963952394191659,16781083657335619831]
  phase_lower := by decide +kernel
  phase_upper := by decide +kernel
  accepted := by decide +kernel

def leaf0916 : Leaf 80 where
  rectangle := ⟨(199/640),(249/800),(4313/6400),(2159/3200)⟩
  data := momentData0016
  roots := ![74177297632911856174,970438167431698344,29828434051701918,30394633862889135989,16140916570024579772]
  phase_lower := by decide +kernel
  phase_upper := by decide +kernel
  accepted := by decide +kernel

def leaf0917 : Leaf 80 where
  rectangle := ⟨(199/640),(249/800),(1077/1600),(4313/6400)⟩
  data := momentData0016
  roots := ![71804913168256601844,969307739731686340,29820646583285844,30394633862889135989,16140916570024579772]
  phase_lower := by decide +kernel
  phase_upper := by decide +kernel
  accepted := by decide +kernel

def leaf0918 : Leaf 80 where
  rectangle := ⟨(497/1600),(199/640),(4313/6400),(2159/3200)⟩
  data := momentData0017
  roots := ![73590455813401414533,945352723691860230,21395881377435612,30380368054130279332,16144228206154044174]
  phase_lower := by decide +kernel
  phase_upper := by decide +kernel
  accepted := by decide +kernel

def leaf0919 : Leaf 80 where
  rectangle := ⟨(497/1600),(199/640),(1077/1600),(4313/6400)⟩
  data := momentData0017
  roots := ![71357876318806388567,944300587357314946,21380317792745018,30380368054130279332,16144228206154044174]
  phase_lower := by decide +kernel
  phase_upper := by decide +kernel
  accepted := by decide +kernel

def leaf0920 : Leaf 80 where
  rectangle := ⟨(993/3200),(497/1600),(4323/6400),(541/800)⟩
  data := momentData0019
  roots := ![75658535146915672175,1014646922853301873,25262315330702788,26957704029428585498,16723755065029031266]
  phase_lower := by decide +kernel
  phase_upper := by decide +kernel
  accepted := by decide +kernel

def leaf0921 : Leaf 80 where
  rectangle := ⟨(993/3200),(497/1600),(2159/3200),(4323/6400)⟩
  data := momentData0019
  roots := ![73375456588487313292,1013439289422980746,25211806996649868,26957704029428585498,16723755065029031266]
  phase_lower := by decide +kernel
  phase_upper := by decide +kernel
  accepted := by decide +kernel

def leaf0922 : Leaf 80 where
  rectangle := ⟨(397/1280),(993/3200),(4323/6400),(541/800)⟩
  data := momentData0021
  roots := ![55969729369113784124,309172015835026167,26012983814045951,21073173298482482771,16871400100182960329]
  phase_lower := by decide +kernel
  phase_upper := by decide +kernel
  accepted := by decide +kernel

def leaf0923 : Leaf 80 where
  rectangle := ⟨(31/100),(397/1280),(4323/6400),(541/800)⟩
  data := momentData0021
  roots := ![59981111167445057154,853907841668914854,10433758906349420,21073180581302582950,16871400009106306884]
  phase_lower := by decide +kernel
  phase_upper := by decide +kernel
  accepted := by decide +kernel

def leaf0924 : Leaf 80 where
  rectangle := ⟨(397/1280),(993/3200),(8641/12800),(4323/6400)⟩
  data := momentData0023
  roots := ![37094090483579774571,456443410111259204,12285965434411927,20629368754973651978,16522772234380730889]
  phase_lower := by decide +kernel
  phase_upper := by decide +kernel
  accepted := by decide +kernel

def leaf0925 : Leaf 80 where
  rectangle := ⟨(397/1280),(993/3200),(2159/3200),(8641/12800)⟩
  data := momentData0023
  roots := ![35800992310998074447,456262215482463490,12279216107044658,20629368754973651978,16522772234380730889]
  phase_lower := by decide +kernel
  phase_upper := by decide +kernel
  accepted := by decide +kernel

def leaf0926 : Leaf 80 where
  rectangle := ⟨(31/100),(397/1280),(8641/12800),(4323/6400)⟩
  data := momentData0024
  roots := ![37036119184668021818,532161713773324502,18074649755002073,30460347768294061770,16175012602843709626]
  phase_lower := by decide +kernel
  phase_upper := by decide +kernel
  accepted := by decide +kernel

def leaf0927 : Leaf 80 where
  rectangle := ⟨(31/100),(397/1280),(2159/3200),(8641/12800)⟩
  data := momentData0024
  roots := ![36025077866721082966,531771433901526349,18081147908244115,30460347768294061770,16175012602843709626]
  phase_lower := by decide +kernel
  phase_upper := by decide +kernel
  accepted := by decide +kernel

def leaf0928 : Leaf 80 where
  rectangle := ⟨(1987/6400),(497/1600),(4313/6400),(2159/3200)⟩
  data := momentData0027
  roots := ![54171985679498436777,286593895668207233,17345310277580512,30404132480841783862,16155333511803101439]
  phase_lower := by decide +kernel
  phase_upper := by decide +kernel
  accepted := by decide +kernel

def leaf0929 : Leaf 80 where
  rectangle := ⟨(993/3200),(1987/6400),(8631/12800),(2159/3200)⟩
  data := momentData0028
  roots := ![36633254512704697089,439755059857490886,14299383894719847,30400167163438596820,16156168931482248456]
  phase_lower := by decide +kernel
  phase_upper := by decide +kernel
  accepted := by decide +kernel

def leaf0930 : Leaf 80 where
  rectangle := ⟨(993/3200),(1987/6400),(4313/6400),(8631/12800)⟩
  data := momentData0028
  roots := ![35421471689327338393,439619973357365667,14301191368390707,30400167163438596820,16156168931482248456]
  phase_lower := by decide +kernel
  phase_upper := by decide +kernel
  accepted := by decide +kernel

def leaf0931 : Leaf 80 where
  rectangle := ⟨(1987/6400),(497/1600),(8621/12800),(4313/6400)⟩
  data := momentData0026
  roots := ![36699893508761091567,182528780936640043,16878550753549704,30366591950223156658,16147531746085145100]
  phase_lower := by decide +kernel
  phase_upper := by decide +kernel
  accepted := by decide +kernel

def leaf0932 : Leaf 80 where
  rectangle := ⟨(1987/6400),(497/1600),(1077/1600),(8621/12800)⟩
  data := momentData0026
  roots := ![44368766638794027338,181562925545472931,16889637212316439,30366591950223156658,16147531746085145100]
  phase_lower := by decide +kernel
  phase_upper := by decide +kernel
  accepted := by decide +kernel

def leaf0933 : Leaf 80 where
  rectangle := ⟨(993/3200),(1987/6400),(8621/12800),(4313/6400)⟩
  data := momentData0026
  roots := ![33936392889868323049,777934763614808940,14479092744362422,30366598853713211536,16147531654371971219]
  phase_lower := by decide +kernel
  phase_upper := by decide +kernel
  accepted := by decide +kernel

def leaf0934 : Leaf 80 where
  rectangle := ⟨(993/3200),(1987/6400),(1077/1600),(8621/12800)⟩
  data := momentData0026
  roots := ![41368582153643806116,778092675761255510,14466719978701039,30366598853713211536,16147531654371971219]
  phase_lower := by decide +kernel
  phase_upper := by decide +kernel
  accepted := by decide +kernel

def leaf0935 : Leaf 80 where
  rectangle := ⟨(397/1280),(993/3200),(8631/12800),(2159/3200)⟩
  data := momentData0031
  roots := ![36775222284968603480,523551049322755590,13280096467548966,30393215753426432088,16157825258728181034]
  phase_lower := by decide +kernel
  phase_upper := by decide +kernel
  accepted := by decide +kernel

def leaf0936 : Leaf 80 where
  rectangle := ⟨(397/1280),(993/3200),(4313/6400),(8631/12800)⟩
  data := momentData0031
  roots := ![35877831256297797496,523192754418158754,13282211755583721,30393215753426432088,16157825258728181034]
  phase_lower := by decide +kernel
  phase_upper := by decide +kernel
  accepted := by decide +kernel

def leaf0937 : Leaf 80 where
  rectangle := ⟨(31/100),(397/1280),(8631/12800),(2159/3200)⟩
  data := momentData0032
  roots := ![36103932420434063900,417888043550726992,10105500129918369,30386088131087962360,16159493791114240658]
  phase_lower := by decide +kernel
  phase_upper := by decide +kernel
  accepted := by decide +kernel

def leaf0938 : Leaf 80 where
  rectangle := ⟨(31/100),(397/1280),(4313/6400),(8631/12800)⟩
  data := momentData0032
  roots := ![35012702641087577039,417725432640952805,10106109307092679,30386088131087962360,16159493791114240658]
  phase_lower := by decide +kernel
  phase_upper := by decide +kernel
  accepted := by decide +kernel

def leaf0939 : Leaf 80 where
  rectangle := ⟨(397/1280),(993/3200),(8621/12800),(4313/6400)⟩
  data := momentData0027
  roots := ![38630208723683978369,1512874425458162817,33612411768376328,30404146140870465966,16155333328586972173]
  phase_lower := by decide +kernel
  phase_upper := by decide +kernel
  accepted := by decide +kernel

def leaf0940 : Leaf 80 where
  rectangle := ⟨(397/1280),(993/3200),(1077/1600),(8621/12800)⟩
  data := momentData0027
  roots := ![46295068855382474633,1513082379945805735,33604802313655185,30404146140870465966,16155333328586972173]
  phase_lower := by decide +kernel
  phase_upper := by decide +kernel
  accepted := by decide +kernel

def leaf0941 : Leaf 80 where
  rectangle := ⟨(31/100),(397/1280),(8621/12800),(4313/6400)⟩
  data := momentData0027
  roots := ![37723993361836115471,2243816654026927948,50989226036737899,30404152950280382401,16155333237324160023]
  phase_lower := by decide +kernel
  phase_upper := by decide +kernel
  accepted := by decide +kernel

def leaf0942 : Leaf 80 where
  rectangle := ⟨(31/100),(397/1280),(1077/1600),(8621/12800)⟩
  data := momentData0027
  roots := ![43285843759533591028,2244196404423431074,50977878530266466,30404152950280382401,16155333237324160023]
  phase_lower := by decide +kernel
  phase_upper := by decide +kernel
  accepted := by decide +kernel

def leaf0943 : Leaf 80 where
  rectangle := ⟨(199/640),(249/800),(4303/6400),(1077/1600)⟩
  data := momentData0034
  roots := ![63354729756774374877,808860901349516439,617151393192660417068,16830945009910632481,12462326330731717005]
  phase_lower := by decide +kernel
  phase_upper := by decide +kernel
  accepted := by decide +kernel

def leaf0944 : Leaf 80 where
  rectangle := ⟨(199/640),(249/800),(2149/3200),(4303/6400)⟩
  data := momentData0034
  roots := ![61243489750825043620,808837432776105730,617157377811507550525,16830945009910632481,12462326330731717005]
  phase_lower := by decide +kernel
  phase_upper := by decide +kernel
  accepted := by decide +kernel

def leaf0945 : Leaf 80 where
  rectangle := ⟨(1989/6400),(199/640),(4303/6400),(1077/1600)⟩
  data := momentData0036
  roots := ![46254445591056206567,188433864060292727,619098722403510748492,17208668249455026911,12464115508884645278]
  phase_lower := by decide +kernel
  phase_upper := by decide +kernel
  accepted := by decide +kernel

def leaf0946 : Leaf 80 where
  rectangle := ⟨(497/1600),(1989/6400),(8611/12800),(1077/1600)⟩
  data := momentData0037
  roots := ![31718773030931089379,373608920123287925,617127689892141557386,17209020548787324422,12465993168207103196]
  phase_lower := by decide +kernel
  phase_upper := by decide +kernel
  accepted := by decide +kernel

def leaf0947 : Leaf 80 where
  rectangle := ⟨(497/1600),(1989/6400),(4303/6400),(8611/12800)⟩
  data := momentData0037
  roots := ![30504564852095973107,373740033875249378,617129190267298614207,17209020548787324422,12465993168207103196]
  phase_lower := by decide +kernel
  phase_upper := by decide +kernel
  accepted := by decide +kernel

def leaf0948 : Leaf 80 where
  rectangle := ⟨(1989/6400),(199/640),(2149/3200),(4303/6400)⟩
  data := momentData0033
  roots := ![50018013386971014448,753295125267749487,616482773918176728387,16832034238286976141,12466113395768350136]
  phase_lower := by decide +kernel
  phase_upper := by decide +kernel
  accepted := by decide +kernel

def leaf0949 : Leaf 80 where
  rectangle := ⟨(497/1600),(1989/6400),(8601/12800),(4303/6400)⟩
  data := momentData0038
  roots := ![31330371619260203670,376446240722285463,667626940921677974680,21076024961064355615,12158420412237414817]
  phase_lower := by decide +kernel
  phase_upper := by decide +kernel
  accepted := by decide +kernel

def leaf0950 : Leaf 80 where
  rectangle := ⟨(497/1600),(1989/6400),(2149/3200),(8601/12800)⟩
  data := momentData0038
  roots := ![30333791606338325549,376465361340467344,667628564328476521040,21076024961064355615,12158420412237414817]
  phase_lower := by decide +kernel
  phase_upper := by decide +kernel
  accepted := by decide +kernel

def leaf0951 : Leaf 80 where
  rectangle := ⟨(199/640),(249/800),(4293/6400),(2149/3200)⟩
  data := momentData0040
  roots := ![63464407204435348955,851425355581267384,597821214672167405723,22790258015995593463,12213157454629099144]
  phase_lower := by decide +kernel
  phase_upper := by decide +kernel
  accepted := by decide +kernel

def leaf0952 : Leaf 80 where
  rectangle := ⟨(199/640),(249/800),(67/100),(4293/6400)⟩
  data := momentData0040
  roots := ![61548140752604753361,850928287776018634,597826993918741474925,22790258015995593463,12213157454629099144]
  phase_lower := by decide +kernel
  phase_upper := by decide +kernel
  accepted := by decide +kernel

def leaf0953 : Leaf 80 where
  rectangle := ⟨(1989/6400),(199/640),(4293/6400),(2149/3200)⟩
  data := momentData0042
  roots := ![46047084290192779773,152362504684449745,620202702769556229613,21730345751000790292,12204527161575713908]
  phase_lower := by decide +kernel
  phase_upper := by decide +kernel
  accepted := by decide +kernel

def leaf0954 : Leaf 80 where
  rectangle := ⟨(497/1600),(1989/6400),(8591/12800),(2149/3200)⟩
  data := momentData0043
  roots := ![30892881776781777526,358918332362130062,618351779530363480542,21748129941748878631,12205583793708300198]
  phase_lower := by decide +kernel
  phase_upper := by decide +kernel
  accepted := by decide +kernel

def leaf0955 : Leaf 80 where
  rectangle := ⟨(497/1600),(1989/6400),(4293/6400),(8591/12800)⟩
  data := momentData0043
  roots := ![29959083563876274580,359090541619358501,618353279194885066235,21748129941748878631,12205583793708300198]
  phase_lower := by decide +kernel
  phase_upper := by decide +kernel
  accepted := by decide +kernel

def leaf0956 : Leaf 80 where
  rectangle := ⟨(1989/6400),(199/640),(67/100),(4293/6400)⟩
  data := momentData0044
  roots := ![45619532253737200894,145202942518063660,597100544548778396950,22902374383221771640,12206976758539246336]
  phase_lower := by decide +kernel
  phase_upper := by decide +kernel
  accepted := by decide +kernel

def leaf0957 : Leaf 80 where
  rectangle := ⟨(497/1600),(1989/6400),(8581/12800),(4293/6400)⟩
  data := momentData0045
  roots := ![30912631524151278107,330148641234545847,595259227816328618217,22922140949966574872,12208146902631909618]
  phase_lower := by decide +kernel
  phase_upper := by decide +kernel
  accepted := by decide +kernel

def leaf0958 : Leaf 80 where
  rectangle := ⟨(497/1600),(1989/6400),(67/100),(8581/12800)⟩
  data := momentData0045
  roots := ![29661561908114887501,330450227449895021,595260668635807757331,22922140949966574872,12208146902631909618]
  phase_lower := by decide +kernel
  phase_upper := by decide +kernel
  accepted := by decide +kernel

def leaf0959 : Leaf 80 where
  rectangle := ⟨(1987/6400),(497/1600),(8611/12800),(1077/1600)⟩
  data := momentData0049
  roots := ![31434021765382779540,368265166133132815,616464862933207138899,17210288413612716521,12469757788562250696]
  phase_lower := by decide +kernel
  phase_upper := by decide +kernel
  accepted := by decide +kernel

end Erdos513.Certificates.ArithmeticA8Data
