import Erdos513.Certificates.ArithmeticA8Moments00
import Erdos513.Certificates.ArithmeticA8Moments08

/- Original A8 rows, Howe--Huffman--Kohlmeyer--Kruer, Hexagon 2611.00583v1.
AI-assisted certificate generation. Every proof field is kernel checked;
the external arithmetic only proposes witnesses. -/
set_option maxHeartbeats 0
set_option maxRecDepth 300000
set_option Elab.async false

namespace Erdos513.Certificates.ArithmeticA8Data
open ArithmeticA6Certificate ArithmeticRows EndpointInterval
open ArithmeticGroupedMoments

def leaf1088 : Leaf 80 where
  rectangle := ⟨(101/320),(1011/3200),(521/800),(4173/6400)⟩
  data := momentData0005
  roots := ![408949154544166362978,67835509693888212,627909071356997394778,22382859040316699451,12091141347385528243]
  phase_lower := by decide +kernel
  phase_upper := by decide +kernel
  accepted := by decide +kernel

def leaf1089 : Leaf 80 where
  rectangle := ⟨(1009/3200),(101/320),(4183/6400),(1047/1600)⟩
  data := momentData0005
  roots := ![353899039108082198463,179977801222964931,627866370502650541360,22382888440613987169,12091141153192426263]
  phase_lower := by decide +kernel
  phase_upper := by decide +kernel
  accepted := by decide +kernel

def leaf1090 : Leaf 80 where
  rectangle := ⟨(1009/3200),(101/320),(2089/3200),(4183/6400)⟩
  data := momentData0005
  roots := ![369555471603879941657,170159547433214465,627870953534837295858,22382888440613987169,12091141153192426263]
  phase_lower := by decide +kernel
  phase_upper := by decide +kernel
  accepted := by decide +kernel

def leaf1091 : Leaf 80 where
  rectangle := ⟨(63/200),(1009/3200),(4183/6400),(1047/1600)⟩
  data := momentData0005
  roots := ![346501755613628788782,247002151200464547,627837260073937759325,22382917724654939232,12091140959958271819]
  phase_lower := by decide +kernel
  phase_upper := by decide +kernel
  accepted := by decide +kernel

def leaf1092 : Leaf 80 where
  rectangle := ⟨(63/200),(1009/3200),(2089/3200),(4183/6400)⟩
  data := momentData0005
  roots := ![362068977837194820178,242342004422153091,627841842222422446851,22382917724654939232,12091140959958271819]
  phase_lower := by decide +kernel
  phase_upper := by decide +kernel
  accepted := by decide +kernel

def leaf1093 : Leaf 80 where
  rectangle := ⟨(1009/3200),(101/320),(4173/6400),(2089/3200)⟩
  data := momentData0005
  roots := ![385347920690371586460,160332474772667901,627875453776568061111,22382888440613987169,12091141153192426263]
  phase_lower := by decide +kernel
  phase_upper := by decide +kernel
  accepted := by decide +kernel

def leaf1094 : Leaf 80 where
  rectangle := ⟨(1009/3200),(101/320),(521/800),(4173/6400)⟩
  data := momentData0005
  roots := ![401276580863571724309,150496684024716547,627879870659121262614,22382888440613987169,12091141153192426263]
  phase_lower := by decide +kernel
  phase_upper := by decide +kernel
  accepted := by decide +kernel

def leaf1095 : Leaf 80 where
  rectangle := ⟨(63/200),(1009/3200),(4173/6400),(2089/3200)⟩
  data := momentData0005
  roots := ![377772188516039419894,237675924453763248,627846341581941304356,22382917724654939232,12091140959958271819]
  phase_lower := by decide +kernel
  phase_upper := by decide +kernel
  accepted := by decide +kernel

def leaf1096 : Leaf 80 where
  rectangle := ⟨(63/200),(1009/3200),(521/800),(4173/6400)⟩
  data := momentData0005
  roots := ![393611582636924677891,233003955398948862,627850757583824366842,22382917724654939232,12091140959958271819]
  phase_lower := by decide +kernel
  phase_upper := by decide +kernel
  accepted := by decide +kernel

def leaf1097 : Leaf 80 where
  rectangle := ⟨(507/1600),(127/400),(2079/3200),(521/800)⟩
  data := momentData0005
  roots := ![526441312905648405908,184496024572177402,631538548023080330330,22382748855195621704,12091142334440433794]
  phase_lower := by decide +kernel
  phase_upper := by decide +kernel
  accepted := by decide +kernel

def leaf1098 : Leaf 80 where
  rectangle := ⟨(203/640),(127/400),(1037/1600),(2079/3200)⟩
  data := momentData0005
  roots := ![542568305381526329463,-47685292727840098,631555096332327760267,22382710282878795622,12091142332869178678]
  phase_lower := by decide +kernel
  phase_upper := by decide +kernel
  accepted := by decide +kernel

def leaf1099 : Leaf 80 where
  rectangle := ⟨(507/1600),(203/640),(1037/1600),(2079/3200)⟩
  data := momentData0005
  roots := ![534483406441693966496,-37583371992491202,631525268986423093708,22382740269649602686,12091142133823948663]
  phase_lower := by decide +kernel
  phase_upper := by decide +kernel
  accepted := by decide +kernel

def leaf1100 : Leaf 80 where
  rectangle := ⟨(1013/3200),(507/1600),(2079/3200),(521/800)⟩
  data := momentData0005
  roots := ![492886938351623877357,-21196201522830305,631478812723556991458,22382770138431197687,12091141935756762974]
  phase_lower := by decide +kernel
  phase_upper := by decide +kernel
  accepted := by decide +kernel

def leaf1101 : Leaf 80 where
  rectangle := ⟨(253/800),(1013/3200),(4163/6400),(521/800)⟩
  data := momentData0005
  roots := ![440650503904474016164,-12708469687250370,627972071951910641405,22382799889571535165,12091141738663872241]
  phase_lower := by decide +kernel
  phase_upper := by decide +kernel
  accepted := by decide +kernel

def leaf1102 : Leaf 80 where
  rectangle := ⟨(253/800),(1013/3200),(2079/3200),(4163/6400)⟩
  data := momentData0005
  roots := ![457120657716900118907,-15326889774442571,627976323064376667086,22382799889571535165,12091141738663872241]
  phase_lower := by decide +kernel
  phase_upper := by decide +kernel
  accepted := by decide +kernel

def leaf1103 : Leaf 80 where
  rectangle := ⟨(1013/3200),(507/1600),(4153/6400),(2079/3200)⟩
  data := momentData0005
  roots := ![481692001999813891457,-28121748663830718,628009956429458149362,22382770138431197687,12091141935756762974]
  phase_lower := by decide +kernel
  phase_upper := by decide +kernel
  accepted := by decide +kernel

def leaf1104 : Leaf 80 where
  rectangle := ⟨(1013/3200),(507/1600),(1037/1600),(4153/6400)⟩
  data := momentData0005
  roots := ![498525810298016068854,-31280717075832767,628014037743448043917,22382770138431197687,12091141935756762974]
  phase_lower := by decide +kernel
  phase_upper := by decide +kernel
  accepted := by decide +kernel

def leaf1105 : Leaf 80 where
  rectangle := ⟨(253/800),(1013/3200),(4153/6400),(2079/3200)⟩
  data := momentData0005
  roots := ![473727680662070242586,-17947000754005382,627980489116452653652,22382799889571535165,12091141738663872241]
  phase_lower := by decide +kernel
  phase_upper := by decide +kernel
  accepted := by decide +kernel

def leaf1106 : Leaf 80 where
  rectangle := ⟨(253/800),(1013/3200),(1037/1600),(4153/6400)⟩
  data := momentData0005
  roots := ![490471762998783584127,-20568774165702984,627984569546141142752,22382799889571535165,12091141738663872241]
  phase_lower := by decide +kernel
  phase_upper := by decide +kernel
  accepted := by decide +kernel

def leaf1107 : Leaf 80 where
  rectangle := ⟨(203/640),(127/400),(4143/6400),(1037/1600)⟩
  data := momentData0005
  roots := ![531808544357117818876,-57007380375383477,628077236291128187698,22382710282878795622,12091142332869178678]
  phase_lower := by decide +kernel
  phase_upper := by decide +kernel
  accepted := by decide +kernel

def leaf1108 : Leaf 80 where
  rectangle := ⟨(203/640),(127/400),(2069/3200),(4143/6400)⟩
  data := momentData0005
  roots := ![549096907235519420652,-61248729270828536,628081146447047075513,22382710282878795622,12091142332869178678]
  phase_lower := by decide +kernel
  phase_upper := by decide +kernel
  accepted := by decide +kernel

def leaf1109 : Leaf 80 where
  rectangle := ⟨(507/1600),(203/640),(4143/6400),(1037/1600)⟩
  data := momentData0005
  roots := ![523648709496979613506,-45713308835641667,628047590311877705336,22382740269649602686,12091142133823948663]
  phase_lower := by decide +kernel
  phase_upper := by decide +kernel
  accepted := by decide +kernel

def leaf1110 : Leaf 80 where
  rectangle := ⟨(507/1600),(203/640),(2069/3200),(4143/6400)⟩
  data := momentData0005
  roots := ![540847119155211420084,-49414816469802506,628051499582023118700,22382740269649602686,12091142133823948663]
  phase_lower := by decide +kernel
  phase_upper := by decide +kernel
  accepted := by decide +kernel

def leaf1111 : Leaf 80 where
  rectangle := ⟨(203/640),(127/400),(4133/6400),(2069/3200)⟩
  data := momentData0005
  roots := ![566522968864577034848,-65492411365559477,628084969300062189992,22382710282878795622,12091142332869178678]
  phase_lower := by decide +kernel
  phase_upper := by decide +kernel
  accepted := by decide +kernel

def leaf1112 : Leaf 80 where
  rectangle := ⟨(203/640),(127/400),(129/200),(4133/6400)⟩
  data := momentData0005
  roots := ![584086915127432669797,-69738379418861674,628088704295702705215,22382710282878795622,12091142332869178678]
  phase_lower := by decide +kernel
  phase_upper := by decide +kernel
  accepted := by decide +kernel

def leaf1113 : Leaf 80 where
  rectangle := ⟨(507/1600),(203/640),(4133/6400),(2069/3200)⟩
  data := momentData0005
  roots := ![558183203263064758266,-53118404509516874,628055321551203518863,22382740269649602686,12091142133823948663]
  phase_lower := by decide +kernel
  phase_upper := by decide +kernel
  accepted := by decide +kernel

def leaf1114 : Leaf 80 where
  rectangle := ⟨(507/1600),(203/640),(129/200),(4133/6400)⟩
  data := momentData0005
  roots := ![575657148212486065869,-56824031820875405,628059055665001843747,22382740269649602686,12091142133823948663]
  phase_lower := by decide +kernel
  phase_upper := by decide +kernel
  accepted := by decide +kernel

def leaf1115 : Leaf 80 where
  rectangle := ⟨(1013/3200),(507/1600),(4143/6400),(1037/1600)⟩
  data := momentData0005
  roots := ![515496892805107595341,-34441583228160785,628018032873076776986,22382770138431197687,12091141935756762974]
  phase_lower := by decide +kernel
  phase_upper := by decide +kernel
  accepted := by decide +kernel

def leaf1116 : Leaf 80 where
  rectangle := ⟨(1013/3200),(507/1600),(2069/3200),(4143/6400)⟩
  data := momentData0005
  roots := ![532605437861635554111,-37604312379182144,628021941260035650946,22382770138431197687,12091141935756762974]
  phase_lower := by decide +kernel
  phase_upper := by decide +kernel
  accepted := by decide +kernel

def leaf1117 : Leaf 80 where
  rectangle := ⟨(253/800),(1013/3200),(4143/6400),(1037/1600)⟩
  data := momentData0005
  roots := ![507353094281501764380,-23192181425185772,627988563793290290383,22382799889571535165,12091141738663872241]
  phase_lower := by decide +kernel
  phase_upper := by decide +kernel
  accepted := by decide +kernel

def leaf1118 : Leaf 80 where
  rectangle := ⟨(253/800),(1013/3200),(2069/3200),(4143/6400)⟩
  data := momentData0005
  roots := ![524371863354791822736,-25817193824042754,627992471299644560220,22382799889571535165,12091141738663872241]
  phase_lower := by decide +kernel
  phase_upper := by decide +kernel
  accepted := by decide +kernel

def leaf1119 : Leaf 80 where
  rectangle := ⟨(1013/3200),(507/1600),(4133/6400),(2069/3200)⟩
  data := momentData0005
  roots := ![549851633090790921299,-40768869638477014,628025762347963032581,22382770138431197687,12091141935756762974]
  phase_lower := by decide +kernel
  phase_upper := by decide +kernel
  accepted := by decide +kernel

def leaf1120 : Leaf 80 where
  rectangle := ⟨(1013/3200),(507/1600),(129/200),(4133/6400)⟩
  data := momentData0005
  roots := ![567235665392823522552,-43935219966916310,628029495582495468078,22382770138431197687,12091141935756762974]
  phase_lower := by decide +kernel
  phase_upper := by decide +kernel
  accepted := by decide +kernel

def leaf1121 : Leaf 80 where
  rectangle := ⟨(253/800),(1013/3200),(4133/6400),(2069/3200)⟩
  data := momentData0005
  roots := ![541528258347755523945,-28443782529857606,627996291508895627770,22382799889571535165,12091141738663872241]
  phase_lower := by decide +kernel
  phase_upper := by decide +kernel
  accepted := by decide +kernel

def leaf1122 : Leaf 80 where
  rectangle := ⟨(253/800),(1013/3200),(129/200),(4133/6400)⟩
  data := momentData0005
  roots := ![558822466668445039852,-31071918586268399,628000023866733492205,22382799889571535165,12091141738663872241]
  phase_lower := by decide +kernel
  phase_upper := by decide +kernel
  accepted := by decide +kernel

def leaf1123 : Leaf 80 where
  rectangle := ⟨(1011/3200),(253/800),(4163/6400),(521/800)⟩
  data := momentData0005
  roots := ![432873220639185728593,-3625360226146911,627942694580202913121,22382829523417836798,12091141542541427113]
  phase_lower := by decide +kernel
  phase_upper := by decide +kernel
  accepted := by decide +kernel

def leaf1124 : Leaf 80 where
  rectangle := ⟨(1011/3200),(253/800),(2079/3200),(4163/6400)⟩
  data := momentData0005
  roots := ![449253789037723813979,-5708189681431487,627946944807479060965,22382829523417836798,12091141542541427113]
  phase_lower := by decide +kernel
  phase_upper := by decide +kernel
  accepted := by decide +kernel

def leaf1125 : Leaf 80 where
  rectangle := ⟨(101/320),(1011/3200),(4163/6400),(521/800)⟩
  data := momentData0005
  roots := ![425103601318658902555,52814278329915921,627913405194959231094,22382859040316699451,12091141347385528243]
  phase_lower := by decide +kernel
  phase_upper := by decide +kernel
  accepted := by decide +kernel

def leaf1126 : Leaf 80 where
  rectangle := ⟨(101/320),(1011/3200),(2079/3200),(4163/6400)⟩
  data := momentData0005
  roots := ![441394672820640408935,37781811615288307,627917654539636768670,22382859040316699451,12091141347385528243]
  phase_lower := by decide +kernel
  phase_upper := by decide +kernel
  accepted := by decide +kernel

def leaf1127 : Leaf 80 where
  rectangle := ⟨(1011/3200),(253/800),(4153/6400),(2079/3200)⟩
  data := momentData0005
  roots := ![465771200329776789072,-7792434687510057,627951109976076514762,22382829523417836798,12091141542541427113]
  phase_lower := by decide +kernel
  phase_upper := by decide +kernel
  accepted := by decide +kernel

def leaf1128 : Leaf 80 where
  rectangle := ⟨(1011/3200),(253/800),(1037/1600),(4153/6400)⟩
  data := momentData0005
  roots := ![482425645273890871033,-9878072755947398,627955189524050520148,22382829523417836798,12091141542541427113]
  phase_lower := by decide +kernel
  phase_upper := by decide +kernel
  accepted := by decide +kernel

def leaf1129 : Leaf 80 where
  rectangle := ⟨(101/320),(1011/3200),(4153/6400),(2079/3200)⟩
  data := momentData0005
  roots := ![457822561002933530916,22738269300395172,627921818827342357432,22382859040316699451,12091141347385528243]
  phase_lower := by decide +kernel
  phase_upper := by decide +kernel
  accepted := by decide +kernel

def leaf1130 : Leaf 80 where
  rectangle := ⟨(101/320),(1011/3200),(1037/1600),(4153/6400)⟩
  data := momentData0005
  roots := ![474387457123337929572,7683811860362780,627925897496183794165,22382859040316699451,12091141347385528243]
  phase_lower := by decide +kernel
  phase_upper := by decide +kernel
  accepted := by decide +kernel

def leaf1131 : Leaf 80 where
  rectangle := ⟨(1009/3200),(101/320),(4163/6400),(521/800)⟩
  data := momentData0005
  roots := ![417341645942893538048,140652276457774587,627884203615420830009,22382888440613987169,12091141153192426263]
  phase_lower := by decide +kernel
  phase_upper := by decide +kernel
  accepted := by decide +kernel

def leaf1132 : Leaf 80 where
  rectangle := ⟨(1009/3200),(101/320),(2079/3200),(4163/6400)⟩
  data := momentData0005
  roots := ![433543309065649903774,130799353825306928,627888452080086007941,22382888440613987169,12091141153192426263]
  phase_lower := by decide +kernel
  phase_upper := by decide +kernel
  accepted := by decide +kernel

def leaf1133 : Leaf 80 where
  rectangle := ⟨(63/200),(1009/3200),(4163/6400),(521/800)⟩
  data := momentData0005
  roots := ![409587354511889635073,228326141606773932,627855089661047337084,22382917724654939232,12091140959958271819]
  phase_lower := by decide +kernel
  phase_upper := by decide +kernel
  accepted := by decide +kernel

def leaf1134 : Leaf 80 where
  rectangle := ⟨(63/200),(1009/3200),(2079/3200),(4163/6400)⟩
  data := momentData0005
  roots := ![425699697772752298496,223642527671872150,627859337248281393580,22382917724654939232,12091140959958271819]
  phase_lower := by decide +kernel
  phase_upper := by decide +kernel
  accepted := by decide +kernel

def leaf1135 : Leaf 80 where
  rectangle := ⟨(1009/3200),(101/320),(4153/6400),(2079/3200)⟩
  data := momentData0005
  roots := ![449881762681540468116,120938018365844045,627892615489481389705,22382888440613987169,12091141153192426263]
  phase_lower := by decide +kernel
  phase_upper := by decide +kernel
  accepted := by decide +kernel

def leaf1136 : Leaf 80 where
  rectangle := ⟨(1009/3200),(101/320),(1037/1600),(4153/6400)⟩
  data := momentData0005
  roots := ![466357198547124759743,111068372802983759,627896693281767170696,22382888440613987169,12091141153192426263]
  phase_lower := by decide +kernel
  phase_upper := by decide +kernel
  accepted := by decide +kernel

def leaf1137 : Leaf 80 where
  rectangle := ⟨(63/200),(1009/3200),(4153/6400),(2079/3200)⟩
  data := momentData0005
  roots := ![441948805365597600673,218953158434600648,627863499781943221217,22382917724654939232,12091140959958271819]
  phase_lower := by decide +kernel
  phase_upper := by decide +kernel
  accepted := by decide +kernel

def leaf1138 : Leaf 80 where
  rectangle := ⟨(63/200),(1009/3200),(1037/1600),(4153/6400)⟩
  data := momentData0005
  roots := ![458334869545251361548,214258078981187899,627867576700245261744,22382917724654939232,12091140959958271819]
  phase_lower := by decide +kernel
  phase_upper := by decide +kernel
  accepted := by decide +kernel

def leaf1139 : Leaf 80 where
  rectangle := ⟨(1011/3200),(253/800),(4143/6400),(1037/1600)⟩
  data := momentData0005
  roots := ![499217313926162120625,-11965081298961566,627959182891302090267,22382829523417836798,12091141542541427113]
  phase_lower := by decide +kernel
  phase_upper := by decide +kernel
  accepted := by decide +kernel

def leaf1140 : Leaf 80 where
  rectangle := ⟨(1011/3200),(253/800),(2069/3200),(4143/6400)⟩
  data := momentData0005
  roots := ![516146395634680225960,-14053437629459640,627963089519628696023,22382829523417836798,12091141542541427113]
  phase_lower := by decide +kernel
  phase_upper := by decide +kernel
  accepted := by decide +kernel

def leaf1141 : Leaf 80 where
  rectangle := ⟨(101/320),(1011/3200),(4143/6400),(1037/1600)⟩
  data := momentData0005
  roots := ![491089551739088664075,-760260721733106,627929889986114795855,22382859040316699451,12091141347385528243]
  phase_lower := by decide +kernel
  phase_upper := by decide +kernel
  accepted := by decide +kernel

def leaf1142 : Leaf 80 where
  rectangle := ⟨(101/320),(1011/3200),(2069/3200),(4143/6400)⟩
  data := momentData0005
  roots := ![507929034701300763784,-2313020620508107,627933795738985686846,22382859040316699451,12091141347385528243]
  phase_lower := by decide +kernel
  phase_upper := by decide +kernel
  accepted := by decide +kernel

def leaf1143 : Leaf 80 where
  rectangle := ⟨(101/320),(253/800),(129/200),(2069/3200)⟩
  data := momentData0067
  roots := ![43248672974747347987,2160948584147609066,50656447489658442,155924211917718167488,5262252312441445800]
  phase_lower := by decide +kernel
  phase_upper := by decide +kernel
  accepted := by decide +kernel

def leaf1144 : Leaf 80 where
  rectangle := ⟨(63/200),(101/320),(129/200),(1037/1600)⟩
  data := momentData0067
  roots := ![80378341086839740634,4560729597743950043,136459768579135505,155924091938418795703,5262252537754927492]
  phase_lower := by decide +kernel
  phase_upper := by decide +kernel
  accepted := by decide +kernel

def leaf1145 : Leaf 80 where
  rectangle := ⟨(503/1600),(63/200),(2139/3200),(67/100)⟩
  data := momentData0005
  roots := ![118384299960860938571,3169782503041748178,631051929568012400831,22382984263391065134,12091140769189580358]
  phase_lower := by decide +kernel
  phase_upper := by decide +kernel
  accepted := by decide +kernel

def leaf1146 : Leaf 80 where
  rectangle := ⟨(503/1600),(63/200),(1067/1600),(2139/3200)⟩
  data := momentData0005
  roots := ![142936457138604909893,3173202874871669454,631076082637036266047,22382984263391065134,12091140769189580358]
  phase_lower := by decide +kernel
  phase_upper := by decide +kernel
  accepted := by decide +kernel

def leaf1147 : Leaf 80 where
  rectangle := ⟨(251/800),(503/1600),(2139/3200),(67/100)⟩
  data := momentData0005
  roots := ![137848632504771780497,6188550379014908280,630993867623911415853,22383041957296080693,12091140387467117219]
  phase_lower := by decide +kernel
  phase_upper := by decide +kernel
  accepted := by decide +kernel

def leaf1148 : Leaf 80 where
  rectangle := ⟨(251/800),(503/1600),(1067/1600),(2139/3200)⟩
  data := momentData0005
  roots := ![131131402936570128233,6197449194590510666,631018013866974180120,22383041957296080693,12091140387467117219]
  phase_lower := by decide +kernel
  phase_upper := by decide +kernel
  accepted := by decide +kernel

def leaf1149 : Leaf 80 where
  rectangle := ⟨(503/1600),(63/200),(2129/3200),(1067/1600)⟩
  data := momentData0005
  roots := ![169383487166577578908,3176495914253427894,631099704848372699493,22382984263391065134,12091140769189580358]
  phase_lower := by decide +kernel
  phase_upper := by decide +kernel
  accepted := by decide +kernel

def leaf1150 : Leaf 80 where
  rectangle := ⟨(503/1600),(63/200),(531/800),(2129/3200)⟩
  data := momentData0005
  roots := ![196360659115480771112,3179660909879928085,631122754641481747884,22382984263391065134,12091140769189580358]
  phase_lower := by decide +kernel
  phase_upper := by decide +kernel
  accepted := by decide +kernel

def leaf1151 : Leaf 80 where
  rectangle := ⟨(251/800),(503/1600),(2129/3200),(1067/1600)⟩
  data := momentData0005
  roots := ![157224491676030277192,6206101211841507669,631041629006725113941,22383041957296080693,12091140387467117219]
  phase_lower := by decide +kernel
  phase_upper := by decide +kernel
  accepted := by decide +kernel

end Erdos513.Certificates.ArithmeticA8Data
