import Erdos513.Certificates.ArithmeticA8Moments00

/- Original A8 rows, Howe--Huffman--Kohlmeyer--Kruer, Hexagon 2611.00583v1.
AI-assisted certificate generation. Every proof field is kernel checked;
the external arithmetic only proposes witnesses. -/
set_option maxHeartbeats 0
set_option maxRecDepth 300000
set_option Elab.async false

namespace Erdos513.Certificates.ArithmeticA8Data
open ArithmeticA6Certificate ArithmeticRows EndpointInterval
open ArithmeticGroupedMoments

def leaf0768 : Leaf 80 where
  rectangle := ⟨(251/800),(503/1600),(1087/1600),(2179/3200)⟩
  data := momentData0007
  roots := ![387459468934463605670,2072438512648557039,58553464843599445,76588709371519415898,21673376541719739439]
  phase_lower := by decide +kernel
  phase_upper := by decide +kernel
  accepted := by decide +kernel

def leaf0769 : Leaf 80 where
  rectangle := ⟨(503/1600),(63/200),(2169/3200),(1087/1600)⟩
  data := momentData0005
  roots := ![272073708089225085672,3146626507344378645,630898045843903249352,22382984263391065134,12091140769189580358]
  phase_lower := by decide +kernel
  phase_upper := by decide +kernel
  accepted := by decide +kernel

def leaf0770 : Leaf 80 where
  rectangle := ⟨(503/1600),(63/200),(541/800),(2169/3200)⟩
  data := momentData0005
  roots := ![244547975314398314811,3150795767166061614,630925038182270734926,22382984263391065134,12091140769189580358]
  phase_lower := by decide +kernel
  phase_upper := by decide +kernel
  accepted := by decide +kernel

def leaf0771 : Leaf 80 where
  rectangle := ⟨(251/800),(503/1600),(2169/3200),(4343/6400)⟩
  data := momentData0005
  roots := ![255588646486533281207,6118073011475303097,627573392494620512763,22383041957296080693,12091140387467117219]
  phase_lower := by decide +kernel
  phase_upper := by decide +kernel
  accepted := by decide +kernel

def leaf0772 : Leaf 80 where
  rectangle := ⟨(251/800),(503/1600),(4343/6400),(1087/1600)⟩
  data := momentData0005
  roots := ![269678744761275972137,6112861806571329712,627566685835723009662,22383041957296080693,12091140387467117219]
  phase_lower := by decide +kernel
  phase_upper := by decide +kernel
  accepted := by decide +kernel

def leaf0773 : Leaf 80 where
  rectangle := ⟨(251/800),(503/1600),(541/800),(2169/3200)⟩
  data := momentData0005
  roots := ![270502892735640490412,6140406567859902881,630866997862799362394,22383041957296080693,12091140387467117219]
  phase_lower := by decide +kernel
  phase_upper := by decide +kernel
  accepted := by decide +kernel

def leaf0774 : Leaf 80 where
  rectangle := ⟨(501/1600),(251/800),(2179/3200),(273/400)⟩
  data := momentData0007
  roots := ![327963472016147789228,5119560831159342436,55689403808525832,76588669338235961653,21673376227792764629]
  phase_lower := by decide +kernel
  phase_upper := by decide +kernel
  accepted := by decide +kernel

def leaf0775 : Leaf 80 where
  rectangle := ⟨(501/1600),(251/800),(1087/1600),(2179/3200)⟩
  data := momentData0007
  roots := ![373086364243904958424,5118319299949988526,55607146261479235,76588669338235961653,21673376227792764629]
  phase_lower := by decide +kernel
  phase_upper := by decide +kernel
  accepted := by decide +kernel

def leaf0776 : Leaf 80 where
  rectangle := ⟨(5/16),(501/1600),(2179/3200),(273/400)⟩
  data := momentData0007
  roots := ![314076152025841642420,8231424391533703926,115105626733177575,76588629622639941809,21673375916976987500]
  phase_lower := by decide +kernel
  phase_upper := by decide +kernel
  accepted := by decide +kernel

def leaf0777 : Leaf 80 where
  rectangle := ⟨(1001/3200),(501/1600),(1087/1600),(2179/3200)⟩
  data := momentData0007
  roots := ![335232482788892826843,6466398553893410297,85064479693466989,76588628238784908595,21673375916976987500]
  phase_lower := by decide +kernel
  phase_upper := by decide +kernel
  accepted := by decide +kernel

def leaf0778 : Leaf 80 where
  rectangle := ⟨(5/16),(1001/3200),(1087/1600),(2179/3200)⟩
  data := momentData0007
  roots := ![328094292018251846198,8031404499438039897,114729265858245280,76588608505049952099,21673375762728107537]
  phase_lower := by decide +kernel
  phase_upper := by decide +kernel
  accepted := by decide +kernel

def leaf0779 : Leaf 80 where
  rectangle := ⟨(1003/3200),(251/800),(4343/6400),(1087/1600)⟩
  data := momentData0007
  roots := ![325685473799689532673,3323900744413195473,25360562715883594,76588667943285900644,21673376227792764629]
  phase_lower := by decide +kernel
  phase_upper := by decide +kernel
  accepted := by decide +kernel

def leaf0780 : Leaf 80 where
  rectangle := ⟨(1003/3200),(251/800),(2169/3200),(4343/6400)⟩
  data := momentData0007
  roots := ![348829539877747637046,3323671284609192235,25339974101350699,76588667943285900644,21673376227792764629]
  phase_lower := by decide +kernel
  phase_upper := by decide +kernel
  accepted := by decide +kernel

def leaf0781 : Leaf 80 where
  rectangle := ⟨(501/1600),(1003/3200),(4343/6400),(1087/1600)⟩
  data := momentData0007
  roots := ![318433328210369933475,4885615063615314353,55091188104384452,76588648051451366636,21673376071997517249]
  phase_lower := by decide +kernel
  phase_upper := by decide +kernel
  accepted := by decide +kernel

def leaf0782 : Leaf 80 where
  rectangle := ⟨(501/1600),(1003/3200),(2169/3200),(4343/6400)⟩
  data := momentData0007
  roots := ![341462902895524580456,4885525758057492600,55070461555311132,76588648051451366636,21673376071997517249]
  phase_lower := by decide +kernel
  phase_upper := by decide +kernel
  accepted := by decide +kernel

def leaf0783 : Leaf 80 where
  rectangle := ⟨(1003/3200),(251/800),(4333/6400),(2169/3200)⟩
  data := momentData0005
  roots := ![240024414626022665190,7485652202404175997,627521407912150753260,22383062413050068375,12091140008039734776]
  phase_lower := by decide +kernel
  phase_upper := by decide +kernel
  accepted := by decide +kernel

def leaf0784 : Leaf 80 where
  rectangle := ⟨(1003/3200),(251/800),(541/800),(4333/6400)⟩
  data := momentData0005
  roots := ![226036977131178505387,7493136654172769084,627528084847727357478,22383062413050068375,12091140008039734776]
  phase_lower := by decide +kernel
  phase_upper := by decide +kernel
  accepted := by decide +kernel

def leaf0785 : Leaf 80 where
  rectangle := ⟨(501/1600),(1003/3200),(4333/6400),(2169/3200)⟩
  data := momentData0005
  roots := ![253077658841898929570,8968687442446118263,627492841908222178255,22383091006764725276,12091139820480128817]
  phase_lower := by decide +kernel
  phase_upper := by decide +kernel
  accepted := by decide +kernel

def leaf0786 : Leaf 80 where
  rectangle := ⟨(501/1600),(1003/3200),(541/800),(4333/6400)⟩
  data := momentData0005
  roots := ![239006608997744427235,8977691482974882778,627499518289509172051,22383091006764725276,12091139820480128817]
  phase_lower := by decide +kernel
  phase_upper := by decide +kernel
  accepted := by decide +kernel

def leaf0787 : Leaf 80 where
  rectangle := ⟨(1001/3200),(501/1600),(4343/6400),(1087/1600)⟩
  data := momentData0007
  roots := ![311188386099782255579,6447630333663396366,84736696760098156,76588628238784908595,21673375916976987500]
  phase_lower := by decide +kernel
  phase_upper := by decide +kernel
  accepted := by decide +kernel

def leaf0788 : Leaf 80 where
  rectangle := ⟨(1001/3200),(501/1600),(2169/3200),(4343/6400)⟩
  data := momentData0007
  roots := ![334103583528608634749,6447620511646370561,84715900202128709,76588628238784908595,21673375916976987500]
  phase_lower := by decide +kernel
  phase_upper := by decide +kernel
  accepted := by decide +kernel

def leaf0789 : Leaf 80 where
  rectangle := ⟨(5/16),(1001/3200),(4343/6400),(1087/1600)⟩
  data := momentData0007
  roots := ![303950647467926498985,8007938854257112414,114294239793970933,76588608505049952099,21673375762728107537]
  phase_lower := by decide +kernel
  phase_upper := by decide +kernel
  accepted := by decide +kernel

def leaf0790 : Leaf 80 where
  rectangle := ⟨(5/16),(1001/3200),(2169/3200),(4343/6400)⟩
  data := momentData0007
  roots := ![326751581776999799926,8007983307654702329,114273387615875718,76588608505049952099,21673375762728107537]
  phase_lower := by decide +kernel
  phase_upper := by decide +kernel
  accepted := by decide +kernel

def leaf0791 : Leaf 80 where
  rectangle := ⟨(1001/3200),(501/1600),(4333/6400),(2169/3200)⟩
  data := momentData0005
  roots := ![266117867831845958033,10448765240144917482,627464362191118671605,22383119486620690429,12091139633853224794]
  phase_lower := by decide +kernel
  phase_upper := by decide +kernel
  accepted := by decide +kernel

def leaf0792 : Leaf 80 where
  rectangle := ⟨(1001/3200),(501/1600),(541/800),(4333/6400)⟩
  data := momentData0005
  roots := ![251963289009519662272,10459285841066944930,627471038020094240889,22383119486620690429,12091139633853224794]
  phase_lower := by decide +kernel
  phase_upper := by decide +kernel
  accepted := by decide +kernel

def leaf0793 : Leaf 80 where
  rectangle := ⟨(5/16),(1001/3200),(4333/6400),(2169/3200)⟩
  data := momentData0005
  roots := ![279145041595863750580,11925888547283791052,627435968582206444542,22383147852957719642,12091139448155223339]
  phase_lower := by decide +kernel
  phase_upper := by decide +kernel
  accepted := by decide +kernel

def leaf0794 : Leaf 80 where
  rectangle := ⟨(5/16),(1001/3200),(541/800),(4333/6400)⟩
  data := momentData0005
  roots := ![264907017166504210497,11937922683252779292,627442643860844165876,22383147852957719642,12091139448155223339]
  phase_lower := by decide +kernel
  phase_upper := by decide +kernel
  accepted := by decide +kernel

def leaf0795 : Leaf 80 where
  rectangle := ⟨(503/1600),(63/200),(2159/3200),(541/800)⟩
  data := momentData0005
  roots := ![217463179694011931761,3154842025105151165,630951504981569164457,22382984263391065134,12091140769189580358]
  phase_lower := by decide +kernel
  phase_upper := by decide +kernel
  accepted := by decide +kernel

def leaf0796 : Leaf 80 where
  rectangle := ⟨(503/1600),(63/200),(1077/1600),(2159/3200)⟩
  data := momentData0005
  roots := ![190821890263500177892,3158764552358155148,630977436870668995134,22382984263391065134,12091140769189580358]
  phase_lower := by decide +kernel
  phase_upper := by decide +kernel
  accepted := by decide +kernel

def leaf0797 : Leaf 80 where
  rectangle := ⟨(251/800),(503/1600),(2159/3200),(541/800)⟩
  data := momentData0005
  roots := ![243081807450054537309,6150516961813237968,630893460229850606492,22383041957296080693,12091140387467117219]
  phase_lower := by decide +kernel
  phase_upper := by decide +kernel
  accepted := by decide +kernel

def leaf0798 : Leaf 80 where
  rectangle := ⟨(251/800),(503/1600),(1077/1600),(2159/3200)⟩
  data := momentData0005
  roots := ![216103265344858289009,6160388044352062799,630919387739525795850,22383041957296080693,12091140387467117219]
  phase_lower := by decide +kernel
  phase_upper := by decide +kernel
  accepted := by decide +kernel

def leaf0799 : Leaf 80 where
  rectangle := ⟨(503/1600),(63/200),(2149/3200),(1077/1600)⟩
  data := momentData0005
  roots := ![164626676435256632392,3162562622826504363,631002824490880259036,22382984263391065134,12091140769189580358]
  phase_lower := by decide +kernel
  phase_upper := by decide +kernel
  accepted := by decide +kernel

def leaf0800 : Leaf 80 where
  rectangle := ⟨(503/1600),(63/200),(67/100),(2149/3200)⟩
  data := momentData0005
  roots := ![138880107861600584085,3166235513200138516,631027658498603064501,22382984263391065134,12091140769189580358]
  phase_lower := by decide +kernel
  phase_upper := by decide +kernel
  accepted := by decide +kernel

def leaf0801 : Leaf 80 where
  rectangle := ⟨(251/800),(503/1600),(2149/3200),(1077/1600)⟩
  data := momentData0005
  roots := ![189569839722143342331,6170018308763132838,630944771033975904337,22383041957296080693,12091140387467117219]
  phase_lower := by decide +kernel
  phase_upper := by decide +kernel
  accepted := by decide +kernel

def leaf0802 : Leaf 80 where
  rectangle := ⟨(251/800),(503/1600),(67/100),(2149/3200)⟩
  data := momentData0005
  roots := ![163484104186073624915,6179406252833431608,630969600770436320572,22383041957296080693,12091140387467117219]
  phase_lower := by decide +kernel
  phase_upper := by decide +kernel
  accepted := by decide +kernel

def leaf0803 : Leaf 80 where
  rectangle := ⟨(1003/3200),(251/800),(2159/3200),(541/800)⟩
  data := momentData0005
  roots := ![241131604418194037052,7523340019565326487,630834868491633708825,22383062413050068375,12091140008039734776]
  phase_lower := by decide +kernel
  phase_upper := by decide +kernel
  accepted := by decide +kernel

def leaf0804 : Leaf 80 where
  rectangle := ⟨(501/1600),(1003/3200),(4323/6400),(541/800)⟩
  data := momentData0005
  roots := ![225045504268125268821,8986609419433098131,627506128410050568679,22383091006764725276,12091139820480128817]
  phase_lower := by decide +kernel
  phase_upper := by decide +kernel
  accepted := by decide +kernel

def leaf0805 : Leaf 80 where
  rectangle := ⟨(501/1600),(1003/3200),(2159/3200),(4323/6400)⟩
  data := momentData0005
  roots := ![211194667345025253392,8995440959813872984,627512671680258139886,22383091006764725276,12091139820480128817]
  phase_lower := by decide +kernel
  phase_upper := by decide +kernel
  accepted := by decide +kernel

def leaf0806 : Leaf 80 where
  rectangle := ⟨(1003/3200),(251/800),(1077/1600),(2159/3200)⟩
  data := momentData0005
  roots := ![213919056056260189912,7537935416786536336,630861007008398666958,22383062413050068375,12091140008039734776]
  phase_lower := by decide +kernel
  phase_upper := by decide +kernel
  accepted := by decide +kernel

def leaf0807 : Leaf 80 where
  rectangle := ⟨(501/1600),(1003/3200),(4313/6400),(2159/3200)⟩
  data := momentData0005
  roots := ![197454420955763969009,9004185812433804895,627519147510917305833,22383091006764725276,12091139820480128817]
  phase_lower := by decide +kernel
  phase_upper := by decide +kernel
  accepted := by decide +kernel

def leaf0808 : Leaf 80 where
  rectangle := ⟨(501/1600),(1003/3200),(1077/1600),(4313/6400)⟩
  data := momentData0005
  roots := ![183825087858754837541,9012843685940433966,627525555313229105201,22383091006764725276,12091139820480128817]
  phase_lower := by decide +kernel
  phase_upper := by decide +kernel
  accepted := by decide +kernel

def leaf0809 : Leaf 80 where
  rectangle := ⟨(1001/3200),(501/1600),(4323/6400),(541/800)⟩
  data := momentData0005
  roots := ![237918534961325877904,10469706151219111200,627477647591561228331,22383119486620690429,12091139633853224794]
  phase_lower := by decide +kernel
  phase_upper := by decide +kernel
  accepted := by decide +kernel

def leaf0810 : Leaf 80 where
  rectangle := ⟨(1001/3200),(501/1600),(2159/3200),(4323/6400)⟩
  data := momentData0005
  roots := ![223983928616625698821,10480025830095503728,627484190315957773744,22383119486620690429,12091139633853224794]
  phase_lower := by decide +kernel
  phase_upper := by decide +kernel
  accepted := by decide +kernel

def leaf0811 : Leaf 80 where
  rectangle := ⟨(5/16),(1001/3200),(4323/6400),(541/800)⟩
  data := momentData0005
  roots := ![250778697291077688888,11949842370073113186,627449252885203927051,22383147852957719642,12091139448155223339]
  phase_lower := by decide +kernel
  phase_upper := by decide +kernel
  accepted := by decide +kernel

def leaf0812 : Leaf 80 where
  rectangle := ⟨(5/16),(1001/3200),(2159/3200),(4323/6400)⟩
  data := momentData0005
  roots := ![236760405136085841777,11961647218836651350,627455795065750139854,22383147852957719642,12091139448155223339]
  phase_lower := by decide +kernel
  phase_upper := by decide +kernel
  accepted := by decide +kernel

def leaf0813 : Leaf 80 where
  rectangle := ⟨(1001/3200),(501/1600),(4313/6400),(2159/3200)⟩
  data := momentData0005
  roots := ![210159792942035560711,10490244537565656946,627490665604095581952,22383119486620690429,12091139633853224794]
  phase_lower := by decide +kernel
  phase_upper := by decide +kernel
  accepted := by decide +kernel

def leaf0814 : Leaf 80 where
  rectangle := ⟨(1001/3200),(501/1600),(1077/1600),(4313/6400)⟩
  data := momentData0005
  roots := ![196446450937190079606,10500361933883235933,627497072867201891039,22383119486620690429,12091139633853224794]
  phase_lower := by decide +kernel
  phase_upper := by decide +kernel
  accepted := by decide +kernel

def leaf0815 : Leaf 80 where
  rectangle := ⟨(5/16),(1001/3200),(4313/6400),(2159/3200)⟩
  data := momentData0005
  roots := ![222852463907203303653,11973336841062553672,627462269813320697619,22383147852957719642,12091139448155223339]
  phase_lower := by decide +kernel
  phase_upper := by decide +kernel
  accepted := by decide +kernel

def leaf0816 : Leaf 80 where
  rectangle := ⟨(5/16),(1001/3200),(1077/1600),(4313/6400)⟩
  data := momentData0005
  roots := ![209055196845045314975,11984910848707192529,627468676539168941611,22383147852957719642,12091139448155223339]
  phase_lower := by decide +kernel
  phase_upper := by decide +kernel
  accepted := by decide +kernel

def leaf0817 : Leaf 80 where
  rectangle := ⟨(1003/3200),(251/800),(2149/3200),(1077/1600)⟩
  data := momentData0005
  roots := ![187151323141416733374,7552239859156243668,630886605752882532920,22383062413050068375,12091140008039734776]
  phase_lower := by decide +kernel
  phase_upper := by decide +kernel
  accepted := by decide +kernel

def leaf0818 : Leaf 80 where
  rectangle := ⟨(501/1600),(1003/3200),(4303/6400),(1077/1600)⟩
  data := momentData0005
  roots := ![170306990839241445576,9021414289319728204,627531894498852443523,22383091006764725276,12091139820480128817]
  phase_lower := by decide +kernel
  phase_upper := by decide +kernel
  accepted := by decide +kernel

def leaf0819 : Leaf 80 where
  rectangle := ⟨(501/1600),(1003/3200),(2149/3200),(4303/6400)⟩
  data := momentData0005
  roots := ![156900452705012141260,9029897331903600547,627538164479946618195,22383091006764725276,12091139820480128817]
  phase_lower := by decide +kernel
  phase_upper := by decide +kernel
  accepted := by decide +kernel

def leaf0820 : Leaf 80 where
  rectangle := ⟨(501/1600),(251/800),(67/100),(2149/3200)⟩
  data := momentData0005
  roots := ![188039018967221715953,9180929824790159257,630911892222483889914,22383099193431464418,12091140009520204326]
  phase_lower := by decide +kernel
  phase_upper := by decide +kernel
  accepted := by decide +kernel

def leaf0821 : Leaf 80 where
  rectangle := ⟨(1001/3200),(501/1600),(4303/6400),(1077/1600)⟩
  data := momentData0005
  roots := ![182844225630483164524,10510377679694757067,627503411516961718814,22383119486620690429,12091139633853224794]
  phase_lower := by decide +kernel
  phase_upper := by decide +kernel
  accepted := by decide +kernel

def leaf0822 : Leaf 80 where
  rectangle := ⟨(1001/3200),(501/1600),(2149/3200),(4303/6400)⟩
  data := momentData0005
  roots := ![169353440074787383854,10520291436048345627,627509680965560385951,22383119486620690429,12091139633853224794]
  phase_lower := by decide +kernel
  phase_upper := by decide +kernel
  accepted := by decide +kernel

def leaf0823 : Leaf 80 where
  rectangle := ⟨(5/16),(1001/3200),(4303/6400),(1077/1600)⟩
  data := momentData0005
  roots := ![195368927220913611758,11996368854174106273,627475014655005905648,22383147852957719642,12091139448155223339]
  phase_lower := by decide +kernel
  phase_upper := by decide +kernel
  accepted := by decide +kernel

def leaf0824 : Leaf 80 where
  rectangle := ⟨(5/16),(1001/3200),(2149/3200),(4303/6400)⟩
  data := momentData0005
  roots := ![181793978332520556762,12007710470323994907,627481283573042837364,22383147852957719642,12091139448155223339]
  phase_lower := by decide +kernel
  phase_upper := by decide +kernel
  accepted := by decide +kernel

def leaf0825 : Leaf 80 where
  rectangle := ⟨(1001/3200),(501/1600),(4293/6400),(2149/3200)⟩
  data := momentData0005
  roots := ![155974417343151565761,10530102864402530258,627515880625726314153,22383119486620690429,12091139633853224794]
  phase_lower := by decide +kernel
  phase_upper := by decide +kernel
  accepted := by decide +kernel

def leaf0826 : Leaf 80 where
  rectangle := ⟨(1001/3200),(501/1600),(67/100),(4293/6400)⟩
  data := momentData0005
  roots := ![142707480524476613341,10539811626635074270,627522009910774097695,22383119486620690429,12091139633853224794]
  phase_lower := by decide +kernel
  phase_upper := by decide +kernel
  accepted := by decide +kernel

def leaf0827 : Leaf 80 where
  rectangle := ⟨(5/16),(1001/3200),(4293/6400),(2149/3200)⟩
  data := momentData0005
  roots := ![168330673499691492312,12018935310484757884,627487482706033994512,22383147852957719642,12091139448155223339]
  phase_lower := by decide +kernel
  phase_upper := by decide +kernel
  accepted := by decide +kernel

def leaf0828 : Leaf 80 where
  rectangle := ⟨(5/16),(1001/3200),(67/100),(4293/6400)⟩
  data := momentData0005
  roots := ![154979336060045295365,12030042988461573976,627493611467319714643,22383147852957719642,12091139448155223339]
  phase_lower := by decide +kernel
  phase_upper := by decide +kernel
  accepted := by decide +kernel

def leaf0829 : Leaf 80 where
  rectangle := ⟨(499/1600),(5/16),(2179/3200),(273/400)⟩
  data := momentData0007
  roots := ![300216335476666582864,11344536417224271240,174168155309493166,76588590222836687549,21673375609247753734]
  phase_lower := by decide +kernel
  phase_upper := by decide +kernel
  accepted := by decide +kernel

def leaf0830 : Leaf 80 where
  rectangle := ⟨(999/3200),(5/16),(4353/6400),(2179/3200)⟩
  data := momentData0007
  roots := ![251992012227620553116,9565614115053780049,143805076796367610,76588588850010427346,21673375609247753734]
  phase_lower := by decide +kernel
  phase_upper := by decide +kernel
  accepted := by decide +kernel

def leaf0831 : Leaf 80 where
  rectangle := ⟨(999/3200),(5/16),(1087/1600),(4353/6400)⟩
  data := momentData0007
  roots := ![274248595553513643547,9565741019336039005,143784345375656266,76588588850010427346,21673375609247753734]
  phase_lower := by decide +kernel
  phase_upper := by decide +kernel
  accepted := by decide +kernel

end Erdos513.Certificates.ArithmeticA8Data
