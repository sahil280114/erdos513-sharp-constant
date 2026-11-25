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

def leaf0704 : Leaf 80 where
  rectangle := ⟨(101/320),(253/800),(1077/1600),(2159/3200)⟩
  data := momentData0005
  roots := ![140107854526383657706,1110264479427335990,631094588266085292709,22382867491317952947,12091141544081937122]
  phase_lower := by decide +kernel
  phase_upper := by decide +kernel
  accepted := by decide +kernel

def leaf0705 : Leaf 80 where
  rectangle := ⟨(63/200),(101/320),(2159/3200),(541/800)⟩
  data := momentData0005
  roots := ![191793452783666469428,991825320639595569,631009900263689496390,22382926108980565841,12091141154717738689]
  phase_lower := by decide +kernel
  phase_upper := by decide +kernel
  accepted := by decide +kernel

def leaf0706 : Leaf 80 where
  rectangle := ⟨(63/200),(101/320),(1077/1600),(2159/3200)⟩
  data := momentData0005
  roots := ![165490086657341967457,974123752737059622,631035836563746215507,22382926108980565841,12091141154717738689]
  phase_lower := by decide +kernel
  phase_upper := by decide +kernel
  accepted := by decide +kernel

def leaf0707 : Leaf 80 where
  rectangle := ⟨(101/320),(253/800),(2149/3200),(1077/1600)⟩
  data := momentData0005
  roots := ![114591081905906611154,1072199018263851795,631119984631911632189,22382867491317952947,12091141544081937122]
  phase_lower := by decide +kernel
  phase_upper := by decide +kernel
  accepted := by decide +kernel

def leaf0708 : Leaf 80 where
  rectangle := ⟨(101/320),(253/800),(67/100),(2149/3200)⟩
  data := momentData0005
  roots := ![113888021108181537115,1034034376926778656,631144827275582058739,22382867491317952947,12091141544081937122]
  phase_lower := by decide +kernel
  phase_upper := by decide +kernel
  accepted := by decide +kernel

def leaf0709 : Leaf 80 where
  rectangle := ⟨(63/200),(101/320),(2149/3200),(1077/1600)⟩
  data := momentData0005
  roots := ![139633757163177722000,956356270709737752,631061228541033917926,22382926108980565841,12091141154717738689]
  phase_lower := by decide +kernel
  phase_upper := by decide +kernel
  accepted := by decide +kernel

def leaf0710 : Leaf 80 where
  rectangle := ⟨(63/200),(101/320),(67/100),(2149/3200)⟩
  data := momentData0005
  roots := ![114227029993802593462,938523425966122106,631086066851111248204,22382926108980565841,12091141154717738689]
  phase_lower := by decide +kernel
  phase_upper := by decide +kernel
  accepted := by decide +kernel

def leaf0711 : Leaf 80 where
  rectangle := ⟨(251/800),(63/200),(1107/1600),(139/200)⟩
  data := momentData0006
  roots := ![994677925284326713026,8552211787149767477,100370256624447716,175010157405313422414,29566505969710279013]
  phase_lower := by decide +kernel
  phase_upper := by decide +kernel
  accepted := by decide +kernel

def leaf0712 : Leaf 80 where
  rectangle := ⟨(503/1600),(63/200),(2209/3200),(1107/1600)⟩
  data := momentData0006
  roots := ![875901409953319300766,4240690625435961603,65055553582220746,175009974061339205129,29566505969710279013]
  phase_lower := by decide +kernel
  phase_upper := by decide +kernel
  accepted := by decide +kernel

def leaf0713 : Leaf 80 where
  rectangle := ⟨(503/1600),(63/200),(551/800),(2209/3200)⟩
  data := momentData0006
  roots := ![945304158782355011368,4237800235154534568,64834427174832119,175009974061339205129,29566505969710279013]
  phase_lower := by decide +kernel
  phase_upper := by decide +kernel
  accepted := by decide +kernel

def leaf0714 : Leaf 80 where
  rectangle := ⟨(251/800),(503/1600),(2209/3200),(1107/1600)⟩
  data := momentData0006
  roots := ![858306966031731332162,8126282496210184088,98148620505302242,175010116482248051502,29566505732315918169]
  phase_lower := by decide +kernel
  phase_upper := by decide +kernel
  accepted := by decide +kernel

def leaf0715 : Leaf 80 where
  rectangle := ⟨(251/800),(503/1600),(551/800),(2209/3200)⟩
  data := momentData0006
  roots := ![927146946681276829268,8123842268235344830,98094927484885238,175010116482248051502,29566505732315918169]
  phase_lower := by decide +kernel
  phase_upper := by decide +kernel
  accepted := by decide +kernel

def leaf0716 : Leaf 80 where
  rectangle := ⟨(5/16),(251/800),(1107/1600),(139/200)⟩
  data := momentData0006
  roots := ![960305133395989686088,16327992720115927977,186644199466881792,175010438215317357333,29566505497269630627]
  phase_lower := by decide +kernel
  phase_upper := by decide +kernel
  accepted := by decide +kernel

def leaf0717 : Leaf 80 where
  rectangle := ⟨(501/1600),(251/800),(2209/3200),(1107/1600)⟩
  data := momentData0006
  roots := ![840747244198002275347,12008175651389728318,140336310453572939,175010257772457257174,29566505497269630627]
  phase_lower := by decide +kernel
  phase_upper := by decide +kernel
  accepted := by decide +kernel

def leaf0718 : Leaf 80 where
  rectangle := ⟨(1003/3200),(251/800),(551/800),(2209/3200)⟩
  data := momentData0006
  roots := ![881092185581575980735,9885275134070172041,118390568413609576,175010167009220125992,29566505497269630627]
  phase_lower := by decide +kernel
  phase_upper := by decide +kernel
  accepted := by decide +kernel

def leaf0719 : Leaf 80 where
  rectangle := ⟨(501/1600),(1003/3200),(4413/6400),(2209/3200)⟩
  data := momentData0006
  roots := ![772596243836272986162,11794969350405506202,138909462358407791,175010237593975221493,29566505380621200549]
  phase_lower := by decide +kernel
  phase_upper := by decide +kernel
  accepted := by decide +kernel

def leaf0720 : Leaf 80 where
  rectangle := ⟨(501/1600),(1003/3200),(551/800),(4413/6400)⟩
  data := momentData0006
  roots := ![806788217759049423207,11794430260645163444,138891017138980803,175010237593975221493,29566505380621200549]
  phase_lower := by decide +kernel
  phase_upper := by decide +kernel
  accepted := by decide +kernel

def leaf0721 : Leaf 80 where
  rectangle := ⟨(5/16),(501/1600),(2209/3200),(1107/1600)⟩
  data := momentData0006
  roots := ![823222244452132130316,15877434022798858256,183026491753063192,175010397938709709168,29566505264552832687]
  phase_lower := by decide +kernel
  phase_upper := by decide +kernel
  accepted := by decide +kernel

def leaf0722 : Leaf 80 where
  rectangle := ⟨(1001/3200),(501/1600),(4413/6400),(2209/3200)⟩
  data := momentData0006
  roots := ![763740953407202626757,13727140127899860953,160068663753724474,175010307897500934510,29566505264552832687]
  phase_lower := by decide +kernel
  phase_upper := by decide +kernel
  accepted := by decide +kernel

def leaf0723 : Leaf 80 where
  rectangle := ⟨(1001/3200),(501/1600),(551/800),(4413/6400)⟩
  data := momentData0006
  roots := ![797792873804169862298,13726619384336013631,160048622083609190,175010307897500934510,29566505264552832687]
  phase_lower := by decide +kernel
  phase_upper := by decide +kernel
  accepted := by decide +kernel

def leaf0724 : Leaf 80 where
  rectangle := ⟨(5/16),(1001/3200),(4413/6400),(2209/3200)⟩
  data := momentData0006
  roots := ![754894468338887295956,15655656902921141070,181291603095929908,175010377920638085699,29566505149062196409]
  phase_lower := by decide +kernel
  phase_upper := by decide +kernel
  accepted := by decide +kernel

def leaf0725 : Leaf 80 where
  rectangle := ⟨(5/16),(1001/3200),(551/800),(4413/6400)⟩
  data := momentData0006
  roots := ![788806474966482172100,15655152793828139474,181270443965830301,175010377920638085699,29566505149062196409]
  phase_lower := by decide +kernel
  phase_upper := by decide +kernel
  accepted := by decide +kernel

def leaf0726 : Leaf 80 where
  rectangle := ⟨(1007/3200),(63/200),(4403/6400),(551/800)⟩
  data := momentData0005
  roots := ![390238908255510536933,1503096093448796272,627536401654345671063,22382946892784116155,12091140767679315540]
  phase_lower := by decide +kernel
  phase_upper := by decide +kernel
  accepted := by decide +kernel

def leaf0727 : Leaf 80 where
  rectangle := ⟨(1007/3200),(63/200),(2199/3200),(4403/6400)⟩
  data := momentData0005
  roots := ![375072806491962637005,1504673195195854496,627543946672582316838,22382946892784116155,12091140767679315540]
  phase_lower := by decide +kernel
  phase_upper := by decide +kernel
  accepted := by decide +kernel

def leaf0728 : Leaf 80 where
  rectangle := ⟨(503/1600),(1007/3200),(4403/6400),(551/800)⟩
  data := momentData0005
  roots := ![404506707155766966859,2975069396037734678,627507496911954467388,22382975945345372713,12091140576351758064]
  phase_lower := by decide +kernel
  phase_upper := by decide +kernel
  accepted := by decide +kernel

def leaf0729 : Leaf 80 where
  rectangle := ⟨(503/1600),(1007/3200),(2199/3200),(4403/6400)⟩
  data := momentData0005
  roots := ![389258376718378182509,2978373662544857788,627515041325036999283,22382975945345372713,12091140576351758064]
  phase_lower := by decide +kernel
  phase_upper := by decide +kernel
  accepted := by decide +kernel

def leaf0730 : Leaf 80 where
  rectangle := ⟨(1007/3200),(63/200),(4393/6400),(2199/3200)⟩
  data := momentData0005
  roots := ![360012757363441052933,1506236230785889940,627551433686336245934,22382946892784116155,12091140767679315540]
  phase_lower := by decide +kernel
  phase_upper := by decide +kernel
  accepted := by decide +kernel

def leaf0731 : Leaf 80 where
  rectangle := ⟨(1007/3200),(63/200),(1097/1600),(4393/6400)⟩
  data := momentData0005
  roots := ![345059081575708433839,1507785151422520764,627558862104897679793,22382946892784116155,12091140767679315540]
  phase_lower := by decide +kernel
  phase_upper := by decide +kernel
  accepted := by decide +kernel

def leaf0732 : Leaf 80 where
  rectangle := ⟨(503/1600),(1007/3200),(4393/6400),(2199/3200)⟩
  data := momentData0005
  roots := ![374115974834576773190,2981650224777971965,627522527736522291067,22382975945345372713,12091140576351758064]
  phase_lower := by decide +kernel
  phase_upper := by decide +kernel
  accepted := by decide +kernel

def leaf0733 : Leaf 80 where
  rectangle := ⟨(503/1600),(1007/3200),(1097/1600),(4393/6400)⟩
  data := momentData0005
  roots := ![359079822422190645913,2984898984349006185,627529955555728382725,22382975945345372713,12091140576351758064]
  phase_lower := by decide +kernel
  phase_upper := by decide +kernel
  accepted := by decide +kernel

def leaf0734 : Leaf 80 where
  rectangle := ⟨(251/800),(503/1600),(2199/3200),(551/800)⟩
  data := momentData0007
  roots := ![177371013664714667298,2094331433720191767,58249338954752845,76588709371519415898,21673376541719739439]
  phase_lower := by decide +kernel
  phase_upper := by decide +kernel
  accepted := by decide +kernel

def leaf0735 : Leaf 80 where
  rectangle := ⟨(251/800),(503/1600),(1097/1600),(2199/3200)⟩
  data := momentData0007
  roots := ![210267016272358434040,2090134512375128761,58318390744419890,76588709371519415898,21673376541719739439]
  phase_lower := by decide +kernel
  phase_upper := by decide +kernel
  accepted := by decide +kernel

def leaf0736 : Leaf 80 where
  rectangle := ⟨(251/800),(63/200),(273/400),(1097/1600)⟩
  data := momentData0007
  roots := ![451822218798695947262,2852773738898126282,113517904598126074,76588752542220404956,21673376858782845142]
  phase_lower := by decide +kernel
  phase_upper := by decide +kernel
  accepted := by decide +kernel

def leaf0737 : Leaf 80 where
  rectangle := ⟨(5/16),(251/800),(1097/1600),(551/800)⟩
  data := momentData0007
  roots := ![383557678346657260440,8743479819167840915,117084083453036294,76588672111484071739,21673376227792764629]
  phase_lower := by decide +kernel
  phase_upper := by decide +kernel
  accepted := by decide +kernel

def leaf0738 : Leaf 80 where
  rectangle := ⟨(501/1600),(251/800),(273/400),(2189/3200)⟩
  data := momentData0007
  roots := ![283697322243756740936,5120663301283586147,55771032808797691,76588669338235961653,21673376227792764629]
  phase_lower := by decide +kernel
  phase_upper := by decide +kernel
  accepted := by decide +kernel

def leaf0739 : Leaf 80 where
  rectangle := ⟨(501/1600),(251/800),(2189/3200),(1097/1600)⟩
  data := momentData0007
  roots := ![240285230109278196840,5121627217388648632,55852014492047084,76588669338235961653,21673376227792764629]
  phase_lower := by decide +kernel
  phase_upper := by decide +kernel
  accepted := by decide +kernel

def leaf0740 : Leaf 80 where
  rectangle := ⟨(5/16),(501/1600),(2189/3200),(1097/1600)⟩
  data := momentData0007
  roots := ![227311388822357190549,8231570857450739851,115268867351014365,76588629622639941809,21673375916976987500]
  phase_lower := by decide +kernel
  phase_upper := by decide +kernel
  accepted := by decide +kernel

def leaf0741 : Leaf 80 where
  rectangle := ⟨(5/16),(501/1600),(273/400),(2189/3200)⟩
  data := momentData0007
  roots := ![270266954325884313823,8231573147837292597,115187598212186721,76588629622639941809,21673375916976987500]
  phase_lower := by decide +kernel
  phase_upper := by decide +kernel
  accepted := by decide +kernel

def leaf0742 : Leaf 80 where
  rectangle := ⟨(249/800),(5/16),(1107/1600),(139/200)⟩
  data := momentData0007
  roots := ![624146017352366312377,14934013302551465380,236332374291537488,76588592952035736600,21673375609247753734]
  phase_lower := by decide +kernel
  phase_upper := by decide +kernel
  accepted := by decide +kernel

def leaf0743 : Leaf 80 where
  rectangle := ⟨(249/800),(5/16),(551/800),(1107/1600)⟩
  data := momentData0007
  roots := ![536253542386411095333,14936914667946484671,236021393650512721,76588592952035736600,21673375609247753734]
  phase_lower := by decide +kernel
  phase_upper := by decide +kernel
  accepted := by decide +kernel

def leaf0744 : Leaf 80 where
  rectangle := ⟨(31/100),(249/800),(1107/1600),(139/200)⟩
  data := momentData0007
  roots := ![694974098935476060641,21117148687700330452,353530899845937431,76588515048744209061,21673375002950745234]
  phase_lower := by decide +kernel
  phase_upper := by decide +kernel
  accepted := by decide +kernel

def leaf0745 : Leaf 80 where
  rectangle := ⟨(497/1600),(249/800),(551/800),(1107/1600)⟩
  data := momentData0007
  roots := ![533948783248196517591,17637807172806922968,293755146472549819,76588512363067692086,21673375002950745234]
  phase_lower := by decide +kernel
  phase_upper := by decide +kernel
  accepted := by decide +kernel

def leaf0746 : Leaf 80 where
  rectangle := ⟨(31/100),(497/1600),(2209/3200),(1107/1600)⟩
  data := momentData0007
  roots := ![471030695967971000758,20619965273218266523,349720968934639046,76588473899350355165,21673374704334275422]
  phase_lower := by decide +kernel
  phase_upper := by decide +kernel
  accepted := by decide +kernel

def leaf0747 : Leaf 80 where
  rectangle := ⟨(31/100),(497/1600),(551/800),(2209/3200)⟩
  data := momentData0007
  roots := ![426415069184448558734,20621913658617003190,349642909811713294,76588473899350355165,21673374704334275422]
  phase_lower := by decide +kernel
  phase_upper := by decide +kernel
  accepted := by decide +kernel

def leaf0748 : Leaf 80 where
  rectangle := ⟨(499/1600),(5/16),(1097/1600),(551/800)⟩
  data := momentData0007
  roots := ![380026030405767568296,11406635312354154628,175673212904602730,76588590222836687549,21673375609247753734]
  phase_lower := by decide +kernel
  phase_upper := by decide +kernel
  accepted := by decide +kernel

def leaf0749 : Leaf 80 where
  rectangle := ⟨(249/800),(499/1600),(2199/3200),(551/800)⟩
  data := momentData0007
  roots := ![314031615574416830742,14446329351783719482,233201634567440367,76588551136939130448,21673375304580492677]
  phase_lower := by decide +kernel
  phase_upper := by decide +kernel
  accepted := by decide +kernel

def leaf0750 : Leaf 80 where
  rectangle := ⟨(249/800),(499/1600),(1097/1600),(2199/3200)⟩
  data := momentData0007
  roots := ![271710560539173230691,14447482669811491357,233121701224695466,76588551136939130448,21673375304580492677]
  phase_lower := by decide +kernel
  phase_upper := by decide +kernel
  accepted := by decide +kernel

def leaf0751 : Leaf 80 where
  rectangle := ⟨(499/1600),(5/16),(2189/3200),(1097/1600)⟩
  data := momentData0007
  roots := ![214443701978550409747,11343687941882236388,174331812983503034,76588590222836687549,21673375609247753734]
  phase_lower := by decide +kernel
  phase_upper := by decide +kernel
  accepted := by decide +kernel

def leaf0752 : Leaf 80 where
  rectangle := ⟨(499/1600),(5/16),(273/400),(2189/3200)⟩
  data := momentData0007
  roots := ![256863177976112637216,11344190377105732948,174250362168816934,76588590222836687549,21673375609247753734]
  phase_lower := by decide +kernel
  phase_upper := by decide +kernel
  accepted := by decide +kernel

def leaf0753 : Leaf 80 where
  rectangle := ⟨(249/800),(499/1600),(2189/3200),(1097/1600)⟩
  data := momentData0007
  roots := ![230114399423740590912,14448478342674940406,233040921667140582,76588551136939130448,21673375304580492677]
  phase_lower := by decide +kernel
  phase_upper := by decide +kernel
  accepted := by decide +kernel

def leaf0754 : Leaf 80 where
  rectangle := ⟨(249/800),(499/1600),(273/400),(2189/3200)⟩
  data := momentData0007
  roots := ![243485993194441711114,14449315562237640172,232959314198000796,76588551136939130448,21673375304580492677]
  phase_lower := by decide +kernel
  phase_upper := by decide +kernel
  accepted := by decide +kernel

def leaf0755 : Leaf 80 where
  rectangle := ⟨(497/1600),(249/800),(2199/3200),(551/800)⟩
  data := momentData0007
  roots := ![348307091111064799315,17540538197211958422,291558338255157111,76588512363067692086,21673375002950745234]
  phase_lower := by decide +kernel
  phase_upper := by decide +kernel
  accepted := by decide +kernel

def leaf0756 : Leaf 80 where
  rectangle := ⟨(497/1600),(249/800),(1097/1600),(2199/3200)⟩
  data := momentData0007
  roots := ![305554477875676343864,17541952070506526897,291478363672286346,76588512363067692086,21673375002950745234]
  phase_lower := by decide +kernel
  phase_upper := by decide +kernel
  accepted := by decide +kernel

def leaf0757 : Leaf 80 where
  rectangle := ⟨(31/100),(497/1600),(2199/3200),(551/800)⟩
  data := momentData0007
  roots := ![382513521859660363008,20623703616624237314,349563866640106622,76588473899350355165,21673374704334275422]
  phase_lower := by decide +kernel
  phase_upper := by decide +kernel
  accepted := by decide +kernel

def leaf0758 : Leaf 80 where
  rectangle := ⟨(31/100),(497/1600),(1097/1600),(2199/3200)⟩
  data := momentData0007
  roots := ![339330217173833947612,20625334223476840877,349483856239168051,76588473899350355165,21673374704334275422]
  phase_lower := by decide +kernel
  phase_upper := by decide +kernel
  accepted := by decide +kernel

def leaf0759 : Leaf 80 where
  rectangle := ⟨(497/1600),(249/800),(2189/3200),(1097/1600)⟩
  data := momentData0007
  roots := ![263525513843412554803,17543206689180988368,291397490758443559,76588512363067692086,21673375002950745234]
  phase_lower := by decide +kernel
  phase_upper := by decide +kernel
  accepted := by decide +kernel

def leaf0760 : Leaf 80 where
  rectangle := ⟨(497/1600),(249/800),(273/400),(2189/3200)⟩
  data := momentData0007
  roots := ![232424121556061176660,17544301201681980064,291315737475642485,76588512363067692086,21673375002950745234]
  phase_lower := by decide +kernel
  phase_upper := by decide +kernel
  accepted := by decide +kernel

def leaf0761 : Leaf 80 where
  rectangle := ⟨(31/100),(497/1600),(2189/3200),(1097/1600)⟩
  data := momentData0007
  roots := ![296869319478064266211,20626804573865174870,349402895812758043,76588473899350355165,21673374704334275422]
  phase_lower := by decide +kernel
  phase_upper := by decide +kernel
  accepted := by decide +kernel

def leaf0762 : Leaf 80 where
  rectangle := ⟨(993/3200),(497/1600),(273/400),(2189/3200)⟩
  data := momentData0007
  roots := ![219952926606924277954,18907302073836942470,319994796656567127,76588472559215352891,21673374704334275422]
  phase_lower := by decide +kernel
  phase_upper := by decide +kernel
  accepted := by decide +kernel

def leaf0763 : Leaf 80 where
  rectangle := ⟨(31/100),(993/3200),(4373/6400),(2189/3200)⟩
  data := momentData0007
  roots := ![186169557390782159280,20388373601781597327,347711091182409800,76588453448472780519,21673374556148458084]
  phase_lower := by decide +kernel
  phase_upper := by decide +kernel
  accepted := by decide +kernel

def leaf0764 : Leaf 80 where
  rectangle := ⟨(31/100),(993/3200),(273/400),(4373/6400)⟩
  data := momentData0007
  roots := ![165354859855494458443,20388760894357950555,347690546240196955,76588453448472780519,21673374556148458084]
  phase_lower := by decide +kernel
  phase_upper := by decide +kernel
  accepted := by decide +kernel

def leaf0765 : Leaf 80 where
  rectangle := ⟨(503/1600),(63/200),(2179/3200),(273/400)⟩
  data := momentData0007
  roots := ![355820622320153344597,234689663252160206,106890884632198700,76588749724392494735,21673376858782845142]
  phase_lower := by decide +kernel
  phase_upper := by decide +kernel
  accepted := by decide +kernel

def leaf0766 : Leaf 80 where
  rectangle := ⟨(503/1600),(63/200),(1087/1600),(2179/3200)⟩
  data := momentData0007
  roots := ![401860989774104427816,213328582784379074,107251404888838746,76588749724392494735,21673376858782845142]
  phase_lower := by decide +kernel
  phase_upper := by decide +kernel
  accepted := by decide +kernel

def leaf0767 : Leaf 80 where
  rectangle := ⟨(251/800),(503/1600),(2179/3200),(273/400)⟩
  data := momentData0007
  roots := ![341878295447585023287,2076999148090356835,58500911791120267,76588709371519415898,21673376541719739439]
  phase_lower := by decide +kernel
  phase_upper := by decide +kernel
  accepted := by decide +kernel

end Erdos513.Certificates.ArithmeticA8Data
