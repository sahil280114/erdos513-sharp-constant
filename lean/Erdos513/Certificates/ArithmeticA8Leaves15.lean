import Erdos513.Certificates.ArithmeticA8Moments00
import Erdos513.Certificates.ArithmeticA8Moments06
import Erdos513.Certificates.ArithmeticA8Moments07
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

def leaf0960 : Leaf 80 where
  rectangle := ⟨(1987/6400),(497/1600),(4303/6400),(8611/12800)⟩
  data := momentData0049
  roots := ![30362975240536713416,368448722906918798,616466361658090683898,17210288413612716521,12469757788562250696]
  phase_lower := by decide +kernel
  phase_upper := by decide +kernel
  accepted := by decide +kernel

def leaf0961 : Leaf 80 where
  rectangle := ⟨(993/3200),(1987/6400),(8611/12800),(1077/1600)⟩
  data := momentData0050
  roots := ![31820757155775011906,419754871135289345,411690291543141440835,17137302978677549436,13065165117230534866]
  phase_lower := by decide +kernel
  phase_upper := by decide +kernel
  accepted := by decide +kernel

def leaf0962 : Leaf 80 where
  rectangle := ⟨(993/3200),(1987/6400),(4303/6400),(8611/12800)⟩
  data := momentData0050
  roots := ![30985726300033986299,419604704238472353,411691283402268187616,17137302978677549436,13065165117230534866]
  phase_lower := by decide +kernel
  phase_upper := by decide +kernel
  accepted := by decide +kernel

def leaf0963 : Leaf 80 where
  rectangle := ⟨(1987/6400),(497/1600),(8601/12800),(4303/6400)⟩
  data := momentData0051
  roots := ![31809233000101987195,416741466037358078,667319021866712806222,21107073656712224384,12161325187863509615]
  phase_lower := by decide +kernel
  phase_upper := by decide +kernel
  accepted := by decide +kernel

def leaf0964 : Leaf 80 where
  rectangle := ⟨(1987/6400),(497/1600),(2149/3200),(8601/12800)⟩
  data := momentData0051
  roots := ![30846123848129557510,416585775337451986,667320644567344856890,21107073656712224384,12161325187863509615]
  phase_lower := by decide +kernel
  phase_upper := by decide +kernel
  accepted := by decide +kernel

def leaf0965 : Leaf 80 where
  rectangle := ⟨(993/3200),(1987/6400),(8601/12800),(4303/6400)⟩
  data := momentData0050
  roots := ![37490085839924215505,419453944214054424,411692269411910146416,17137302978677549436,13065165117230534866]
  phase_lower := by decide +kernel
  phase_upper := by decide +kernel
  accepted := by decide +kernel

def leaf0966 : Leaf 80 where
  rectangle := ⟨(993/3200),(1987/6400),(2149/3200),(8601/12800)⟩
  data := momentData0050
  roots := ![44028007253943867808,419302591459371225,411693249548226222835,17137302978677549436,13065165117230534866]
  phase_lower := by decide +kernel
  phase_upper := by decide +kernel
  accepted := by decide +kernel

def leaf0967 : Leaf 80 where
  rectangle := ⟨(397/1280),(993/3200),(8611/12800),(1077/1600)⟩
  data := momentData0054
  roots := ![30854267439092211018,344472578277409356,483043756429871563411,13699573263771785021,12929286971577367609]
  phase_lower := by decide +kernel
  phase_upper := by decide +kernel
  accepted := by decide +kernel

def leaf0968 : Leaf 80 where
  rectangle := ⟨(397/1280),(993/3200),(4303/6400),(8611/12800)⟩
  data := momentData0054
  roots := ![29927248096068853655,344527480809611741,483044924975796030530,13699573263771785021,12929286971577367609]
  phase_lower := by decide +kernel
  phase_upper := by decide +kernel
  accepted := by decide +kernel

def leaf0969 : Leaf 80 where
  rectangle := ⟨(31/100),(397/1280),(8611/12800),(1077/1600)⟩
  data := momentData0053
  roots := ![34784238712554523314,744632761355556033,481209932875345531805,13597455345961252278,12937366871112545680]
  phase_lower := by decide +kernel
  phase_upper := by decide +kernel
  accepted := by decide +kernel

def leaf0970 : Leaf 80 where
  rectangle := ⟨(31/100),(397/1280),(4303/6400),(8611/12800)⟩
  data := momentData0053
  roots := ![29594167441697564878,744944844739750298,481211096884414689680,13597455345961252278,12937366871112545680]
  phase_lower := by decide +kernel
  phase_upper := by decide +kernel
  accepted := by decide +kernel

def leaf0971 : Leaf 80 where
  rectangle := ⟨(397/1280),(993/3200),(8601/12800),(4303/6400)⟩
  data := momentData0055
  roots := ![28414067557730635840,205265590202161315,535620006487459972451,20820817812713290389,12484996430536685326]
  phase_lower := by decide +kernel
  phase_upper := by decide +kernel
  accepted := by decide +kernel

def leaf0972 : Leaf 80 where
  rectangle := ⟨(397/1280),(993/3200),(2149/3200),(8601/12800)⟩
  data := momentData0055
  roots := ![31854856292030201234,204146530640244148,535621303588141671383,20820817812713290389,12484996430536685326]
  phase_lower := by decide +kernel
  phase_upper := by decide +kernel
  accepted := by decide +kernel

def leaf0973 : Leaf 80 where
  rectangle := ⟨(31/100),(397/1280),(8601/12800),(4303/6400)⟩
  data := momentData0056
  roots := ![31215941858705309891,366461007725747625,540417279187821516040,20214844239422508576,12488470932146824024]
  phase_lower := by decide +kernel
  phase_upper := by decide +kernel
  accepted := by decide +kernel

def leaf0974 : Leaf 80 where
  rectangle := ⟨(31/100),(397/1280),(2149/3200),(8601/12800)⟩
  data := momentData0056
  roots := ![30168703080304560122,366654185764045059,540418588155041561293,20214844239422508576,12488470932146824024]
  phase_lower := by decide +kernel
  phase_upper := by decide +kernel
  accepted := by decide +kernel

def leaf0975 : Leaf 80 where
  rectangle := ⟨(1987/6400),(497/1600),(8591/12800),(2149/3200)⟩
  data := momentData0057
  roots := ![28304199061662624652,195381197225335472,593825931413555901860,22982531479481329005,12224725952485699433]
  phase_lower := by decide +kernel
  phase_upper := by decide +kernel
  accepted := by decide +kernel

def leaf0976 : Leaf 80 where
  rectangle := ⟨(1987/6400),(497/1600),(4293/6400),(8591/12800)⟩
  data := momentData0057
  roots := ![27768579941603457271,192986557305960311,593827378188652025188,22982531479481329005,12224725952485699433]
  phase_lower := by decide +kernel
  phase_upper := by decide +kernel
  accepted := by decide +kernel

def leaf0977 : Leaf 80 where
  rectangle := ⟨(993/3200),(1987/6400),(8591/12800),(2149/3200)⟩
  data := momentData0057
  roots := ![34397902842949769656,176085213637920223,593812091464648468077,22982544854737540484,12224725863436501484]
  phase_lower := by decide +kernel
  phase_upper := by decide +kernel
  accepted := by decide +kernel

def leaf0978 : Leaf 80 where
  rectangle := ⟨(993/3200),(1987/6400),(4293/6400),(8591/12800)⟩
  data := momentData0057
  roots := ![28020682346768729021,174924826859687927,593813538175550469023,22982544854737540484,12224725863436501484]
  phase_lower := by decide +kernel
  phase_upper := by decide +kernel
  accepted := by decide +kernel

def leaf0979 : Leaf 80 where
  rectangle := ⟨(1987/6400),(497/1600),(8581/12800),(4293/6400)⟩
  data := momentData0060
  roots := ![30662054270325026668,336381273446776624,594753530659675433356,22961759090692624777,12210501274631682806]
  phase_lower := by decide +kernel
  phase_upper := by decide +kernel
  accepted := by decide +kernel

def leaf0980 : Leaf 80 where
  rectangle := ⟨(1987/6400),(497/1600),(67/100),(8581/12800)⟩
  data := momentData0060
  roots := ![29660267139036031636,336608978551010953,594754970267970123079,22961759090692624777,12210501274631682806]
  phase_lower := by decide +kernel
  phase_upper := by decide +kernel
  accepted := by decide +kernel

def leaf0981 : Leaf 80 where
  rectangle := ⟨(993/3200),(1987/6400),(8581/12800),(4293/6400)⟩
  data := momentData0061
  roots := ![31308143908365531794,393617177469139376,594251013414763158028,23001361417762347667,12212861790495271364]
  phase_lower := by decide +kernel
  phase_upper := by decide +kernel
  accepted := by decide +kernel

def leaf0982 : Leaf 80 where
  rectangle := ⟨(993/3200),(1987/6400),(67/100),(8581/12800)⟩
  data := momentData0061
  roots := ![30456511765833080418,393483498070214539,594252451834779290211,23001361417762347667,12212861790495271364]
  phase_lower := by decide +kernel
  phase_upper := by decide +kernel
  accepted := by decide +kernel

def leaf0983 : Leaf 80 where
  rectangle := ⟨(397/1280),(993/3200),(8591/12800),(2149/3200)⟩
  data := momentData0062
  roots := ![34593204774160213796,106446019518698559,593307186867457626719,23021650084886349506,12227077412401852333]
  phase_lower := by decide +kernel
  phase_upper := by decide +kernel
  accepted := by decide +kernel

def leaf0984 : Leaf 80 where
  rectangle := ⟨(397/1280),(993/3200),(4293/6400),(8591/12800)⟩
  data := momentData0062
  roots := ![28215006202831979439,105370641519190857,593308632336692426728,23021650084886349506,12227077412401852333]
  phase_lower := by decide +kernel
  phase_upper := by decide +kernel
  accepted := by decide +kernel

def leaf0985 : Leaf 80 where
  rectangle := ⟨(31/100),(397/1280),(8591/12800),(2149/3200)⟩
  data := momentData0063
  roots := ![31581413337680866336,400622162676676429,673645459379566750965,20415957888581494468,12057376348733554111]
  phase_lower := by decide +kernel
  phase_upper := by decide +kernel
  accepted := by decide +kernel

def leaf0986 : Leaf 80 where
  rectangle := ⟨(31/100),(397/1280),(4293/6400),(8591/12800)⟩
  data := momentData0063
  roots := ![30594838601994977666,400686225811044571,673647095786336249657,20415957888581494468,12057376348733554111]
  phase_lower := by decide +kernel
  phase_upper := by decide +kernel
  accepted := by decide +kernel

def leaf0987 : Leaf 80 where
  rectangle := ⟨(397/1280),(993/3200),(8581/12800),(4293/6400)⟩
  data := momentData0065
  roots := ![31489203529007769867,387154287744084631,593749346263905620880,23041295554562123510,12215204098411191878]
  phase_lower := by decide +kernel
  phase_upper := by decide +kernel
  accepted := by decide +kernel

def leaf0988 : Leaf 80 where
  rectangle := ⟨(397/1280),(993/3200),(67/100),(8581/12800)⟩
  data := momentData0065
  roots := ![30537977881197878671,387109369141958164,593750783472709380462,23041295554562123510,12215204098411191878]
  phase_lower := by decide +kernel
  phase_upper := by decide +kernel
  accepted := by decide +kernel

def leaf0989 : Leaf 80 where
  rectangle := ⟨(31/100),(397/1280),(8581/12800),(4293/6400)⟩
  data := momentData0066
  roots := ![30782672630041791085,333534603654483925,593242861848798255461,23080815805135671453,12217559342906618505]
  phase_lower := by decide +kernel
  phase_upper := by decide +kernel
  accepted := by decide +kernel

def leaf0990 : Leaf 80 where
  rectangle := ⟨(31/100),(397/1280),(67/100),(8581/12800)⟩
  data := momentData0066
  roots := ![29817056324019066305,333599714412094249,593244297847510284638,23080815805135671453,12217559342906618505]
  phase_lower := by decide +kernel
  phase_upper := by decide +kernel
  accepted := by decide +kernel

def leaf0991 : Leaf 80 where
  rectangle := ⟨(51/160),(8/25),(1067/1600),(67/100)⟩
  data := momentData0005
  roots := ![331819783605887555194,2594667598678040875,638259797825904563794,22382585041600640403,12091143965787024661]
  phase_lower := by decide +kernel
  phase_upper := by decide +kernel
  accepted := by decide +kernel

def leaf0992 : Leaf 80 where
  rectangle := ⟨(51/160),(8/25),(531/800),(1067/1600)⟩
  data := momentData0005
  roots := ![390642601698405040213,2275274714963847200,638354701850970206425,22382585041600640403,12091143965787024661]
  phase_lower := by decide +kernel
  phase_upper := by decide +kernel
  accepted := by decide +kernel

def leaf0993 : Leaf 80 where
  rectangle := ⟨(127/400),(51/160),(1067/1600),(67/100)⟩
  data := momentData0005
  roots := ![307606477643938401402,2424715060569872002,638137024113859994508,22382706240340818490,12091143143692382958]
  phase_lower := by decide +kernel
  phase_upper := by decide +kernel
  accepted := by decide +kernel

def leaf0994 : Leaf 80 where
  rectangle := ⟨(509/1600),(51/160),(531/800),(1067/1600)⟩
  data := momentData0005
  roots := ![328038178026118157123,1078436311151008101,638231849368321999312,22382628332834311778,12091143140510978999]
  phase_lower := by decide +kernel
  phase_upper := by decide +kernel
  accepted := by decide +kernel

def leaf0995 : Leaf 80 where
  rectangle := ⟨(127/400),(509/1600),(531/800),(1067/1600)⟩
  data := momentData0005
  roots := ![315322226136104572719,1039659305247929208,638170979440038556366,22382688831188477314,12091142735496221688]
  phase_lower := by decide +kernel
  phase_upper := by decide +kernel
  accepted := by decide +kernel

def leaf0996 : Leaf 80 where
  rectangle := ⟨(51/160),(8/25),(1057/1600),(531/800)⟩
  data := momentData0005
  roots := ![451594883915736745951,1954599053432315369,638445053851582691017,22382585041600640403,12091143965787024661]
  phase_lower := by decide +kernel
  phase_upper := by decide +kernel
  accepted := by decide +kernel

def leaf0997 : Leaf 80 where
  rectangle := ⟨(51/160),(8/25),(263/400),(2109/3200)⟩
  data := momentData0005
  roots := ![458562628370759422514,1444226908124458483,631686785967574198776,22382585041600640403,12091143965787024661]
  phase_lower := by decide +kernel
  phase_upper := by decide +kernel
  accepted := by decide +kernel

def leaf0998 : Leaf 80 where
  rectangle := ⟨(51/160),(8/25),(2109/3200),(1057/1600)⟩
  data := momentData0005
  roots := ![426732736886114412593,1605937935337756794,631666069426118375498,22382585041600640403,12091143965787024661]
  phase_lower := by decide +kernel
  phase_upper := by decide +kernel
  accepted := by decide +kernel

def leaf0999 : Leaf 80 where
  rectangle := ⟨(509/1600),(51/160),(1057/1600),(531/800)⟩
  data := momentData0005
  roots := ![387847968660350366903,836323239333706886,638322071336093981223,22382628332834311778,12091143140510978999]
  phase_lower := by decide +kernel
  phase_upper := by decide +kernel
  accepted := by decide +kernel

def leaf1000 : Leaf 80 where
  rectangle := ⟨(127/400),(509/1600),(2119/3200),(531/800)⟩
  data := momentData0005
  roots := ![288589450493945537011,821746654129485804,631440953842979924437,22382688831188477314,12091142735496221688]
  phase_lower := by decide +kernel
  phase_upper := by decide +kernel
  accepted := by decide +kernel

def leaf1001 : Leaf 80 where
  rectangle := ⟨(127/400),(509/1600),(1057/1600),(2119/3200)⟩
  data := momentData0005
  roots := ![318416282762564291835,720976219832024935,631462845781086680872,22382688831188477314,12091142735496221688]
  phase_lower := by decide +kernel
  phase_upper := by decide +kernel
  accepted := by decide +kernel

def leaf1002 : Leaf 80 where
  rectangle := ⟨(509/1600),(51/160),(2109/3200),(1057/1600)⟩
  data := momentData0005
  roots := ![362517966140290249030,571571791129638650,631544358190604689467,22382628332834311778,12091143140510978999]
  phase_lower := by decide +kernel
  phase_upper := by decide +kernel
  accepted := by decide +kernel

def leaf1003 : Leaf 80 where
  rectangle := ⟨(509/1600),(51/160),(263/400),(2109/3200)⟩
  data := momentData0005
  roots := ![393778627781972622300,449558719231788328,631565026141068206979,22382628332834311778,12091143140510978999]
  phase_lower := by decide +kernel
  phase_upper := by decide +kernel
  accepted := by decide +kernel

def leaf1004 : Leaf 80 where
  rectangle := ⟨(127/400),(509/1600),(2109/3200),(1057/1600)⟩
  data := momentData0005
  roots := ![348779475492015090676,620032034024921686,631484126698892371555,22382688831188477314,12091142735496221688]
  phase_lower := by decide +kernel
  phase_upper := by decide +kernel
  accepted := by decide +kernel

def leaf1005 : Leaf 80 where
  rectangle := ⟨(127/400),(509/1600),(263/400),(2109/3200)⟩
  data := momentData0005
  roots := ![379680601780599776399,518918207817728945,631504787330765098648,22382688831188477314,12091142735496221688]
  phase_lower := by decide +kernel
  phase_upper := by decide +kernel
  accepted := by decide +kernel

def leaf1006 : Leaf 80 where
  rectangle := ⟨(507/1600),(127/400),(1067/1600),(2139/3200)⟩
  data := momentData0005
  roots := ![190389678633891437834,1067578659795686324,631311879173617315814,22382748855195621704,12091142334440433794]
  phase_lower := by decide +kernel
  phase_upper := by decide +kernel
  accepted := by decide +kernel

def leaf1007 : Leaf 80 where
  rectangle := ⟨(507/1600),(127/400),(2139/3200),(67/100)⟩
  data := momentData0005
  roots := ![163049520588289032353,1146973947852633294,631287698391636406515,22382748855195621704,12091142334440433794]
  phase_lower := by decide +kernel
  phase_upper := by decide +kernel
  accepted := by decide +kernel

def leaf1008 : Leaf 80 where
  rectangle := ⟨(253/800),(507/1600),(2139/3200),(67/100)⟩
  data := momentData0005
  roots := ![151507724125657946539,1071228101555253773,631228225126109398377,22382808407645736887,12091141937312570549]
  phase_lower := by decide +kernel
  phase_upper := by decide +kernel
  accepted := by decide +kernel

def leaf1009 : Leaf 80 where
  rectangle := ⟨(253/800),(507/1600),(1067/1600),(2139/3200)⟩
  data := momentData0005
  roots := ![178491422556997695655,1012391505398551085,631252398918164084497,22382808407645736887,12091141937312570549]
  phase_lower := by decide +kernel
  phase_upper := by decide +kernel
  accepted := by decide +kernel

def leaf1010 : Leaf 80 where
  rectangle := ⟨(507/1600),(127/400),(2129/3200),(1067/1600)⟩
  data := momentData0005
  roots := ![218259509168732312490,988025289013518498,631335530090231814764,22382748855195621704,12091142334440433794]
  phase_lower := by decide +kernel
  phase_upper := by decide +kernel
  accepted := by decide +kernel

def leaf1011 : Leaf 80 where
  rectangle := ⟨(507/1600),(127/400),(531/800),(2129/3200)⟩
  data := momentData0005
  roots := ![246660632001117234688,908316942358941391,631358608802483345574,22382748855195621704,12091142334440433794]
  phase_lower := by decide +kernel
  phase_upper := by decide +kernel
  accepted := by decide +kernel

def leaf1012 : Leaf 80 where
  rectangle := ⟨(253/800),(507/1600),(2129/3200),(1067/1600)⟩
  data := momentData0005
  roots := ![206004497662198800088,953428424404932639,631276042595294475166,22382808407645736887,12091141937312570549]
  phase_lower := by decide +kernel
  phase_upper := by decide +kernel
  accepted := by decide +kernel

def leaf1013 : Leaf 80 where
  rectangle := ⟨(253/800),(507/1600),(531/800),(2129/3200)⟩
  data := momentData0005
  roots := ![234048576612940612309,894341120882288109,631299114014273509923,22382808407645736887,12091141937312570549]
  phase_lower := by decide +kernel
  phase_upper := by decide +kernel
  accepted := by decide +kernel

def leaf1014 : Leaf 80 where
  rectangle := ⟨(101/320),(253/800),(2139/3200),(67/100)⟩
  data := momentData0005
  roots := ![139988525182867411833,995771929474880276,631169106869594202924,22382867491317952947,12091141544081937122]
  phase_lower := by decide +kernel
  phase_upper := by decide +kernel
  accepted := by decide +kernel

def leaf1015 : Leaf 80 where
  rectangle := ⟨(101/320),(253/800),(1067/1600),(2139/3200)⟩
  data := momentData0005
  roots := ![166616466948818693604,957413065618284021,631193273712954137015,22382867491317952947,12091141544081937122]
  phase_lower := by decide +kernel
  phase_upper := by decide +kernel
  accepted := by decide +kernel

def leaf1016 : Leaf 80 where
  rectangle := ⟨(63/200),(101/320),(2139/3200),(67/100)⟩
  data := momentData0005
  roots := ![128491923759917428233,920625777823219680,631110342167317625329,22382926108980565841,12091141154717738689]
  phase_lower := by decide +kernel
  phase_upper := by decide +kernel
  accepted := by decide +kernel

def leaf1017 : Leaf 80 where
  rectangle := ⟨(63/200),(101/320),(1067/1600),(2139/3200)⟩
  data := momentData0005
  roots := ![154764811809354431684,902663893531824057,631134502103053963511,22382926108980565841,12091141154717738689]
  phase_lower := by decide +kernel
  phase_upper := by decide +kernel
  accepted := by decide +kernel

def leaf1018 : Leaf 80 where
  rectangle := ⟨(101/320),(253/800),(2129/3200),(1067/1600)⟩
  data := momentData0005
  roots := ![193773490159661840355,918959190744766091,631216910192818349711,22382867491317952947,12091141544081937122]
  phase_lower := by decide +kernel
  phase_upper := by decide +kernel
  accepted := by decide +kernel

def leaf1019 : Leaf 80 where
  rectangle := ⟨(101/320),(253/800),(531/800),(2129/3200)⟩
  data := momentData0005
  roots := ![221461229335942327586,880411725944649321,631239974360958048004,22382867491317952947,12091141544081937122]
  phase_lower := by decide +kernel
  phase_upper := by decide +kernel
  accepted := by decide +kernel

def leaf1020 : Leaf 80 where
  rectangle := ⟨(63/200),(101/320),(2129/3200),(1067/1600)⟩
  data := momentData0005
  roots := ![181566486661121433295,884638348301216614,631158131427707554143,22382926108980565841,12091141154717738689]
  phase_lower := by decide +kernel
  phase_upper := by decide +kernel
  accepted := by decide +kernel

def leaf1021 : Leaf 80 where
  rectangle := ⟨(63/200),(101/320),(531/800),(2129/3200)⟩
  data := momentData0005
  roots := ![208898590170122380521,866549725323286698,631181188387278140313,22382926108980565841,12091141154717738689]
  phase_lower := by decide +kernel
  phase_upper := by decide +kernel
  accepted := by decide +kernel

def leaf1022 : Leaf 80 where
  rectangle := ⟨(507/1600),(127/400),(2119/3200),(531/800)⟩
  data := momentData0005
  roots := ![275594657419670030939,828456757942313321,631381095137774618991,22382748855195621704,12091142334440433794]
  phase_lower := by decide +kernel
  phase_upper := by decide +kernel
  accepted := by decide +kernel

def leaf1023 : Leaf 80 where
  rectangle := ⟨(507/1600),(127/400),(1057/1600),(2119/3200)⟩
  data := momentData0005
  roots := ![305063186025097575666,748447905151857216,631402979766679336855,22382748855195621704,12091142334440433794]
  phase_lower := by decide +kernel
  phase_upper := by decide +kernel
  accepted := by decide +kernel

end Erdos513.Certificates.ArithmeticA8Data
