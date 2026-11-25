import Erdos513.Certificates.ArithmeticA3Moments00
import Erdos513.Certificates.ArithmeticA3Moments01

/- Original A3 integer rows with proposed endpoint enclosures. All proof
fields below are checked in the Lean kernel; no external computation is trusted. -/
set_option maxHeartbeats 0
set_option maxRecDepth 300000
set_option Elab.async false

namespace Erdos513.Certificates.ArithmeticA3Data
open ArithmeticA3Certificate ArithmeticRows EndpointInterval
open ArithmeticA2Certificate (MomentData)

def leaf0064 : Leaf 80 where
  rectangle := ⟨(7/100),(2/25),(33/80),(9/20)⟩
  data := momentData0023
  roots := ![102915256691478747978,15826374798799915545,19175410294082929475006,89243842550985067379590,93024110805583499273340]
  phase_lower := by decide +kernel
  phase_upper := by decide +kernel
  accepted := by decide +kernel

def leaf0065 : Leaf 80 where
  rectangle := ⟨(7/100),(2/25),(3/8),(33/80)⟩
  data := momentData0023
  roots := ![102915256691478747978,15826374798799915545,19175410294082929475006,89243842550985067379590,93024110805583499273340]
  phase_lower := by decide +kernel
  phase_upper := by decide +kernel
  accepted := by decide +kernel

def leaf0066 : Leaf 80 where
  rectangle := ⟨(3/50),(7/100),(33/80),(9/20)⟩
  data := momentData0023
  roots := ![88297161160031195182,11794834595038752460,19175206727651869757709,89243832315525272418497,93024110796807113762643]
  phase_lower := by decide +kernel
  phase_upper := by decide +kernel
  accepted := by decide +kernel

def leaf0067 : Leaf 80 where
  rectangle := ⟨(3/50),(7/100),(3/8),(33/80)⟩
  data := momentData0023
  roots := ![88297161160031195182,11794834595038752460,19175206727651869757709,89243832315525272418497,93024110796807113762643]
  phase_lower := by decide +kernel
  phase_upper := by decide +kernel
  accepted := by decide +kernel

def leaf0068 : Leaf 80 where
  rectangle := ⟨(7/100),(2/25),(27/80),(3/8)⟩
  data := momentData0024
  roots := ![82792874277261969143,15538111732829776265,13538597190789604433248,94126818599596551012074,92754797857286357903696]
  phase_lower := by decide +kernel
  phase_upper := by decide +kernel
  accepted := by decide +kernel

def leaf0069 : Leaf 80 where
  rectangle := ⟨(7/100),(2/25),(3/10),(27/80)⟩
  data := momentData0024
  roots := ![82792874277261969143,15538111732829776265,13538597190789604433248,94126818599596551012074,92754797857286357903696]
  phase_lower := by decide +kernel
  phase_upper := by decide +kernel
  accepted := by decide +kernel

def leaf0070 : Leaf 80 where
  rectangle := ⟨(3/50),(7/100),(27/80),(3/8)⟩
  data := momentData0024
  roots := ![71231073951677186131,11099855808389427576,13538877571950946873887,94126810241702705447297,92754797836384526909159]
  phase_lower := by decide +kernel
  phase_upper := by decide +kernel
  accepted := by decide +kernel

def leaf0071 : Leaf 80 where
  rectangle := ⟨(3/50),(7/100),(3/10),(27/80)⟩
  data := momentData0024
  roots := ![71231073951677186131,11099855808389427576,13538877571950946873887,94126810241702705447297,92754797836384526909159]
  phase_lower := by decide +kernel
  phase_upper := by decide +kernel
  accepted := by decide +kernel

def leaf0072 : Leaf 80 where
  rectangle := ⟨(1/20),(3/50),(33/80),(9/20)⟩
  data := momentData0025
  roots := ![84813588426555667421,8490267255627916723,22686623502045580470221,84093220991929780587883,92537546970233038655380]
  phase_lower := by decide +kernel
  phase_upper := by decide +kernel
  accepted := by decide +kernel

def leaf0073 : Leaf 80 where
  rectangle := ⟨(1/20),(3/50),(3/8),(33/80)⟩
  data := momentData0025
  roots := ![84813588426555667421,8490267255627916723,22686623502045580470221,84093220991929780587883,92537546970233038655380]
  phase_lower := by decide +kernel
  phase_upper := by decide +kernel
  accepted := by decide +kernel

def leaf0074 : Leaf 80 where
  rectangle := ⟨(1/25),(1/20),(33/80),(9/20)⟩
  data := momentData0025
  roots := ![68727343731243311238,6029203879925876150,22686438758123614512104,84093218529519350904018,92537546971081585039633]
  phase_lower := by decide +kernel
  phase_upper := by decide +kernel
  accepted := by decide +kernel

def leaf0075 : Leaf 80 where
  rectangle := ⟨(1/25),(1/20),(3/8),(33/80)⟩
  data := momentData0025
  roots := ![68727343731243311238,6029203879925876150,22686438758123614512104,84093218529519350904018,92537546971081585039633]
  phase_lower := by decide +kernel
  phase_upper := by decide +kernel
  accepted := by decide +kernel

def leaf0076 : Leaf 80 where
  rectangle := ⟨(1/20),(3/50),(27/80),(3/8)⟩
  data := momentData0026
  roots := ![72194093140634102762,8183321988879690806,18201923731311219208657,89146223811078502213815,92855573685646122715552]
  phase_lower := by decide +kernel
  phase_upper := by decide +kernel
  accepted := by decide +kernel

def leaf0077 : Leaf 80 where
  rectangle := ⟨(1/20),(3/50),(3/10),(27/80)⟩
  data := momentData0026
  roots := ![72194093140634102762,8183321988879690806,18201923731311219208657,89146223811078502213815,92855573685646122715552]
  phase_lower := by decide +kernel
  phase_upper := by decide +kernel
  accepted := by decide +kernel

def leaf0078 : Leaf 80 where
  rectangle := ⟨(1/25),(1/20),(27/80),(3/8)⟩
  data := momentData0026
  roots := ![60018853151378796289,5943518679600386539,18201939585822878996559,89146220804487763512310,92855573675047763508259]
  phase_lower := by decide +kernel
  phase_upper := by decide +kernel
  accepted := by decide +kernel

def leaf0079 : Leaf 80 where
  rectangle := ⟨(1/25),(1/20),(3/10),(27/80)⟩
  data := momentData0026
  roots := ![60018853151378796289,5943518679600386539,18201939585822878996559,89146220804487763512310,92855573675047763508259]
  phase_lower := by decide +kernel
  phase_upper := by decide +kernel
  accepted := by decide +kernel

def leaf0080 : Leaf 80 where
  rectangle := ⟨(3/50),(2/25),(9/40),(3/10)⟩
  data := momentData0027
  roots := ![125860278725847823055,25360929825008086506,5790845295448931553645,100550299136242609161702,91431444830481082719659]
  phase_lower := by decide +kernel
  phase_upper := by decide +kernel
  accepted := by decide +kernel

def leaf0081 : Leaf 80 where
  rectangle := ⟨(3/50),(2/25),(3/20),(9/40)⟩
  data := momentData0027
  roots := ![125860278725847823055,25360929825008086506,5790845295448931553645,100550299136242609161702,91431444830481082719659]
  phase_lower := by decide +kernel
  phase_upper := by decide +kernel
  accepted := by decide +kernel

def leaf0082 : Leaf 80 where
  rectangle := ⟨(1/20),(3/50),(21/80),(3/10)⟩
  data := momentData0027
  roots := ![49030400745796061418,8365455472436320095,5791006071720257160195,100550301231116315262746,91431444819878756991530]
  phase_lower := by decide +kernel
  phase_upper := by decide +kernel
  accepted := by decide +kernel

def leaf0083 : Leaf 80 where
  rectangle := ⟨(1/20),(3/50),(9/40),(21/80)⟩
  data := momentData0027
  roots := ![49030400745796061418,8365455472436320095,5791006071720257160195,100550301231116315262746,91431444819878756991530]
  phase_lower := by decide +kernel
  phase_upper := by decide +kernel
  accepted := by decide +kernel

def leaf0084 : Leaf 80 where
  rectangle := ⟨(1/25),(1/20),(21/80),(3/10)⟩
  data := momentData0027
  roots := ![88220157865190775106,13672566120157201874,5791113464352370066324,100550302546702395071313,91431444818654302750906]
  phase_lower := by decide +kernel
  phase_upper := by decide +kernel
  accepted := by decide +kernel

def leaf0085 : Leaf 80 where
  rectangle := ⟨(1/25),(1/20),(9/40),(21/80)⟩
  data := momentData0027
  roots := ![88220157865190775106,13672566120157201874,5791113464352370066324,100550302546702395071313,91431444818654302750906]
  phase_lower := by decide +kernel
  phase_upper := by decide +kernel
  accepted := by decide +kernel

def leaf0086 : Leaf 80 where
  rectangle := ⟨(1/25),(3/50),(3/20),(9/40)⟩
  data := momentData0027
  roots := ![89371559706747825969,13672566120157201874,5791128118496192774190,100550302805408483178145,91431444820372410516111]
  phase_lower := by decide +kernel
  phase_upper := by decide +kernel
  accepted := by decide +kernel

def leaf0087 : Leaf 80 where
  rectangle := ⟨(1/25),(2/25),0,(3/20)⟩
  data := momentData0028
  roots := ![92503532674471125161,24194706356161156472,934219861198176636,105074481377888821755641,89831735913036665036290]
  phase_lower := by decide +kernel
  phase_upper := by decide +kernel
  accepted := by decide +kernel

def leaf0088 : Leaf 80 where
  rectangle := ⟨(23/200),(3/25),(93/160),(3/5)⟩
  data := momentData0032
  roots := ![132370682186630158210,21394848757612842968,47423095984906228408404,60105475765187331328263,83856175150355540779819]
  phase_lower := by decide +kernel
  phase_upper := by decide +kernel
  accepted := by decide +kernel

def leaf0089 : Leaf 80 where
  rectangle := ⟨(23/200),(3/25),(9/16),(93/160)⟩
  data := momentData0032
  roots := ![132370682186630158210,21394848757612842968,47423095984906228408404,60105475765187331328263,83856175150355540779819]
  phase_lower := by decide +kernel
  phase_upper := by decide +kernel
  accepted := by decide +kernel

def leaf0090 : Leaf 80 where
  rectangle := ⟨(11/100),(23/200),(93/160),(3/5)⟩
  data := momentData0032
  roots := ![125973714006984072328,19722098386656705680,47422069830309462058707,60105493971230464781942,83856175207521542877411]
  phase_lower := by decide +kernel
  phase_upper := by decide +kernel
  accepted := by decide +kernel

def leaf0091 : Leaf 80 where
  rectangle := ⟨(11/100),(23/200),(9/16),(93/160)⟩
  data := momentData0032
  roots := ![125973714006984072328,19722098386656705680,47422069830309462058707,60105493971230464781942,83856175207521542877411]
  phase_lower := by decide +kernel
  phase_upper := by decide +kernel
  accepted := by decide +kernel

def leaf0092 : Leaf 80 where
  rectangle := ⟨(23/200),(3/25),(87/160),(9/16)⟩
  data := momentData0033
  roots := ![113047874639278880508,20648107634380232889,42836410017494446101764,65671995587267823827792,86399664699711338850194]
  phase_lower := by decide +kernel
  phase_upper := by decide +kernel
  accepted := by decide +kernel

def leaf0093 : Leaf 80 where
  rectangle := ⟨(23/200),(3/25),(21/40),(87/160)⟩
  data := momentData0033
  roots := ![113047874639278880508,20648107634380232889,42836410017494446101764,65671995587267823827792,86399664699711338850194]
  phase_lower := by decide +kernel
  phase_upper := by decide +kernel
  accepted := by decide +kernel

def leaf0094 : Leaf 80 where
  rectangle := ⟨(11/100),(23/200),(87/160),(9/16)⟩
  data := momentData0031
  roots := ![119376350607937258189,19420531690509704012,47427206515357895069575,61465157029084146673448,84188449809940357389698]
  phase_lower := by decide +kernel
  phase_upper := by decide +kernel
  accepted := by decide +kernel

def leaf0095 : Leaf 80 where
  rectangle := ⟨(11/100),(23/200),(21/40),(87/160)⟩
  data := momentData0031
  roots := ![119376350607937258189,19420531690509704012,47427206515357895069575,61465157029084146673448,84188449809940357389698]
  phase_lower := by decide +kernel
  phase_upper := by decide +kernel
  accepted := by decide +kernel

def leaf0096 : Leaf 80 where
  rectangle := ⟨(21/200),(11/100),(93/160),(3/5)⟩
  data := momentData0034
  roots := ![116575094323457963920,17919996102990612350,44329762592485243893329,60119979738427632125945,83935711780915956418827]
  phase_lower := by decide +kernel
  phase_upper := by decide +kernel
  accepted := by decide +kernel

def leaf0097 : Leaf 80 where
  rectangle := ⟨(21/200),(11/100),(9/16),(93/160)⟩
  data := momentData0034
  roots := ![116575094323457963920,17919996102990612350,44329762592485243893329,60119979738427632125945,83935711780915956418827]
  phase_lower := by decide +kernel
  phase_upper := by decide +kernel
  accepted := by decide +kernel

def leaf0098 : Leaf 80 where
  rectangle := ⟨(1/10),(21/200),(93/160),(3/5)⟩
  data := momentData0034
  roots := ![112710225504934044144,16167423829967515515,44329115338224329947053,60119993009063091934726,83935711706449234723943]
  phase_lower := by decide +kernel
  phase_upper := by decide +kernel
  accepted := by decide +kernel

def leaf0099 : Leaf 80 where
  rectangle := ⟨(1/10),(21/200),(9/16),(93/160)⟩
  data := momentData0034
  roots := ![112710225504934044144,16167423829967515515,44329115338224329947053,60119993009063091934726,83935711706449234723943]
  phase_lower := by decide +kernel
  phase_upper := by decide +kernel
  accepted := by decide +kernel

def leaf0100 : Leaf 80 where
  rectangle := ⟨(21/200),(11/100),(87/160),(9/16)⟩
  data := momentData0035
  roots := ![105694370281514453624,17555476598937299206,37641062402838523612764,70019036372092343228340,88738344530655847288920]
  phase_lower := by decide +kernel
  phase_upper := by decide +kernel
  accepted := by decide +kernel

def leaf0101 : Leaf 80 where
  rectangle := ⟨(21/200),(11/100),(21/40),(87/160)⟩
  data := momentData0035
  roots := ![105694370281514453624,17555476598937299206,37641062402838523612764,70019036372092343228340,88738344530655847288920]
  phase_lower := by decide +kernel
  phase_upper := by decide +kernel
  accepted := by decide +kernel

def leaf0102 : Leaf 80 where
  rectangle := ⟨(1/10),(21/200),(87/160),(9/16)⟩
  data := momentData0035
  roots := ![99229229212726477387,15686615333503751593,37640191309637631098322,70019045765444299559607,88738344805370106011654]
  phase_lower := by decide +kernel
  phase_upper := by decide +kernel
  accepted := by decide +kernel

def leaf0103 : Leaf 80 where
  rectangle := ⟨(1/10),(21/200),(21/40),(87/160)⟩
  data := momentData0035
  roots := ![99229229212726477387,15686615333503751593,37640191309637631098322,70019045765444299559607,88738344805370106011654]
  phase_lower := by decide +kernel
  phase_upper := by decide +kernel
  accepted := by decide +kernel

def leaf0104 : Leaf 80 where
  rectangle := ⟨(11/100),(3/25),(39/80),(21/40)⟩
  data := momentData0036
  roots := ![174668272406399353340,37716570809684747426,26496669073874724982866,86049686274870215839643,92302020271107109172929]
  phase_lower := by decide +kernel
  phase_upper := by decide +kernel
  accepted := by decide +kernel

def leaf0105 : Leaf 80 where
  rectangle := ⟨(11/100),(3/25),(9/20),(39/80)⟩
  data := momentData0036
  roots := ![174668272406399353340,37716570809684747426,26496669073874724982866,86049686274870215839643,92302020271107109172929]
  phase_lower := by decide +kernel
  phase_upper := by decide +kernel
  accepted := by decide +kernel

def leaf0106 : Leaf 80 where
  rectangle := ⟨(1/10),(11/100),(39/80),(21/40)⟩
  data := momentData0036
  roots := ![157749198733875866958,31605547098408426752,26495768600195660545554,86049653238490786288681,92302020576083541513010]
  phase_lower := by decide +kernel
  phase_upper := by decide +kernel
  accepted := by decide +kernel

def leaf0107 : Leaf 80 where
  rectangle := ⟨(1/10),(11/100),(9/20),(39/80)⟩
  data := momentData0036
  roots := ![157749198733875866958,31605547098408426752,26495768600195660545554,86049653238490786288681,92302020576083541513010]
  phase_lower := by decide +kernel
  phase_upper := by decide +kernel
  accepted := by decide +kernel

def leaf0108 : Leaf 80 where
  rectangle := ⟨(19/200),(1/10),(93/160),(3/5)⟩
  data := momentData0038
  roots := ![109548829979716659237,14968223254620320568,48114821447141218322442,55852114920134570916243,81292034293271898501790]
  phase_lower := by decide +kernel
  phase_upper := by decide +kernel
  accepted := by decide +kernel

def leaf0109 : Leaf 80 where
  rectangle := ⟨(19/200),(1/10),(9/16),(93/160)⟩
  data := momentData0038
  roots := ![109548829979716659237,14968223254620320568,48114821447141218322442,55852114920134570916243,81292034293271898501790]
  phase_lower := by decide +kernel
  phase_upper := by decide +kernel
  accepted := by decide +kernel

def leaf0110 : Leaf 80 where
  rectangle := ⟨(9/100),(19/200),(93/160),(3/5)⟩
  data := momentData0038
  roots := ![105856895684593043406,13156834789138916227,48114357999297799325404,55852123361592859114021,81292034189432705686334]
  phase_lower := by decide +kernel
  phase_upper := by decide +kernel
  accepted := by decide +kernel

def leaf0111 : Leaf 80 where
  rectangle := ⟨(9/100),(19/200),(9/16),(93/160)⟩
  data := momentData0038
  roots := ![105856895684593043406,13156834789138916227,48114357999297799325404,55852123361592859114021,81292034189432705686334]
  phase_lower := by decide +kernel
  phase_upper := by decide +kernel
  accepted := by decide +kernel

def leaf0112 : Leaf 80 where
  rectangle := ⟨(19/200),(1/10),(21/40),(9/16)⟩
  data := momentData0039
  roots := ![98747998514523830811,14399422652760755903,42468535870976621441247,65175344225578139170567,86242417506924929692630]
  phase_lower := by decide +kernel
  phase_upper := by decide +kernel
  accepted := by decide +kernel

def leaf0113 : Leaf 80 where
  rectangle := ⟨(9/100),(19/200),(21/40),(9/16)⟩
  data := momentData0039
  roots := ![91465647834697737543,13012219673166015412,42467888433562702452549,65175351398597983986641,86242417656247336771674]
  phase_lower := by decide +kernel
  phase_upper := by decide +kernel
  accepted := by decide +kernel

def leaf0114 : Leaf 80 where
  rectangle := ⟨(17/200),(9/100),(93/160),(3/5)⟩
  data := momentData0040
  roots := ![96101056622247342657,11962346588361809384,45206607418640089716250,60450789242016417075431,84036101396248932470854]
  phase_lower := by decide +kernel
  phase_upper := by decide +kernel
  accepted := by decide +kernel

def leaf0115 : Leaf 80 where
  rectangle := ⟨(17/200),(9/100),(9/16),(93/160)⟩
  data := momentData0040
  roots := ![96101056622247342657,11962346588361809384,45206607418640089716250,60450789242016417075431,84036101396248932470854]
  phase_lower := by decide +kernel
  phase_upper := by decide +kernel
  accepted := by decide +kernel

def leaf0116 : Leaf 80 where
  rectangle := ⟨(2/25),(17/200),(93/160),(3/5)⟩
  data := momentData0040
  roots := ![91504127561624783305,10409695008680976852,45206286769388710812551,60450794741316034778959,84036101310787040311025]
  phase_lower := by decide +kernel
  phase_upper := by decide +kernel
  accepted := by decide +kernel

def leaf0117 : Leaf 80 where
  rectangle := ⟨(2/25),(17/200),(9/16),(93/160)⟩
  data := momentData0040
  roots := ![91504127561624783305,10409695008680976852,45206286769388710812551,60450794741316034778959,84036101310787040311025]
  phase_lower := by decide +kernel
  phase_upper := by decide +kernel
  accepted := by decide +kernel

def leaf0118 : Leaf 80 where
  rectangle := ⟨(2/25),(9/100),(21/40),(9/16)⟩
  data := momentData0037
  roots := ![178970646777651982712,22162179223664465056,39313998124502358615592,65506957031331195721416,86942407160354319934548]
  phase_lower := by decide +kernel
  phase_upper := by decide +kernel
  accepted := by decide +kernel

def leaf0119 : Leaf 80 where
  rectangle := ⟨(9/100),(1/10),(39/80),(21/40)⟩
  data := momentData0041
  roots := ![154375637559893564192,26092918982753003109,27641515488812743381739,81305931499929663183949,91938462896098531671254]
  phase_lower := by decide +kernel
  phase_upper := by decide +kernel
  accepted := by decide +kernel

def leaf0120 : Leaf 80 where
  rectangle := ⟨(9/100),(1/10),(9/20),(39/80)⟩
  data := momentData0041
  roots := ![154375637559893564192,26092918982753003109,27641515488812743381739,81305931499929663183949,91938462896098531671254]
  phase_lower := by decide +kernel
  phase_upper := by decide +kernel
  accepted := by decide +kernel

def leaf0121 : Leaf 80 where
  rectangle := ⟨(2/25),(9/100),(39/80),(21/40)⟩
  data := momentData0041
  roots := ![139199484403521631693,21091205160538742879,27640506696258471085874,81305923797039988539954,91938463090266010315798]
  phase_lower := by decide +kernel
  phase_upper := by decide +kernel
  accepted := by decide +kernel

def leaf0122 : Leaf 80 where
  rectangle := ⟨(2/25),(9/100),(9/20),(39/80)⟩
  data := momentData0041
  roots := ![139199484403521631693,21091205160538742879,27640506696258471085874,81305923797039988539954,91938463090266010315798]
  phase_lower := by decide +kernel
  phase_upper := by decide +kernel
  accepted := by decide +kernel

def leaf0123 : Leaf 80 where
  rectangle := ⟨(11/100),(3/25),(33/80),(9/20)⟩
  data := momentData0043
  roots := ![117306437318470650307,35105999004593500334,13125458063850371479446,95367567588049692208018,92600637229297663291013]
  phase_lower := by decide +kernel
  phase_upper := by decide +kernel
  accepted := by decide +kernel

def leaf0124 : Leaf 80 where
  rectangle := ⟨(11/100),(3/25),(3/8),(33/80)⟩
  data := momentData0043
  roots := ![117306437318470650307,35105999004593500334,13125458063850371479446,95367567588049692208018,92600637229297663291013]
  phase_lower := by decide +kernel
  phase_upper := by decide +kernel
  accepted := by decide +kernel

def leaf0125 : Leaf 80 where
  rectangle := ⟨(1/10),(11/100),(33/80),(9/20)⟩
  data := momentData0043
  roots := ![108563056421626935064,29734758996369535938,13126169864226701023361,95367501568288558906458,92600637153135355939323]
  phase_lower := by decide +kernel
  phase_upper := by decide +kernel
  accepted := by decide +kernel

def leaf0126 : Leaf 80 where
  rectangle := ⟨(1/10),(11/100),(3/8),(33/80)⟩
  data := momentData0043
  roots := ![108563056421626935064,29734758996369535938,13126169864226701023361,95367501568288558906458,92600637153135355939323]
  phase_lower := by decide +kernel
  phase_upper := by decide +kernel
  accepted := by decide +kernel

def leaf0127 : Leaf 80 where
  rectangle := ⟨(11/100),(3/25),(3/10),(3/8)⟩
  data := momentData0044
  roots := ![77549199960739687435,32887573375719830828,4693661220847368643347,102267430941257360700679,90677263794733884232568]
  phase_lower := by decide +kernel
  phase_upper := by decide +kernel
  accepted := by decide +kernel

end Erdos513.Certificates.ArithmeticA3Data
