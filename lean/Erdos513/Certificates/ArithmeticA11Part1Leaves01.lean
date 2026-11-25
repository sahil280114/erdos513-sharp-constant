import Erdos513.Certificates.ArithmeticA11Part1Moments

/- Original A11 rows, Howe--Huffman--Kohlmeyer--Kruer, Hexagon 2611.00583v1.
AI-assisted certificate generation. Every proof field is kernel checked;
the external arithmetic only proposes witnesses. -/
set_option maxHeartbeats 0
set_option maxRecDepth 300000
set_option Elab.async false

namespace Erdos513.Certificates.ArithmeticA11Part1Data
open ArithmeticWindowCertificate ArithmeticRows EndpointInterval
open ArithmeticGroupedMoments

def leaf0032 : Leaf 80 window where
  rectangle := ⟨(617/2000),(247/800),(5379/8000),(8619/12800)⟩
  data := momentData0000
  roots := ![120559903581174877732,33050173874701181206,5161271289250842370,324564946966988,147031017257304,2200709657605298912,78969412984478991,596582080812177]
  phase_lower := by decide +kernel
  phase_upper := by decide +kernel
  accepted := by decide +kernel

def leaf0033 : Leaf 80 window where
  rectangle := ⟨(247/800),(309/1000),(42969/64000),(5379/8000)⟩
  data := momentData0000
  roots := ![110273967636239433422,29682552603908783599,4635531754230750018,334431249049050,148183312533587,2200709657583050863,78969412984478991,596582080812177]
  phase_lower := by decide +kernel
  phase_upper := by decide +kernel
  accepted := by decide +kernel

def leaf0034 : Leaf 80 window where
  rectangle := ⟨(247/800),(309/1000),(21453/32000),(42969/64000)⟩
  data := momentData0000
  roots := ![102781806110430284909,26903831456029593175,4122114247843136210,323437289348972,149321636667047,2200709657583050863,78969412984478991,596582080812177]
  phase_lower := by decide +kernel
  phase_upper := by decide +kernel
  accepted := by decide +kernel

def leaf0035 : Leaf 80 window where
  rectangle := ⟨(617/2000),(247/800),(42969/64000),(5379/8000)⟩
  data := momentData0000
  roots := ![112798311665511086308,30239636437037179515,4643780457585404816,313430999895595,148178656217957,2200709657605298912,78969412984478991,596582080812177]
  phase_lower := by decide +kernel
  phase_upper := by decide +kernel
  accepted := by decide +kernel

def leaf0036 : Leaf 80 window where
  rectangle := ⟨(617/2000),(247/800),(21453/32000),(42969/64000)⟩
  data := momentData0000
  roots := ![105222811045596194810,27464496817873669986,4130239820420068304,302272982749821,149317674174302,2200709657605298912,78969412984478991,596582080812177]
  phase_lower := by decide +kernel
  phase_upper := by decide +kernel
  accepted := by decide +kernel

def leaf0037 : Leaf 80 window where
  rectangle := ⟨(247/800),(309/1000),(42843/64000),(21453/32000)⟩
  data := momentData0000
  roots := ![95476411005753803206,24160663195046124144,3612674372010733638,312418895598990,150451237388164,2200709657583050863,78969412984478991,596582080812177]
  phase_lower := by decide +kernel
  phase_upper := by decide +kernel
  accepted := by decide +kernel

def leaf0038 : Leaf 80 window where
  rectangle := ⟨(247/800),(309/1000),(2139/3200),(42843/64000)⟩
  data := momentData0000
  roots := ![88358362872267422153,21453196648868707641,3107239180154470004,301376534253874,151572013473510,2200709657583050863,78969412984478991,596582080812177]
  phase_lower := by decide +kernel
  phase_upper := by decide +kernel
  accepted := by decide +kernel

def leaf0039 : Leaf 80 window where
  rectangle := ⟨(617/2000),(247/800),(42843/64000),(21453/32000)⟩
  data := momentData0000
  roots := ![97833983187133886275,24724903991533877925,3620676464577309050,291091368766382,150447969662024,2200709657605298912,78969412984478991,596582080812177]
  phase_lower := by decide +kernel
  phase_upper := by decide +kernel
  accepted := by decide +kernel

def leaf0040 : Leaf 80 window where
  rectangle := ⟨(617/2000),(247/800),(2139/3200),(42843/64000)⟩
  data := momentData0000
  roots := ![90632409181209947387,22021006702049969746,3115117446442652033,279886634593642,151569441412627,2200709657605298912,78969412984478991,596582080812177]
  phase_lower := by decide +kernel
  phase_upper := by decide +kernel
  accepted := by decide +kernel

def leaf0041 : Leaf 80 window where
  rectangle := ⟨(247/800),(309/1000),(42717/64000),(2139/3200)⟩
  data := momentData0000
  roots := ![81428241867156467356,18781580409137561251,2605835693782671343,290312102372636,152684918810380,2200709657583050863,78969412984478991,596582080812177]
  phase_lower := by decide +kernel
  phase_upper := by decide +kernel
  accepted := by decide +kernel

def leaf0042 : Leaf 80 window where
  rectangle := ⟨(247/800),(309/1000),(21327/32000),(42717/64000)⟩
  data := momentData0000
  roots := ![74686627740052221227,16145962824997075671,2108566644979417789,279231955353252,153789753346749,2200709657583050863,78969412984478991,596582080812177]
  phase_lower := by decide +kernel
  phase_upper := by decide +kernel
  accepted := by decide +kernel

def leaf0043 : Leaf 80 window where
  rectangle := ⟨(617/2000),(247/800),(42717/64000),(2139/3200)⟩
  data := momentData0000
  roots := ![83618669729697603739,19352953456971163158,2613589790515344412,268660812233894,152683043819282,2200709657605298912,78969412984478991,596582080812177]
  phase_lower := by decide +kernel
  phase_upper := by decide +kernel
  accepted := by decide +kernel

def leaf0044 : Leaf 80 window where
  rectangle := ⟨(617/2000),(247/800),(21327/32000),(42717/64000)⟩
  data := momentData0000
  roots := ![76793345130583030982,16720892521139568199,2116196048126637729,257420255550780,153788576427216,2200709657605298912,78969412984478991,596582080812177]
  phase_lower := by decide +kernel
  phase_upper := by decide +kernel
  accepted := by decide +kernel

def leaf0045 : Leaf 80 window where
  rectangle := ⟨(247/800),(309/1000),(1329/2000),(42591/64000)⟩
  data := momentData0000
  roots := ![61771236991968819717,10983315770006823778,1126410692641998730,257013801375226,155972993951652,2200709657583050863,78969412984478991,596582080812177]
  phase_lower := by decide +kernel
  phase_upper := by decide +kernel
  accepted := by decide +kernel

def leaf0046 : Leaf 80 window where
  rectangle := ⟨(247/800),(309/1000),(42591/64000),(21327/32000)⟩
  data := momentData0000
  roots := ![68134099818270224842,13546491996837888524,1615432333857813023,268133886744029,154885981106832,2200709657583050863,78969412984478991,596582080812177]
  phase_lower := by decide +kernel
  phase_upper := by decide +kernel
  accepted := by decide +kernel

def leaf0047 : Leaf 80 window where
  rectangle := ⟨(617/2000),(247/800),(42591/64000),(21327/32000)⟩
  data := momentData0000
  roots := ![70157015263211040223,14124971910433834937,1622936587099257286,246162716710799,154885503093143,2200709657605298912,78969412984478991,596582080812177]
  phase_lower := by decide +kernel
  phase_upper := by decide +kernel
  accepted := by decide +kernel

def leaf0048 : Leaf 80 window where
  rectangle := ⟨(617/2000),(247/800),(1329/2000),(42591/64000)⟩
  data := momentData0000
  roots := ![63710259573450940084,11565339385480686407,1133789461574240941,234884050398095,155973215563329,2200709657605298912,78969412984478991,596582080812177]
  phase_lower := by decide +kernel
  phase_upper := by decide +kernel
  accepted := by decide +kernel

def leaf0049 : Leaf 80 window where
  rectangle := ⟨(247/800),(309/1000),(21201/32000),(8493/12800)⟩
  data := momentData0000
  roots := ![69918190355449743200,13257597952608322687,1665400035485676957,234709515787221,158118974528632,2200709657583050863,78969412984478991,596582080812177]
  phase_lower := by decide +kernel
  phase_upper := by decide +kernel
  accepted := by decide +kernel

def leaf0050 : Leaf 80 window where
  rectangle := ⟨(247/800),(309/1000),(8493/12800),(1329/2000)⟩
  data := momentData0000
  roots := ![63277838008644206910,10651353868461567399,1171421046272342368,245872182267466,157050691725875,2200709657583050863,78969412984478991,596582080812177]
  phase_lower := by decide +kernel
  phase_upper := by decide +kernel
  accepted := by decide +kernel

def leaf0051 : Leaf 80 window where
  rectangle := ⟨(617/2000),(247/800),(8493/12800),(1329/2000)⟩
  data := momentData0000
  roots := ![59751240986537538784,11590096366792268108,1155085971810505958,223584749808782,157051613636017,2200709657605298912,78969412984478991,596582080812177]
  phase_lower := by decide +kernel
  phase_upper := by decide +kernel
  accepted := by decide +kernel

def leaf0052 : Leaf 80 window where
  rectangle := ⟨(617/2000),(247/800),(21201/32000),(8493/12800)⟩
  data := momentData0000
  roots := ![66307944805430821489,14198178846394621848,1648968595425225025,212265311480640,158120597363659,2200709657605298912,78969412984478991,596582080812177]
  phase_lower := by decide +kernel
  phase_upper := by decide +kernel
  accepted := by decide +kernel

def leaf0053 : Leaf 80 window where
  rectangle := ⟨(247/800),(309/1000),(42339/64000),(21201/32000)⟩
  data := momentData0000
  roots := ![76761222284644964652,15905068488532169600,2164411637482745506,223526291635519,159177742723640,2200709657583050863,78969412984478991,596582080812177]
  phase_lower := by decide +kernel
  phase_upper := by decide +kernel
  accepted := by decide +kernel

def leaf0054 : Leaf 80 window where
  rectangle := ⟨(247/800),(309/1000),(10569/16000),(42339/64000)⟩
  data := momentData0000
  roots := ![83807419265676445042,18593827330890167597,2668453516820706202,212323002836313,160226896949367,2200709657583050863,78969412984478991,596582080812177]
  phase_lower := by decide +kernel
  phase_upper := by decide +kernel
  accepted := by decide +kernel

def leaf0055 : Leaf 80 window where
  rectangle := ⟨(617/2000),(247/800),(42339/64000),(21201/32000)⟩
  data := momentData0000
  roots := ![73067279657557412699,16847473550154972721,2147884239272228944,200926235281152,159180067063032,2200709657605298912,78969412984478991,596582080812177]
  phase_lower := by decide +kernel
  phase_upper := by decide +kernel
  accepted := by decide +kernel

def leaf0056 : Leaf 80 window where
  rectangle := ⟨(617/2000),(247/800),(10569/16000),(42339/64000)⟩
  data := momentData0000
  roots := ![80029731689248885923,19538042259248456818,2651830572106465390,189568024395165,160229923325416,2200709657605298912,78969412984478991,596582080812177]
  phase_lower := by decide +kernel
  phase_upper := by decide +kernel
  accepted := by decide +kernel

def leaf0057 : Leaf 80 window where
  rectangle := ⟨(247/800),(309/1000),(42213/64000),(10569/16000)⟩
  data := momentData0000
  roots := ![91057265704713450471,21323935567862993812,3177523134317752476,201100145724504,161266338129262,2200709657583050863,78969412984478991,596582080812177]
  phase_lower := by decide +kernel
  phase_upper := by decide +kernel
  accepted := by decide +kernel

def leaf0058 : Leaf 80 window where
  rectangle := ⟨(247/800),(309/1000),(843/1280),(42213/64000)⟩
  data := momentData0000
  roots := ![98511244928456776585,24095453514794012857,3691617745972665827,189858219933626,162295967482018,2200709657583050863,78969412984478991,596582080812177]
  phase_lower := by decide +kernel
  phase_upper := by decide +kernel
  accepted := by decide +kernel

def leaf0059 : Leaf 80 window where
  rectangle := ⟨(617/2000),(247/800),(42213/64000),(10569/16000)⟩
  data := momentData0000
  roots := ![87195785987100932885,22269945988413048624,3160805058946670584,178191185312237,161270067026812,2200709657605298912,78969412984478991,596582080812177]
  phase_lower := by decide +kernel
  phase_upper := by decide +kernel
  accepted := by decide +kernel

def leaf0060 : Leaf 80 window where
  rectangle := ⟨(617/2000),(247/800),(843/1280),(42213/64000)⟩
  data := momentData0000
  roots := ![94565926561785874773,25043244979591288416,3674804959994739048,166796227813609,162300399338220,2200709657605298912,78969412984478991,596582080812177]
  phase_lower := by decide +kernel
  phase_upper := by decide +kernel
  accepted := by decide +kernel

def leaf0061 : Leaf 80 window where
  rectangle := ⟨(247/800),(309/1000),(42087/64000),(843/1280)⟩
  data := momentData0000
  roots := ![106169839167879092633,26908440707818107723,4210734401888540063,178597728383176,163315686531895,2200709657583050863,78969412984478991,596582080812177]
  phase_lower := by decide +kernel
  phase_upper := by decide +kernel
  accepted := by decide +kernel

def leaf0062 : Leaf 80 window where
  rectangle := ⟨(247/800),(309/1000),(5253/8000),(42087/64000)⟩
  data := momentData0000
  roots := ![114033529541896942539,29762955897480532418,4734869945200787504,167319177265619,164325397119089,2200709657583050863,78969412984478991,596582080812177]
  phase_lower := by decide +kernel
  phase_upper := by decide +kernel
  accepted := by decide +kernel

def leaf0063 : Leaf 80 window where
  rectangle := ⟨(617/2000),(247/800),(42087/64000),(843/1280)⟩
  data := momentData0000
  roots := ![102140636331796596861,27857998695561787033,4193827329559263330,155383664958846,163320821735956,2200709657605298912,78969412984478991,596582080812177]
  phase_lower := by decide +kernel
  phase_upper := by decide +kernel
  accepted := by decide +kernel

end Erdos513.Certificates.ArithmeticA11Part1Data
