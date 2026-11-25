import Erdos513.Certificates.ArithmeticA2Moments05
import Erdos513.Certificates.ArithmeticA2Moments06

/- Original A2 integer rows with proposed endpoint enclosures. All proof
fields below are checked in the Lean kernel; no external computation is trusted. -/
set_option maxHeartbeats 0
set_option maxRecDepth 300000
set_option Elab.async false

namespace Erdos513.Certificates.ArithmeticA2Data
open ArithmeticA2Certificate ArithmeticRows EndpointInterval

def leaf0512 : Leaf 80 where
  rectangle := ⟨(513/1600),(1027/3200),(11/16),(705/1024)⟩
  data := momentData0191
  roots := ![74805263858101429781,48193797254860243656171,16097337468838956795170,10832568735440947695279,1512398601067374466046]
  phase_lower := by decide +kernel
  phase_upper := by decide +kernel
  accepted := by decide +kernel

def leaf0513 : Leaf 80 where
  rectangle := ⟨(41/128),(513/1600),(707/1024),(177/256)⟩
  data := momentData0192
  roots := ![74363723269178080344,48810104872893995522450,15422399139358676461725,10864484373126665635834,1607797673088053796103]
  phase_lower := by decide +kernel
  phase_upper := by decide +kernel
  accepted := by decide +kernel

def leaf0514 : Leaf 80 where
  rectangle := ⟨(41/128),(513/1600),(353/512),(707/1024)⟩
  data := momentData0192
  roots := ![74363723269178080344,48810104872893995522450,15422399139358676461725,10864484373126665635834,1607797673088053796103]
  phase_lower := by decide +kernel
  phase_upper := by decide +kernel
  accepted := by decide +kernel

def leaf0515 : Leaf 80 where
  rectangle := ⟨(8/25),(41/128),(707/1024),(177/256)⟩
  data := momentData0192
  roots := ![73655281017285915733,48719809400630973567394,15378024520484852646646,10822199303948818051864,1599967958869496020278]
  phase_lower := by decide +kernel
  phase_upper := by decide +kernel
  accepted := by decide +kernel

def leaf0516 : Leaf 80 where
  rectangle := ⟨(8/25),(41/128),(353/512),(707/1024)⟩
  data := momentData0192
  roots := ![73655281017285915733,48719809400630973567394,15378024520484852646646,10822199303948818051864,1599967958869496020278]
  phase_lower := by decide +kernel
  phase_upper := by decide +kernel
  accepted := by decide +kernel

def leaf0517 : Leaf 80 where
  rectangle := ⟨(41/128),(513/1600),(705/1024),(353/512)⟩
  data := momentData0192
  roots := ![74363723269178080344,48810104872893995522450,15422399139358676461725,10864484373126665635834,1607797673088053796103]
  phase_lower := by decide +kernel
  phase_upper := by decide +kernel
  accepted := by decide +kernel

def leaf0518 : Leaf 80 where
  rectangle := ⟨(41/128),(513/1600),(11/16),(705/1024)⟩
  data := momentData0192
  roots := ![74363723269178080344,48810104872893995522450,15422399139358676461725,10864484373126665635834,1607797673088053796103]
  phase_lower := by decide +kernel
  phase_upper := by decide +kernel
  accepted := by decide +kernel

def leaf0519 : Leaf 80 where
  rectangle := ⟨(2049/6400),(41/128),(705/1024),(353/512)⟩
  data := momentData0192
  roots := ![36709892700028475523,48715808199723864319531,15377409424463102678013,10822184612045298932337,1599967804070294314397]
  phase_lower := by decide +kernel
  phase_upper := by decide +kernel
  accepted := by decide +kernel

def leaf0520 : Leaf 80 where
  rectangle := ⟨(8/25),(2049/6400),(705/1024),(353/512)⟩
  data := momentData0192
  roots := ![61321775275613329920,48670692500787242674043,15355254624616630066510,10801088460430312503303,1596064428127880294622]
  phase_lower := by decide +kernel
  phase_upper := by decide +kernel
  accepted := by decide +kernel

def leaf0521 : Leaf 80 where
  rectangle := ⟨(2049/6400),(41/128),(11/16),(705/1024)⟩
  data := momentData0192
  roots := ![36709892700028475523,48715808199723864319531,15377409424463102678013,10822184612045298932337,1599967804070294314397]
  phase_lower := by decide +kernel
  phase_upper := by decide +kernel
  accepted := by decide +kernel

def leaf0522 : Leaf 80 where
  rectangle := ⟨(8/25),(2049/6400),(11/16),(705/1024)⟩
  data := momentData0192
  roots := ![61321775275613329920,48670692500787242674043,15355254624616630066510,10801088460430312503303,1596064428127880294622]
  phase_lower := by decide +kernel
  phase_upper := by decide +kernel
  accepted := by decide +kernel

def leaf0523 : Leaf 80 where
  rectangle := ⟨(271/800),(17/50),(175/256),(11/16)⟩
  data := momentData0196
  roots := ![271310350923640906248,27061929710095130932595,27155746711512729626169,14671398464658166688830,1831550414551332410987]
  phase_lower := by decide +kernel
  phase_upper := by decide +kernel
  accepted := by decide +kernel

def leaf0524 : Leaf 80 where
  rectangle := ⟨(271/800),(17/50),(87/128),(175/256)⟩
  data := momentData0196
  roots := ![271310350923640906248,27061929710095130932595,27155746711512729626169,14671398464658166688830,1831550414551332410987]
  phase_lower := by decide +kernel
  phase_upper := by decide +kernel
  accepted := by decide +kernel

def leaf0525 : Leaf 80 where
  rectangle := ⟨(27/80),(271/800),(175/256),(11/16)⟩
  data := momentData0196
  roots := ![269013861163154470409,26885529329387945025016,26862186074747400812985,14457359876161626202902,1798175904612551425698]
  phase_lower := by decide +kernel
  phase_upper := by decide +kernel
  accepted := by decide +kernel

def leaf0526 : Leaf 80 where
  rectangle := ⟨(27/80),(271/800),(87/128),(175/256)⟩
  data := momentData0196
  roots := ![269013861163154470409,26885529329387945025016,26862186074747400812985,14457359876161626202902,1798175904612551425698]
  phase_lower := by decide +kernel
  phase_upper := by decide +kernel
  accepted := by decide +kernel

def leaf0527 : Leaf 80 where
  rectangle := ⟨(271/800),(17/50),(173/256),(87/128)⟩
  data := momentData0196
  roots := ![271310350923640906248,27061929710095130932595,27155746711512729626169,14671398464658166688830,1831550414551332410987]
  phase_lower := by decide +kernel
  phase_upper := by decide +kernel
  accepted := by decide +kernel

def leaf0528 : Leaf 80 where
  rectangle := ⟨(271/800),(17/50),(43/64),(173/256)⟩
  data := momentData0196
  roots := ![271310350923640906248,27061929710095130932595,27155746711512729626169,14671398464658166688830,1831550414551332410987]
  phase_lower := by decide +kernel
  phase_upper := by decide +kernel
  accepted := by decide +kernel

def leaf0529 : Leaf 80 where
  rectangle := ⟨(27/80),(271/800),(173/256),(87/128)⟩
  data := momentData0196
  roots := ![269013861163154470409,26885529329387945025016,26862186074747400812985,14457359876161626202902,1798175904612551425698]
  phase_lower := by decide +kernel
  phase_upper := by decide +kernel
  accepted := by decide +kernel

def leaf0530 : Leaf 80 where
  rectangle := ⟨(27/80),(271/800),(43/64),(173/256)⟩
  data := momentData0196
  roots := ![269013861163154470409,26885529329387945025016,26862186074747400812985,14457359876161626202902,1798175904612551425698]
  phase_lower := by decide +kernel
  phase_upper := by decide +kernel
  accepted := by decide +kernel

def leaf0531 : Leaf 80 where
  rectangle := ⟨(269/800),(27/80),(175/256),(11/16)⟩
  data := momentData0197
  roots := ![281445136133120163069,32211463243903776896707,24824808192285111808285,14145523648644587608627,1776980014556110089988]
  phase_lower := by decide +kernel
  phase_upper := by decide +kernel
  accepted := by decide +kernel

def leaf0532 : Leaf 80 where
  rectangle := ⟨(269/800),(27/80),(87/128),(175/256)⟩
  data := momentData0197
  roots := ![281445136133120163069,32211463243903776896707,24824808192285111808285,14145523648644587608627,1776980014556110089988]
  phase_lower := by decide +kernel
  phase_upper := by decide +kernel
  accepted := by decide +kernel

def leaf0533 : Leaf 80 where
  rectangle := ⟨(67/200),(269/800),(175/256),(11/16)⟩
  data := momentData0197
  roots := ![277874791673595801071,31993780919131330572799,24554736799510039632064,13937547036700276287177,1744328130708666348501]
  phase_lower := by decide +kernel
  phase_upper := by decide +kernel
  accepted := by decide +kernel

def leaf0534 : Leaf 80 where
  rectangle := ⟨(67/200),(269/800),(87/128),(175/256)⟩
  data := momentData0197
  roots := ![277874791673595801071,31993780919131330572799,24554736799510039632064,13937547036700276287177,1744328130708666348501]
  phase_lower := by decide +kernel
  phase_upper := by decide +kernel
  accepted := by decide +kernel

def leaf0535 : Leaf 80 where
  rectangle := ⟨(269/800),(27/80),(173/256),(87/128)⟩
  data := momentData0195
  roots := ![253727258565732625144,24272084665639561985050,26496593571117009921751,14530406150645397390705,1805155223497997577827]
  phase_lower := by decide +kernel
  phase_upper := by decide +kernel
  accepted := by decide +kernel

def leaf0536 : Leaf 80 where
  rectangle := ⟨(269/800),(27/80),(43/64),(173/256)⟩
  data := momentData0195
  roots := ![253727258565732625144,24272084665639561985050,26496593571117009921751,14530406150645397390705,1805155223497997577827]
  phase_lower := by decide +kernel
  phase_upper := by decide +kernel
  accepted := by decide +kernel

def leaf0537 : Leaf 80 where
  rectangle := ⟨(67/200),(269/800),(173/256),(87/128)⟩
  data := momentData0198
  roots := ![252350246896682133530,23289231979452829401993,26422252307856829457120,14318675515869056572403,1780597651192053161888]
  phase_lower := by decide +kernel
  phase_upper := by decide +kernel
  accepted := by decide +kernel

def leaf0538 : Leaf 80 where
  rectangle := ⟨(67/200),(269/800),(43/64),(173/256)⟩
  data := momentData0198
  roots := ![252350246896682133530,23289231979452829401993,26422252307856829457120,14318675515869056572403,1780597651192053161888]
  phase_lower := by decide +kernel
  phase_upper := by decide +kernel
  accepted := by decide +kernel

def leaf0539 : Leaf 80 where
  rectangle := ⟨(27/80),(17/50),(85/128),(43/64)⟩
  data := momentData0200
  roots := ![337371588668516179645,19592035689801553288000,29162717077771827805265,14796629472492253964230,1828528138712348730065]
  phase_lower := by decide +kernel
  phase_upper := by decide +kernel
  accepted := by decide +kernel

def leaf0540 : Leaf 80 where
  rectangle := ⟨(27/80),(17/50),(21/32),(85/128)⟩
  data := momentData0199
  roots := ![459087115949548681602,10244024891994591136456,32469678091117478663218,14504464891317591471495,1821916772184802025910]
  phase_lower := by decide +kernel
  phase_upper := by decide +kernel
  accepted := by decide +kernel

def leaf0541 : Leaf 80 where
  rectangle := ⟨(269/800),(27/80),(171/256),(43/64)⟩
  data := momentData0201
  roots := ![248644310103857458790,19396668190099462401878,28529846048578188164313,14366928210212208338475,1756876646079661219745]
  phase_lower := by decide +kernel
  phase_upper := by decide +kernel
  accepted := by decide +kernel

def leaf0542 : Leaf 80 where
  rectangle := ⟨(269/800),(27/80),(85/128),(171/256)⟩
  data := momentData0201
  roots := ![248644310103857458790,19396668190099462401878,28529846048578188164313,14366928210212208338475,1756876646079661219745]
  phase_lower := by decide +kernel
  phase_upper := by decide +kernel
  accepted := by decide +kernel

def leaf0543 : Leaf 80 where
  rectangle := ⟨(67/200),(269/800),(171/256),(43/64)⟩
  data := momentData0201
  roots := ![245868437739810266185,19277063652936172552916,28218754995634554340244,14155819638416062208265,1724644172543157041817]
  phase_lower := by decide +kernel
  phase_upper := by decide +kernel
  accepted := by decide +kernel

def leaf0544 : Leaf 80 where
  rectangle := ⟨(67/200),(269/800),(85/128),(171/256)⟩
  data := momentData0201
  roots := ![245868437739810266185,19277063652936172552916,28218754995634554340244,14155819638416062208265,1724644172543157041817]
  phase_lower := by decide +kernel
  phase_upper := by decide +kernel
  accepted := by decide +kernel

def leaf0545 : Leaf 80 where
  rectangle := ⟨(67/200),(27/80),(21/32),(85/128)⟩
  data := momentData0199
  roots := ![452588317753512616419,10140961394205623299174,31768259571368607982317,14083878215020400242770,1756061110598051347528]
  phase_lower := by decide +kernel
  phase_upper := by decide +kernel
  accepted := by decide +kernel

def leaf0546 : Leaf 80 where
  rectangle := ⟨(267/800),(67/200),(175/256),(11/16)⟩
  data := momentData0203
  roots := ![274919927687996729055,33052308511236225985310,22816229007139521383931,14022606940930242480509,1824885434782601001085]
  phase_lower := by decide +kernel
  phase_upper := by decide +kernel
  accepted := by decide +kernel

def leaf0547 : Leaf 80 where
  rectangle := ⟨(267/800),(67/200),(87/128),(175/256)⟩
  data := momentData0203
  roots := ![274919927687996729055,33052308511236225985310,22816229007139521383931,14022606940930242480509,1824885434782601001085]
  phase_lower := by decide +kernel
  phase_upper := by decide +kernel
  accepted := by decide +kernel

def leaf0548 : Leaf 80 where
  rectangle := ⟨(533/1600),(267/800),(175/256),(11/16)⟩
  data := momentData0204
  roots := ![136882922747351284463,33025275306728878076084,22531273004549830208205,13809971036792392389984,1787009955404728645520]
  phase_lower := by decide +kernel
  phase_upper := by decide +kernel
  accepted := by decide +kernel

def leaf0549 : Leaf 80 where
  rectangle := ⟨(133/400),(533/1600),(175/256),(11/16)⟩
  data := momentData0204
  roots := ![135157523110217875005,32912902576235328116754,22407222739957918861250,13706981602724039556441,1770342636036985429771]
  phase_lower := by decide +kernel
  phase_upper := by decide +kernel
  accepted := by decide +kernel

def leaf0550 : Leaf 80 where
  rectangle := ⟨(133/400),(267/800),(87/128),(175/256)⟩
  data := momentData0203
  roots := ![271723709229675562095,32828590227924775392344,22566376089981049466116,13814817005573861581365,1791097199556555314371]
  phase_lower := by decide +kernel
  phase_upper := by decide +kernel
  accepted := by decide +kernel

def leaf0551 : Leaf 80 where
  rectangle := ⟨(267/800),(67/200),(173/256),(87/128)⟩
  data := momentData0205
  roots := ![248904092939322217951,23240365595843585869086,26137338627082038814924,14111277716159640994091,1743744240431479970126]
  phase_lower := by decide +kernel
  phase_upper := by decide +kernel
  accepted := by decide +kernel

def leaf0552 : Leaf 80 where
  rectangle := ⟨(267/800),(67/200),(43/64),(173/256)⟩
  data := momentData0205
  roots := ![248904092939322217951,23240365595843585869086,26137338627082038814924,14111277716159640994091,1743744240431479970126]
  phase_lower := by decide +kernel
  phase_upper := by decide +kernel
  accepted := by decide +kernel

def leaf0553 : Leaf 80 where
  rectangle := ⟨(133/400),(267/800),(173/256),(87/128)⟩
  data := momentData0204
  roots := ![182378357571092486712,33043957122778986450720,22535665635159756613146,13810270201316683649291,1787014431949119355088]
  phase_lower := by decide +kernel
  phase_upper := by decide +kernel
  accepted := by decide +kernel

def leaf0554 : Leaf 80 where
  rectangle := ⟨(133/400),(267/800),(43/64),(173/256)⟩
  data := momentData0204
  roots := ![182378357571092486712,33043957122778986450720,22535665635159756613146,13810270201316683649291,1787014431949119355088]
  phase_lower := by decide +kernel
  phase_upper := by decide +kernel
  accepted := by decide +kernel

def leaf0555 : Leaf 80 where
  rectangle := ⟨(531/1600),(133/400),(351/512),(11/16)⟩
  data := momentData0207
  roots := ![135661553265466257733,32906998846172329779067,22268468133346358867605,13602598504211932024918,1751962010671393815042]
  phase_lower := by decide +kernel
  phase_upper := by decide +kernel
  accepted := by decide +kernel

def leaf0556 : Leaf 80 where
  rectangle := ⟨(531/1600),(133/400),(175/256),(351/512)⟩
  data := momentData0207
  roots := ![135661553265466257733,32906998846172329779067,22268468133346358867605,13602598504211932024918,1751962010671393815042]
  phase_lower := by decide +kernel
  phase_upper := by decide +kernel
  accepted := by decide +kernel

def leaf0557 : Leaf 80 where
  rectangle := ⟨(53/160),(531/1600),(351/512),(11/16)⟩
  data := momentData0207
  roots := ![134241457114087120665,32794435472886104555121,22145373531947962625458,13500772017589447993821,1735560360408170549073]
  phase_lower := by decide +kernel
  phase_upper := by decide +kernel
  accepted := by decide +kernel

def leaf0558 : Leaf 80 where
  rectangle := ⟨(53/160),(531/1600),(175/256),(351/512)⟩
  data := momentData0207
  roots := ![134241457114087120665,32794435472886104555121,22145373531947962625458,13500772017589447993821,1735560360408170549073]
  phase_lower := by decide +kernel
  phase_upper := by decide +kernel
  accepted := by decide +kernel

def leaf0559 : Leaf 80 where
  rectangle := ⟨(531/1600),(133/400),(87/128),(175/256)⟩
  data := momentData0207
  roots := ![135661553265466257733,32906998846172329779067,22268468133346358867605,13602598504211932024918,1751962010671393815042]
  phase_lower := by decide +kernel
  phase_upper := by decide +kernel
  accepted := by decide +kernel

def leaf0560 : Leaf 80 where
  rectangle := ⟨(53/160),(531/1600),(87/128),(175/256)⟩
  data := momentData0207
  roots := ![134241457114087120665,32794435472886104555121,22145373531947962625458,13500772017589447993821,1735560360408170549073]
  phase_lower := by decide +kernel
  phase_upper := by decide +kernel
  accepted := by decide +kernel

def leaf0561 : Leaf 80 where
  rectangle := ⟨(529/1600),(53/160),(351/512),(11/16)⟩
  data := momentData0208
  roots := ![141460918321452248122,37617850416423042357004,20377003070101317464160,13234980369055315655269,1774545518623088186829]
  phase_lower := by decide +kernel
  phase_upper := by decide +kernel
  accepted := by decide +kernel

def leaf0562 : Leaf 80 where
  rectangle := ⟨(529/1600),(53/160),(175/256),(351/512)⟩
  data := momentData0208
  roots := ![141460918321452248122,37617850416423042357004,20377003070101317464160,13234980369055315655269,1774545518623088186829]
  phase_lower := by decide +kernel
  phase_upper := by decide +kernel
  accepted := by decide +kernel

def leaf0563 : Leaf 80 where
  rectangle := ⟨(33/100),(529/1600),(351/512),(11/16)⟩
  data := momentData0208
  roots := ![139278241946989728913,37486445041037923278993,20264083594716680606464,13135494691281980245122,1757855899623681453600]
  phase_lower := by decide +kernel
  phase_upper := by decide +kernel
  accepted := by decide +kernel

def leaf0564 : Leaf 80 where
  rectangle := ⟨(33/100),(529/1600),(175/256),(351/512)⟩
  data := momentData0208
  roots := ![139278241946989728913,37486445041037923278993,20264083594716680606464,13135494691281980245122,1757855899623681453600]
  phase_lower := by decide +kernel
  phase_upper := by decide +kernel
  accepted := by decide +kernel

def leaf0565 : Leaf 80 where
  rectangle := ⟨(529/1600),(53/160),(349/512),(175/256)⟩
  data := momentData0208
  roots := ![141460918321452248122,37617850416423042357004,20377003070101317464160,13234980369055315655269,1774545518623088186829]
  phase_lower := by decide +kernel
  phase_upper := by decide +kernel
  accepted := by decide +kernel

def leaf0566 : Leaf 80 where
  rectangle := ⟨(529/1600),(53/160),(87/128),(349/512)⟩
  data := momentData0208
  roots := ![141460918321452248122,37617850416423042357004,20377003070101317464160,13234980369055315655269,1774545518623088186829]
  phase_lower := by decide +kernel
  phase_upper := by decide +kernel
  accepted := by decide +kernel

def leaf0567 : Leaf 80 where
  rectangle := ⟨(33/100),(529/1600),(349/512),(175/256)⟩
  data := momentData0208
  roots := ![139278241946989728913,37486445041037923278993,20264083594716680606464,13135494691281980245122,1757855899623681453600]
  phase_lower := by decide +kernel
  phase_upper := by decide +kernel
  accepted := by decide +kernel

def leaf0568 : Leaf 80 where
  rectangle := ⟨(33/100),(529/1600),(87/128),(349/512)⟩
  data := momentData0208
  roots := ![139278241946989728913,37486445041037923278993,20264083594716680606464,13135494691281980245122,1757855899623681453600]
  phase_lower := by decide +kernel
  phase_upper := by decide +kernel
  accepted := by decide +kernel

def leaf0569 : Leaf 80 where
  rectangle := ⟨(53/160),(133/400),(173/256),(87/128)⟩
  data := momentData0207
  roots := ![180672608529406354933,32925395934867956870646,22272765107121026524056,13602888387726066401534,1751966376428046327066]
  phase_lower := by decide +kernel
  phase_upper := by decide +kernel
  accepted := by decide +kernel

def leaf0570 : Leaf 80 where
  rectangle := ⟨(53/160),(133/400),(43/64),(173/256)⟩
  data := momentData0207
  roots := ![180672608529406354933,32925395934867956870646,22272765107121026524056,13602888387726066401534,1751966376428046327066]
  phase_lower := by decide +kernel
  phase_upper := by decide +kernel
  accepted := by decide +kernel

def leaf0571 : Leaf 80 where
  rectangle := ⟨(529/1600),(53/160),(173/256),(87/128)⟩
  data := momentData0209
  roots := ![132306133930849920592,31603723272036665498497,22055973139567193506222,13483098631150784284365,1747867712147571331944]
  phase_lower := by decide +kernel
  phase_upper := by decide +kernel
  accepted := by decide +kernel

def leaf0572 : Leaf 80 where
  rectangle := ⟨(33/100),(529/1600),(173/256),(87/128)⟩
  data := momentData0209
  roots := ![131891429977052331089,31495431176369408685637,21933651422779763738750,13381778118179009293754,1731440017969749823266]
  phase_lower := by decide +kernel
  phase_upper := by decide +kernel
  accepted := by decide +kernel

def leaf0573 : Leaf 80 where
  rectangle := ⟨(33/100),(53/160),(43/64),(173/256)⟩
  data := momentData0206
  roots := ![267382515145895546246,32581683561543496835592,22081295154375630174142,13396054332776099525363,1718145396394504851855]
  phase_lower := by decide +kernel
  phase_upper := by decide +kernel
  accepted := by decide +kernel

def leaf0574 : Leaf 80 where
  rectangle := ⟨(267/800),(67/200),(171/256),(43/64)⟩
  data := momentData0211
  roots := ![243596934802692592677,19230104243621249554744,27917297061015329865698,13947984823068858111768,1687736257392646724460]
  phase_lower := by decide +kernel
  phase_upper := by decide +kernel
  accepted := by decide +kernel

def leaf0575 : Leaf 80 where
  rectangle := ⟨(267/800),(67/200),(85/128),(171/256)⟩
  data := momentData0211
  roots := ![243596934802692592677,19230104243621249554744,27917297061015329865698,13947984823068858111768,1687736257392646724460]
  phase_lower := by decide +kernel
  phase_upper := by decide +kernel
  accepted := by decide +kernel

end Erdos513.Certificates.ArithmeticA2Data
