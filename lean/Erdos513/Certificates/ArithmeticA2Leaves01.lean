import Erdos513.Certificates.ArithmeticA2Moments00
import Erdos513.Certificates.ArithmeticA2Moments01

/- Original A2 integer rows with proposed endpoint enclosures. All proof
fields below are checked in the Lean kernel; no external computation is trusted. -/
set_option maxHeartbeats 0
set_option maxRecDepth 300000
set_option Elab.async false

namespace Erdos513.Certificates.ArithmeticA2Data
open ArithmeticA2Certificate ArithmeticRows EndpointInterval

def leaf0064 : Leaf 80 where
  rectangle := ⟨(271/800),(17/50),(89/128),(179/256)⟩
  data := momentData0031
  roots := ![340658754269189196973,50780892350137042589897,23671090540795616096025,12952927760046785584488,1407126696703230682606]
  phase_lower := by decide +kernel
  phase_upper := by decide +kernel
  accepted := by decide +kernel

def leaf0065 : Leaf 80 where
  rectangle := ⟨(27/80),(271/800),(179/256),(45/64)⟩
  data := momentData0031
  roots := ![338021243830399619953,50430327766808060000248,23414324863175175760604,12763839070888682423430,1381470631456968418487]
  phase_lower := by decide +kernel
  phase_upper := by decide +kernel
  accepted := by decide +kernel

def leaf0066 : Leaf 80 where
  rectangle := ⟨(27/80),(271/800),(89/128),(179/256)⟩
  data := momentData0031
  roots := ![338021243830399619953,50430327766808060000248,23414324863175175760604,12763839070888682423430,1381470631456968418487]
  phase_lower := by decide +kernel
  phase_upper := by decide +kernel
  accepted := by decide +kernel

def leaf0067 : Leaf 80 where
  rectangle := ⟨(271/800),(17/50),(177/256),(89/128)⟩
  data := momentData0032
  roots := ![314188043339326087106,41710734574329136515304,24598198704859076933728,13778032105081062053193,1657801932520469984106]
  phase_lower := by decide +kernel
  phase_upper := by decide +kernel
  accepted := by decide +kernel

def leaf0068 : Leaf 80 where
  rectangle := ⟨(271/800),(17/50),(11/16),(177/256)⟩
  data := momentData0032
  roots := ![314188043339326087106,41710734574329136515304,24598198704859076933728,13778032105081062053193,1657801932520469984106]
  phase_lower := by decide +kernel
  phase_upper := by decide +kernel
  accepted := by decide +kernel

def leaf0069 : Leaf 80 where
  rectangle := ⟨(27/80),(271/800),(177/256),(89/128)⟩
  data := momentData0032
  roots := ![311489698870036453322,41425200224959350516359,24332009722865814020619,13576937695966824301999,1627571869785148463523]
  phase_lower := by decide +kernel
  phase_upper := by decide +kernel
  accepted := by decide +kernel

def leaf0070 : Leaf 80 where
  rectangle := ⟨(27/80),(271/800),(11/16),(177/256)⟩
  data := momentData0032
  roots := ![311489698870036453322,41425200224959350516359,24332009722865814020619,13576937695966824301999,1627571869785148463523]
  phase_lower := by decide +kernel
  phase_upper := by decide +kernel
  accepted := by decide +kernel

def leaf0071 : Leaf 80 where
  rectangle := ⟨(269/800),(27/80),(179/256),(45/64)⟩
  data := momentData0033
  roots := ![336260305307912329665,50014908971900194919686,23180099013792557825046,12578080615016435342951,1358010040096421839453]
  phase_lower := by decide +kernel
  phase_upper := by decide +kernel
  accepted := by decide +kernel

def leaf0072 : Leaf 80 where
  rectangle := ⟨(269/800),(27/80),(89/128),(179/256)⟩
  data := momentData0033
  roots := ![336260305307912329665,50014908971900194919686,23180099013792557825046,12578080615016435342951,1358010040096421839453]
  phase_lower := by decide +kernel
  phase_upper := by decide +kernel
  accepted := by decide +kernel

def leaf0073 : Leaf 80 where
  rectangle := ⟨(67/200),(269/800),(179/256),(45/64)⟩
  data := momentData0033
  roots := ![332470502959674346290,49666649893592480069683,22926707702765279827540,12393096657263322177161,1333067340348026710350]
  phase_lower := by decide +kernel
  phase_upper := by decide +kernel
  accepted := by decide +kernel

def leaf0074 : Leaf 80 where
  rectangle := ⟨(67/200),(269/800),(89/128),(179/256)⟩
  data := momentData0033
  roots := ![332470502959674346290,49666649893592480069683,22926707702765279827540,12393096657263322177161,1333067340348026710350]
  phase_lower := by decide +kernel
  phase_upper := by decide +kernel
  accepted := by decide +kernel

def leaf0075 : Leaf 80 where
  rectangle := ⟨(269/800),(27/80),(177/256),(89/128)⟩
  data := momentData0034
  roots := ![309509760248840094714,41412817308504004384007,24058882079076340980384,13366707037483440356641,1590061643877714572339]
  phase_lower := by decide +kernel
  phase_upper := by decide +kernel
  accepted := by decide +kernel

def leaf0076 : Leaf 80 where
  rectangle := ⟨(269/800),(27/80),(11/16),(177/256)⟩
  data := momentData0034
  roots := ![309509760248840094714,41412817308504004384007,24058882079076340980384,13366707037483440356641,1590061643877714572339]
  phase_lower := by decide +kernel
  phase_upper := by decide +kernel
  accepted := by decide +kernel

def leaf0077 : Leaf 80 where
  rectangle := ⟨(67/200),(269/800),(177/256),(89/128)⟩
  data := momentData0034
  roots := ![306182401164782441106,41126618930056161118082,23796496902606077245503,13170163139034017004942,1560853159486034384561]
  phase_lower := by decide +kernel
  phase_upper := by decide +kernel
  accepted := by decide +kernel

def leaf0078 : Leaf 80 where
  rectangle := ⟨(67/200),(269/800),(11/16),(177/256)⟩
  data := momentData0034
  roots := ![306182401164782441106,41126618930056161118082,23796496902606077245503,13170163139034017004942,1560853159486034384561]
  phase_lower := by decide +kernel
  phase_upper := by decide +kernel
  accepted := by decide +kernel

def leaf0079 : Leaf 80 where
  rectangle := ⟨(267/800),(67/200),(183/256),(23/32)⟩
  data := momentData0036
  roots := ![375161414281835482509,67283330977383229720509,21529386066947621901627,10393656841998492509395,978809052062390017110]
  phase_lower := by decide +kernel
  phase_upper := by decide +kernel
  accepted := by decide +kernel

def leaf0080 : Leaf 80 where
  rectangle := ⟨(267/800),(67/200),(91/128),(183/256)⟩
  data := momentData0036
  roots := ![375161414281835482509,67283330977383229720509,21529386066947621901627,10393656841998492509395,978809052062390017110]
  phase_lower := by decide +kernel
  phase_upper := by decide +kernel
  accepted := by decide +kernel

def leaf0081 : Leaf 80 where
  rectangle := ⟨(133/400),(267/800),(183/256),(23/32)⟩
  data := momentData0036
  roots := ![372858903110207798456,66806838143252172615973,21291353481902219007725,10239460991755791947616,960596624734969570092]
  phase_lower := by decide +kernel
  phase_upper := by decide +kernel
  accepted := by decide +kernel

def leaf0082 : Leaf 80 where
  rectangle := ⟨(133/400),(267/800),(91/128),(183/256)⟩
  data := momentData0036
  roots := ![372858903110207798456,66806838143252172615973,21291353481902219007725,10239460991755791947616,960596624734969570092]
  phase_lower := by decide +kernel
  phase_upper := by decide +kernel
  accepted := by decide +kernel

def leaf0083 : Leaf 80 where
  rectangle := ⟨(267/800),(67/200),(181/256),(91/128)⟩
  data := momentData0037
  roots := ![360506174276776691005,61565207680624875657384,21498741384468779494759,11073725526016465247821,1038756307484916630279]
  phase_lower := by decide +kernel
  phase_upper := by decide +kernel
  accepted := by decide +kernel

def leaf0084 : Leaf 80 where
  rectangle := ⟨(267/800),(67/200),(45/64),(181/256)⟩
  data := momentData0037
  roots := ![360506174276776691005,61565207680624875657384,21498741384468779494759,11073725526016465247821,1038756307484916630279]
  phase_lower := by decide +kernel
  phase_upper := by decide +kernel
  accepted := by decide +kernel

def leaf0085 : Leaf 80 where
  rectangle := ⟨(133/400),(267/800),(181/256),(91/128)⟩
  data := momentData0037
  roots := ![358590336319976140846,61130316629683389182096,21261341555394040521746,10909510996019304160081,1019473238806876762392]
  phase_lower := by decide +kernel
  phase_upper := by decide +kernel
  accepted := by decide +kernel

def leaf0086 : Leaf 80 where
  rectangle := ⟨(133/400),(267/800),(45/64),(181/256)⟩
  data := momentData0038
  roots := ![233184201546448772588,57317259828179336459367,22003013555405851574926,11230269193623660542800,1019235661654484495128]
  phase_lower := by decide +kernel
  phase_upper := by decide +kernel
  accepted := by decide +kernel

def leaf0087 : Leaf 80 where
  rectangle := ⟨(53/160),(133/400),(183/256),(23/32)⟩
  data := momentData0039
  roots := ![368896602336486512605,66483190025035996474616,21048490633639871729120,10083231305584803570839,939721897936458217947]
  phase_lower := by decide +kernel
  phase_upper := by decide +kernel
  accepted := by decide +kernel

def leaf0088 : Leaf 80 where
  rectangle := ⟨(53/160),(133/400),(91/128),(183/256)⟩
  data := momentData0039
  roots := ![368896602336486512605,66483190025035996474616,21048490633639871729120,10083231305584803570839,939721897936458217947]
  phase_lower := by decide +kernel
  phase_upper := by decide +kernel
  accepted := by decide +kernel

def leaf0089 : Leaf 80 where
  rectangle := ⟨(33/100),(53/160),(183/256),(23/32)⟩
  data := momentData0039
  roots := ![367054307728317764706,66008200846497401789618,20813976488041041241320,9932518918549608681042,922109386987511553946]
  phase_lower := by decide +kernel
  phase_upper := by decide +kernel
  accepted := by decide +kernel

def leaf0090 : Leaf 80 where
  rectangle := ⟨(33/100),(53/160),(91/128),(183/256)⟩
  data := momentData0039
  roots := ![367054307728317764706,66008200846497401789618,20813976488041041241320,9932518918549608681042,922109386987511553946]
  phase_lower := by decide +kernel
  phase_upper := by decide +kernel
  accepted := by decide +kernel

def leaf0091 : Leaf 80 where
  rectangle := ⟨(53/160),(133/400),(181/256),(91/128)⟩
  data := momentData0040
  roots := ![362111421690595798590,62873883544195364603628,21654916472844085461431,10399909167231602084290,835970186532247318890]
  phase_lower := by decide +kernel
  phase_upper := by decide +kernel
  accepted := by decide +kernel

def leaf0092 : Leaf 80 where
  rectangle := ⟨(531/1600),(133/400),(45/64),(181/256)⟩
  data := momentData0041
  roots := ![178593834944140625621,60725336161937961331075,21055319488593657593644,10741274116161914434203,995689712749447826182]
  phase_lower := by decide +kernel
  phase_upper := by decide +kernel
  accepted := by decide +kernel

def leaf0093 : Leaf 80 where
  rectangle := ⟨(53/160),(531/1600),(45/64),(181/256)⟩
  data := momentData0041
  roots := ![176682153707511483972,60508916903082487411161,20937957200449254233405,10660807895086173760674,986344906529193180266]
  phase_lower := by decide +kernel
  phase_upper := by decide +kernel
  accepted := by decide +kernel

def leaf0094 : Leaf 80 where
  rectangle := ⟨(33/100),(53/160),(181/256),(91/128)⟩
  data := momentData0042
  roots := ![244521182872789541995,65612247448129328128109,20820877115672290783912,9964848215739598654779,928658014542772250474]
  phase_lower := by decide +kernel
  phase_upper := by decide +kernel
  accepted := by decide +kernel

def leaf0095 : Leaf 80 where
  rectangle := ⟨(529/1600),(53/160),(45/64),(181/256)⟩
  data := momentData0043
  roots := ![176694737229102469358,60391457264237936166748,20826169791000790565273,10575692806567542098061,973811899803060090840]
  phase_lower := by decide +kernel
  phase_upper := by decide +kernel
  accepted := by decide +kernel

def leaf0096 : Leaf 80 where
  rectangle := ⟨(33/100),(529/1600),(361/512),(181/256)⟩
  data := momentData0043
  roots := ![175711713161291774583,60175266080534498403013,20709630201125919431306,10496167276729439841162,964638454692778151179]
  phase_lower := by decide +kernel
  phase_upper := by decide +kernel
  accepted := by decide +kernel

def leaf0097 : Leaf 80 where
  rectangle := ⟨(33/100),(529/1600),(45/64),(361/512)⟩
  data := momentData0043
  roots := ![175711713161291774583,60175266080534498403013,20709630201125919431306,10496167276729439841162,964638454692778151179]
  phase_lower := by decide +kernel
  phase_upper := by decide +kernel
  accepted := by decide +kernel

def leaf0098 : Leaf 80 where
  rectangle := ⟨(267/800),(67/200),(179/256),(45/64)⟩
  data := momentData0046
  roots := ![227261022547253608794,53714910632768253621562,21540995371750233080255,11939001236523118941564,1268052098094198739019]
  phase_lower := by decide +kernel
  phase_upper := by decide +kernel
  accepted := by decide +kernel

def leaf0099 : Leaf 80 where
  rectangle := ⟨(107/320),(67/200),(89/128),(179/256)⟩
  data := momentData0047
  roots := ![165555761008840648118,49329381300844191982354,22699082206108203385241,12202391843434117513880,1305665537575935270518]
  phase_lower := by decide +kernel
  phase_upper := by decide +kernel
  accepted := by decide +kernel

def leaf0100 : Leaf 80 where
  rectangle := ⟨(267/800),(107/320),(89/128),(179/256)⟩
  data := momentData0047
  roots := ![165097501275099940898,49156046088687755055620,22573840133836339656615,12111740937509203891504,1293541157405070194285]
  phase_lower := by decide +kernel
  phase_upper := by decide +kernel
  accepted := by decide +kernel

def leaf0101 : Leaf 80 where
  rectangle := ⟨(533/1600),(267/800),(179/256),(45/64)⟩
  data := momentData0048
  roots := ![168926428032416817446,53414317178463683502303,21306897900600413446107,11757409592293263392026,1241704681252091911002]
  phase_lower := by decide +kernel
  phase_upper := by decide +kernel
  accepted := by decide +kernel

def leaf0102 : Leaf 80 where
  rectangle := ⟨(133/400),(533/1600),(179/256),(45/64)⟩
  data := momentData0048
  roots := ![168468734920880189788,53225045092658620253112,21188955473131797980386,11669701765221680476382,1230109515813753638724]
  phase_lower := by decide +kernel
  phase_upper := by decide +kernel
  accepted := by decide +kernel

def leaf0103 : Leaf 80 where
  rectangle := ⟨(533/1600),(267/800),(89/128),(179/256)⟩
  data := momentData0049
  roots := ![163902051023129988459,49096753718337861416844,22451610316348253060919,12016567629891076181614,1278230791891082957156]
  phase_lower := by decide +kernel
  phase_upper := by decide +kernel
  accepted := by decide +kernel

def leaf0104 : Leaf 80 where
  rectangle := ⟨(133/400),(533/1600),(357/512),(179/256)⟩
  data := momentData0049
  roots := ![164040563227315179660,48923455509593154154111,22327247634258700634252,11926960273494875027239,1266316754319131974727]
  phase_lower := by decide +kernel
  phase_upper := by decide +kernel
  accepted := by decide +kernel

def leaf0105 : Leaf 80 where
  rectangle := ⟨(133/400),(533/1600),(89/128),(357/512)⟩
  data := momentData0049
  roots := ![164040563227315179660,48923455509593154154111,22327247634258700634252,11926960273494875027239,1266316754319131974727]
  phase_lower := by decide +kernel
  phase_upper := by decide +kernel
  accepted := by decide +kernel

def leaf0106 : Leaf 80 where
  rectangle := ⟨(267/800),(67/200),(177/256),(89/128)⟩
  data := momentData0051
  roots := ![211733939717422534631,45459975155615820843291,22697718011595687443213,12741877479069067128076,1439184618282847842310]
  phase_lower := by decide +kernel
  phase_upper := by decide +kernel
  accepted := by decide +kernel

def leaf0107 : Leaf 80 where
  rectangle := ⟨(267/800),(67/200),(11/16),(177/256)⟩
  data := momentData0051
  roots := ![211733939717422534631,45459975155615820843291,22697718011595687443213,12741877479069067128076,1439184618282847842310]
  phase_lower := by decide +kernel
  phase_upper := by decide +kernel
  accepted := by decide +kernel

def leaf0108 : Leaf 80 where
  rectangle := ⟨(533/1600),(267/800),(177/256),(89/128)⟩
  data := momentData0050
  roots := ![151415311151584593347,40337381129403045020481,23130977954351346794747,12814635197588242424132,1517234382072715220115]
  phase_lower := by decide +kernel
  phase_upper := by decide +kernel
  accepted := by decide +kernel

def leaf0109 : Leaf 80 where
  rectangle := ⟨(133/400),(533/1600),(355/512),(89/128)⟩
  data := momentData0051
  roots := ![367680500347108304873,44967775307074344891975,22320131970256220005369,12459179224529418939002,1399380936531151655152]
  phase_lower := by decide +kernel
  phase_upper := by decide +kernel
  accepted := by decide +kernel

def leaf0110 : Leaf 80 where
  rectangle := ⟨(133/400),(533/1600),(177/256),(355/512)⟩
  data := momentData0051
  roots := ![367680500347108304873,44967775307074344891975,22320131970256220005369,12459179224529418939002,1399380936531151655152]
  phase_lower := by decide +kernel
  phase_upper := by decide +kernel
  accepted := by decide +kernel

def leaf0111 : Leaf 80 where
  rectangle := ⟨(533/1600),(267/800),(11/16),(177/256)⟩
  data := momentData0052
  roots := ![152215211994420527740,40236549193237224050619,23129418977715488324182,12819385137202650149911,1520475053490023576073]
  phase_lower := by decide +kernel
  phase_upper := by decide +kernel
  accepted := by decide +kernel

def leaf0112 : Leaf 80 where
  rectangle := ⟨(133/400),(533/1600),(11/16),(177/256)⟩
  data := momentData0052
  roots := ![150944056293587763516,40095699691164023096335,23001613434823525026879,12723810032499460904917,1506300482263202514024]
  phase_lower := by decide +kernel
  phase_upper := by decide +kernel
  accepted := by decide +kernel

def leaf0113 : Leaf 80 where
  rectangle := ⟨(531/1600),(133/400),(359/512),(45/64)⟩
  data := momentData0054
  roots := ![166798020053890131079,53134940803806817623233,21076661231677942638192,11578051785988521542834,1215742799325065284159]
  phase_lower := by decide +kernel
  phase_upper := by decide +kernel
  accepted := by decide +kernel

def leaf0114 : Leaf 80 where
  rectangle := ⟨(531/1600),(133/400),(179/256),(359/512)⟩
  data := momentData0054
  roots := ![166798020053890131079,53134940803806817623233,21076661231677942638192,11578051785988521542834,1215742799325065284159]
  phase_lower := by decide +kernel
  phase_upper := by decide +kernel
  accepted := by decide +kernel

def leaf0115 : Leaf 80 where
  rectangle := ⟨(53/160),(531/1600),(359/512),(45/64)⟩
  data := momentData0054
  roots := ![167845166788550893192,52945820446466341117814,20959532418693305058687,11491355373594898218616,1204347834158234527392]
  phase_lower := by decide +kernel
  phase_upper := by decide +kernel
  accepted := by decide +kernel

def leaf0116 : Leaf 80 where
  rectangle := ⟨(53/160),(531/1600),(179/256),(359/512)⟩
  data := momentData0054
  roots := ![167845166788550893192,52945820446466341117814,20959532418693305058687,11491355373594898218616,1204347834158234527392]
  phase_lower := by decide +kernel
  phase_upper := by decide +kernel
  accepted := by decide +kernel

def leaf0117 : Leaf 80 where
  rectangle := ⟨(531/1600),(133/400),(357/512),(179/256)⟩
  data := momentData0054
  roots := ![166798020053890131079,53134940803806817623233,21076661231677942638192,11578051785988521542834,1215742799325065284159]
  phase_lower := by decide +kernel
  phase_upper := by decide +kernel
  accepted := by decide +kernel

def leaf0118 : Leaf 80 where
  rectangle := ⟨(531/1600),(133/400),(89/128),(357/512)⟩
  data := momentData0054
  roots := ![166798020053890131079,53134940803806817623233,21076661231677942638192,11578051785988521542834,1215742799325065284159]
  phase_lower := by decide +kernel
  phase_upper := by decide +kernel
  accepted := by decide +kernel

def leaf0119 : Leaf 80 where
  rectangle := ⟨(53/160),(531/1600),(357/512),(179/256)⟩
  data := momentData0054
  roots := ![167845166788550893192,52945820446466341117814,20959532418693305058687,11491355373594898218616,1204347834158234527392]
  phase_lower := by decide +kernel
  phase_upper := by decide +kernel
  accepted := by decide +kernel

def leaf0120 : Leaf 80 where
  rectangle := ⟨(53/160),(531/1600),(89/128),(357/512)⟩
  data := momentData0054
  roots := ![167845166788550893192,52945820446466341117814,20959532418693305058687,11491355373594898218616,1204347834158234527392]
  phase_lower := by decide +kernel
  phase_upper := by decide +kernel
  accepted := by decide +kernel

def leaf0121 : Leaf 80 where
  rectangle := ⟨(529/1600),(53/160),(359/512),(45/64)⟩
  data := momentData0055
  roots := ![171815918100521938127,56536171409430819703226,21559913447177203119035,10883138659363885893577,973778309525929496543]
  phase_lower := by decide +kernel
  phase_upper := by decide +kernel
  accepted := by decide +kernel

def leaf0122 : Leaf 80 where
  rectangle := ⟨(529/1600),(53/160),(179/256),(359/512)⟩
  data := momentData0055
  roots := ![171815918100521938127,56536171409430819703226,21559913447177203119035,10883138659363885893577,973778309525929496543]
  phase_lower := by decide +kernel
  phase_upper := by decide +kernel
  accepted := by decide +kernel

def leaf0123 : Leaf 80 where
  rectangle := ⟨(33/100),(529/1600),(359/512),(45/64)⟩
  data := momentData0055
  roots := ![172081255716638969196,56334370463678614223617,21439233128044947087105,10801330601528495525055,964628927748300194497]
  phase_lower := by decide +kernel
  phase_upper := by decide +kernel
  accepted := by decide +kernel

def leaf0124 : Leaf 80 where
  rectangle := ⟨(33/100),(529/1600),(179/256),(359/512)⟩
  data := momentData0055
  roots := ![172081255716638969196,56334370463678614223617,21439233128044947087105,10801330601528495525055,964628927748300194497]
  phase_lower := by decide +kernel
  phase_upper := by decide +kernel
  accepted := by decide +kernel

def leaf0125 : Leaf 80 where
  rectangle := ⟨(529/1600),(53/160),(357/512),(179/256)⟩
  data := momentData0053
  roots := ![166300167197612917009,52702126062035594111719,20863244518074275164896,11402187183717233101546,1190899110076124441157]
  phase_lower := by decide +kernel
  phase_upper := by decide +kernel
  accepted := by decide +kernel

def leaf0126 : Leaf 80 where
  rectangle := ⟨(529/1600),(53/160),(89/128),(357/512)⟩
  data := momentData0053
  roots := ![166300167197612917009,52702126062035594111719,20863244518074275164896,11402187183717233101546,1190899110076124441157]
  phase_lower := by decide +kernel
  phase_upper := by decide +kernel
  accepted := by decide +kernel

def leaf0127 : Leaf 80 where
  rectangle := ⟨(33/100),(529/1600),(357/512),(179/256)⟩
  data := momentData0056
  roots := ![165010845158200012718,51718941927334612081211,20958655148621689063459,11357175864345651197423,1178706875210688246359]
  phase_lower := by decide +kernel
  phase_upper := by decide +kernel
  accepted := by decide +kernel

end Erdos513.Certificates.ArithmeticA2Data
