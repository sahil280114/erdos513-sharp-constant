import Erdos513.Certificates.ArithmeticA3Moments02

/- Original A3 integer rows with proposed endpoint enclosures. All proof
fields below are checked in the Lean kernel; no external computation is trusted. -/
set_option maxHeartbeats 0
set_option maxRecDepth 300000
set_option Elab.async false

namespace Erdos513.Certificates.ArithmeticA3Data
open ArithmeticA3Certificate ArithmeticRows EndpointInterval
open ArithmeticA2Certificate (MomentData)

def leaf0192 : Leaf 80 where
  rectangle := ⟨(3/25),(13/100),(3/8),(33/80)⟩
  data := momentData0067
  roots := ![109351353852048415045,40378349310850030960,21459811207723966334414,92383111780826206146001,91073900734166842400158]
  phase_lower := by decide +kernel
  phase_upper := by decide +kernel
  accepted := by decide +kernel

def leaf0193 : Leaf 80 where
  rectangle := ⟨(3/25),(7/50),(3/10),(3/8)⟩
  data := momentData0065
  roots := ![142535693410316509264,83623576044786952274,21372525252254536999602,97077229104913787493252,90405799462479223195080]
  phase_lower := by decide +kernel
  phase_upper := by decide +kernel
  accepted := by decide +kernel

def leaf0194 : Leaf 80 where
  rectangle := ⟨(7/50),(4/25),(9/40),(3/10)⟩
  data := momentData0068
  roots := ![108148433126741213197249,73691778311131917541,25067917905463270424647,53105662183920278758562,41328406329287450933072]
  phase_lower := by decide +kernel
  phase_upper := by decide +kernel
  accepted := by decide +kernel

def leaf0195 : Leaf 80 where
  rectangle := ⟨(7/50),(4/25),(3/20),(9/40)⟩
  data := momentData0068
  roots := ![108148433126741213197249,73691778311131917541,25067917905463270424647,53105662183920278758562,41328406329287450933072]
  phase_lower := by decide +kernel
  phase_upper := by decide +kernel
  accepted := by decide +kernel

def leaf0196 : Leaf 80 where
  rectangle := ⟨(3/25),(7/50),(9/40),(3/10)⟩
  data := momentData0068
  roots := ![108102498084338925011078,54938371985627982610,25063873232892260916899,53105983625098836937375,41328381534640588480181]
  phase_lower := by decide +kernel
  phase_upper := by decide +kernel
  accepted := by decide +kernel

def leaf0197 : Leaf 80 where
  rectangle := ⟨(3/25),(7/50),(3/20),(9/40)⟩
  data := momentData0068
  roots := ![108102498084338925011078,54938371985627982610,25063873232892260916899,53105983625098836937375,41328381534640588480181]
  phase_lower := by decide +kernel
  phase_upper := by decide +kernel
  accepted := by decide +kernel

def leaf0198 : Leaf 80 where
  rectangle := ⟨(3/25),(4/25),0,(3/20)⟩
  data := momentData0069
  roots := ![183235041163567259074514,46248009993359300311,24683941280685331948427,24456465432327104120049,9986641088269172309174]
  phase_lower := by decide +kernel
  phase_upper := by decide +kernel
  accepted := by decide +kernel

def leaf0199 : Leaf 80 where
  rectangle := ⟨(79/400),(1/5),(189/320),(3/5)⟩
  data := momentData0074
  roots := ![76967918355258707964,28798482588648717414,45667949490160212971122,77165473225312243681986,89217651624852432394958]
  phase_lower := by decide +kernel
  phase_upper := by decide +kernel
  accepted := by decide +kernel

def leaf0200 : Leaf 80 where
  rectangle := ⟨(79/400),(1/5),(93/160),(189/320)⟩
  data := momentData0074
  roots := ![76967918355258707964,28798482588648717414,45667949490160212971122,77165473225312243681986,89217651624852432394958]
  phase_lower := by decide +kernel
  phase_upper := by decide +kernel
  accepted := by decide +kernel

def leaf0201 : Leaf 80 where
  rectangle := ⟨(39/200),(79/400),(189/320),(3/5)⟩
  data := momentData0074
  roots := ![74141812644942878410,27335470651241536607,45667531140801327545585,77165434965940081080290,89217653993921799316377]
  phase_lower := by decide +kernel
  phase_upper := by decide +kernel
  accepted := by decide +kernel

def leaf0202 : Leaf 80 where
  rectangle := ⟨(39/200),(79/400),(93/160),(189/320)⟩
  data := momentData0074
  roots := ![74141812644942878410,27335470651241536607,45667531140801327545585,77165434965940081080290,89217653993921799316377]
  phase_lower := by decide +kernel
  phase_upper := by decide +kernel
  accepted := by decide +kernel

def leaf0203 : Leaf 80 where
  rectangle := ⟨(39/200),(1/5),(9/16),(93/160)⟩
  data := momentData0073
  roots := ![131933658232071382504,54992348250419389439,40474558330510899667908,82657189026916123149705,90699737425376585270868]
  phase_lower := by decide +kernel
  phase_upper := by decide +kernel
  accepted := by decide +kernel

def leaf0204 : Leaf 80 where
  rectangle := ⟨(77/400),(39/200),(189/320),(3/5)⟩
  data := momentData0075
  roots := ![77642704734883212395,27601200898540588506,46734485492296133976637,76960907608455253607285,89147407762645829599584]
  phase_lower := by decide +kernel
  phase_upper := by decide +kernel
  accepted := by decide +kernel

def leaf0205 : Leaf 80 where
  rectangle := ⟨(77/400),(39/200),(93/160),(189/320)⟩
  data := momentData0075
  roots := ![77642704734883212395,27601200898540588506,46734485492296133976637,76960907608455253607285,89147407762645829599584]
  phase_lower := by decide +kernel
  phase_upper := by decide +kernel
  accepted := by decide +kernel

def leaf0206 : Leaf 80 where
  rectangle := ⟨(19/100),(77/400),(189/320),(3/5)⟩
  data := momentData0075
  roots := ![74074470157806704712,26019839568944592190,46734070620466280335807,76960877388125340519360,89147410034088402965262]
  phase_lower := by decide +kernel
  phase_upper := by decide +kernel
  accepted := by decide +kernel

def leaf0207 : Leaf 80 where
  rectangle := ⟨(19/100),(77/400),(93/160),(189/320)⟩
  data := momentData0075
  roots := ![74074470157806704712,26019839568944592190,46734070620466280335807,76960877388125340519360,89147410034088402965262]
  phase_lower := by decide +kernel
  phase_upper := by decide +kernel
  accepted := by decide +kernel

def leaf0208 : Leaf 80 where
  rectangle := ⟨(19/100),(39/200),(9/16),(93/160)⟩
  data := momentData0074
  roots := ![220672870176613153668,80658782703702345124,45668205959563790183715,77165404648180447597575,89217658298546363734005]
  phase_lower := by decide +kernel
  phase_upper := by decide +kernel
  accepted := by decide +kernel

def leaf0209 : Leaf 80 where
  rectangle := ⟨(39/200),(1/5),(87/160),(9/16)⟩
  data := momentData0076
  roots := ![92668959671104730166,51133134275623360599,36580409566138193163715,93105535470938444678815,89478487467170272503054]
  phase_lower := by decide +kernel
  phase_upper := by decide +kernel
  accepted := by decide +kernel

def leaf0210 : Leaf 80 where
  rectangle := ⟨(39/200),(1/5),(21/40),(87/160)⟩
  data := momentData0076
  roots := ![92668959671104730166,51133134275623360599,36580409566138193163715,93105535470938444678815,89478487467170272503054]
  phase_lower := by decide +kernel
  phase_upper := by decide +kernel
  accepted := by decide +kernel

def leaf0211 : Leaf 80 where
  rectangle := ⟨(19/100),(39/200),(87/160),(9/16)⟩
  data := momentData0076
  roots := ![91732667341643447164,49447581234441483923,36584640756059131639428,93105240728162725170658,89478486451034410879581]
  phase_lower := by decide +kernel
  phase_upper := by decide +kernel
  accepted := by decide +kernel

def leaf0212 : Leaf 80 where
  rectangle := ⟨(19/100),(39/200),(21/40),(87/160)⟩
  data := momentData0076
  roots := ![91732667341643447164,49447581234441483923,36584640756059131639428,93105240728162725170658,89478486451034410879581]
  phase_lower := by decide +kernel
  phase_upper := by decide +kernel
  accepted := by decide +kernel

def leaf0213 : Leaf 80 where
  rectangle := ⟨(3/16),(19/100),(189/320),(3/5)⟩
  data := momentData0078
  roots := ![73823649191445022128,25431850941705324544,38905896977835693655681,82406976646525141700969,91494309919834222684160]
  phase_lower := by decide +kernel
  phase_upper := by decide +kernel
  accepted := by decide +kernel

def leaf0214 : Leaf 80 where
  rectangle := ⟨(3/16),(19/100),(93/160),(189/320)⟩
  data := momentData0078
  roots := ![73823649191445022128,25431850941705324544,38905896977835693655681,82406976646525141700969,91494309919834222684160]
  phase_lower := by decide +kernel
  phase_upper := by decide +kernel
  accepted := by decide +kernel

def leaf0215 : Leaf 80 where
  rectangle := ⟨(37/200),(3/16),(189/320),(3/5)⟩
  data := momentData0078
  roots := ![74709114250290394650,25319335840959418878,38905049391928218561465,82406965580721119671834,91494312195032926142609]
  phase_lower := by decide +kernel
  phase_upper := by decide +kernel
  accepted := by decide +kernel

def leaf0216 : Leaf 80 where
  rectangle := ⟨(37/200),(3/16),(93/160),(189/320)⟩
  data := momentData0078
  roots := ![74709114250290394650,25319335840959418878,38905049391928218561465,82406965580721119671834,91494312195032926142609]
  phase_lower := by decide +kernel
  phase_upper := by decide +kernel
  accepted := by decide +kernel

def leaf0217 : Leaf 80 where
  rectangle := ⟨(37/200),(19/100),(9/16),(93/160)⟩
  data := momentData0077
  roots := ![145375328607936989581,51199010176636811012,47529189137899400088069,75789768083045641090459,88620923567963108656568]
  phase_lower := by decide +kernel
  phase_upper := by decide +kernel
  accepted := by decide +kernel

def leaf0218 : Leaf 80 where
  rectangle := ⟨(73/400),(37/200),(189/320),(3/5)⟩
  data := momentData0079
  roots := ![77787622561072161296,24412052435510402126,44826081734959672240783,73518656047479874653645,89032501705209332782734]
  phase_lower := by decide +kernel
  phase_upper := by decide +kernel
  accepted := by decide +kernel

def leaf0219 : Leaf 80 where
  rectangle := ⟨(73/400),(37/200),(93/160),(189/320)⟩
  data := momentData0079
  roots := ![77787622561072161296,24412052435510402126,44826081734959672240783,73518656047479874653645,89032501705209332782734]
  phase_lower := by decide +kernel
  phase_upper := by decide +kernel
  accepted := by decide +kernel

def leaf0220 : Leaf 80 where
  rectangle := ⟨(9/50),(73/400),(189/320),(3/5)⟩
  data := momentData0079
  roots := ![79557643359682555695,24641305779589747471,44824929168782444088534,73518656619967935724024,89032504269349253644294]
  phase_lower := by decide +kernel
  phase_upper := by decide +kernel
  accepted := by decide +kernel

def leaf0221 : Leaf 80 where
  rectangle := ⟨(9/50),(73/400),(93/160),(189/320)⟩
  data := momentData0079
  roots := ![79557643359682555695,24641305779589747471,44824929168782444088534,73518656619967935724024,89032504269349253644294]
  phase_lower := by decide +kernel
  phase_upper := by decide +kernel
  accepted := by decide +kernel

def leaf0222 : Leaf 80 where
  rectangle := ⟨(9/50),(37/200),(9/16),(93/160)⟩
  data := momentData0078
  roots := ![218492122734345064534,73398941149423534978,38904912235700370834149,82406974317666808224879,91494316307657376589603]
  phase_lower := by decide +kernel
  phase_upper := by decide +kernel
  accepted := by decide +kernel

def leaf0223 : Leaf 80 where
  rectangle := ⟨(37/200),(19/100),(87/160),(9/16)⟩
  data := momentData0080
  roots := ![110695810207476412113,47793619534385879095,42852270314786445153043,82087745289402471022462,89158863592705364496206]
  phase_lower := by decide +kernel
  phase_upper := by decide +kernel
  accepted := by decide +kernel

def leaf0224 : Leaf 80 where
  rectangle := ⟨(37/200),(19/100),(21/40),(87/160)⟩
  data := momentData0080
  roots := ![110695810207476412113,47793619534385879095,42852270314786445153043,82087745289402471022462,89158863592705364496206]
  phase_lower := by decide +kernel
  phase_upper := by decide +kernel
  accepted := by decide +kernel

def leaf0225 : Leaf 80 where
  rectangle := ⟨(9/50),(37/200),(87/160),(9/16)⟩
  data := momentData0080
  roots := ![109891806271507217387,46491405421899403753,42854452880133417900118,82087548442418988855997,89158863077731428819775]
  phase_lower := by decide +kernel
  phase_upper := by decide +kernel
  accepted := by decide +kernel

def leaf0226 : Leaf 80 where
  rectangle := ⟨(9/50),(37/200),(21/40),(87/160)⟩
  data := momentData0080
  roots := ![109891806271507217387,46491405421899403753,42854452880133417900118,82087548442418988855997,89158863077731428819775]
  phase_lower := by decide +kernel
  phase_upper := by decide +kernel
  accepted := by decide +kernel

def leaf0227 : Leaf 80 where
  rectangle := ⟨(19/100),(1/5),(39/80),(21/40)⟩
  data := momentData0081
  roots := ![112557583773472591684,94650411860370862683,32745586998370423406540,96633659026059986551636,88267080297015568057831]
  phase_lower := by decide +kernel
  phase_upper := by decide +kernel
  accepted := by decide +kernel

def leaf0228 : Leaf 80 where
  rectangle := ⟨(19/100),(1/5),(9/20),(39/80)⟩
  data := momentData0081
  roots := ![112557583773472591684,94650411860370862683,32745586998370423406540,96633659026059986551636,88267080297015568057831]
  phase_lower := by decide +kernel
  phase_upper := by decide +kernel
  accepted := by decide +kernel

def leaf0229 : Leaf 80 where
  rectangle := ⟨(9/50),(19/100),(39/80),(21/40)⟩
  data := momentData0081
  roots := ![106026984835461686154,84722843715632434706,32754688196691054308702,96633146744521698303989,88267085123221906507490]
  phase_lower := by decide +kernel
  phase_upper := by decide +kernel
  accepted := by decide +kernel

def leaf0230 : Leaf 80 where
  rectangle := ⟨(9/50),(19/100),(9/20),(39/80)⟩
  data := momentData0081
  roots := ![106026984835461686154,84722843715632434706,32754688196691054308702,96633146744521698303989,88267085123221906507490]
  phase_lower := by decide +kernel
  phase_upper := by decide +kernel
  accepted := by decide +kernel

def leaf0231 : Leaf 80 where
  rectangle := ⟨(71/400),(9/50),(189/320),(3/5)⟩
  data := momentData0084
  roots := ![83310764072006074122,23930068628976818817,51331901599873096052448,65205516301539142663104,85251780518477080879215]
  phase_lower := by decide +kernel
  phase_upper := by decide +kernel
  accepted := by decide +kernel

def leaf0232 : Leaf 80 where
  rectangle := ⟨(71/400),(9/50),(93/160),(189/320)⟩
  data := momentData0084
  roots := ![83310764072006074122,23930068628976818817,51331901599873096052448,65205516301539142663104,85251780518477080879215]
  phase_lower := by decide +kernel
  phase_upper := by decide +kernel
  accepted := by decide +kernel

def leaf0233 : Leaf 80 where
  rectangle := ⟨(7/40),(71/400),(189/320),(3/5)⟩
  data := momentData0084
  roots := ![83623697649210095963,23360374921924470071,51330405539937564068566,65205540566422338110834,85251783281675688689878]
  phase_lower := by decide +kernel
  phase_upper := by decide +kernel
  accepted := by decide +kernel

def leaf0234 : Leaf 80 where
  rectangle := ⟨(7/40),(71/400),(93/160),(189/320)⟩
  data := momentData0084
  roots := ![83623697649210095963,23360374921924470071,51330405539937564068566,65205540566422338110834,85251783281675688689878]
  phase_lower := by decide +kernel
  phase_upper := by decide +kernel
  accepted := by decide +kernel

def leaf0235 : Leaf 80 where
  rectangle := ⟨(7/40),(9/50),(9/16),(93/160)⟩
  data := momentData0083
  roots := ![152491691215459195270,46241777762296632593,44314074724994676293718,73530267415993459308899,88988966417537597555944]
  phase_lower := by decide +kernel
  phase_upper := by decide +kernel
  accepted := by decide +kernel

def leaf0236 : Leaf 80 where
  rectangle := ⟨(69/400),(7/40),(189/320),(3/5)⟩
  data := momentData0085
  roots := ![79144214310242263067,22264108621323511929,43384448865496551091261,72682427000120460993430,89226309387271012439276]
  phase_lower := by decide +kernel
  phase_upper := by decide +kernel
  accepted := by decide +kernel

def leaf0237 : Leaf 80 where
  rectangle := ⟨(69/400),(7/40),(93/160),(189/320)⟩
  data := momentData0085
  roots := ![79144214310242263067,22264108621323511929,43384448865496551091261,72682427000120460993430,89226309387271012439276]
  phase_lower := by decide +kernel
  phase_upper := by decide +kernel
  accepted := by decide +kernel

def leaf0238 : Leaf 80 where
  rectangle := ⟨(17/100),(69/400),(189/320),(3/5)⟩
  data := momentData0085
  roots := ![80427854057665946846,22112554795074797764,43383016443567986317186,72682447046010764897398,89226311620218833576266]
  phase_lower := by decide +kernel
  phase_upper := by decide +kernel
  accepted := by decide +kernel

def leaf0239 : Leaf 80 where
  rectangle := ⟨(17/100),(69/400),(93/160),(189/320)⟩
  data := momentData0085
  roots := ![80427854057665946846,22112554795074797764,43383016443567986317186,72682447046010764897398,89226311620218833576266]
  phase_lower := by decide +kernel
  phase_upper := by decide +kernel
  accepted := by decide +kernel

def leaf0240 : Leaf 80 where
  rectangle := ⟨(17/100),(7/40),(9/16),(93/160)⟩
  data := momentData0084
  roots := ![245185829157473634808,68015960125117477672,51329203934558578703299,65205588881164328534431,85251788247401577211461]
  phase_lower := by decide +kernel
  phase_upper := by decide +kernel
  accepted := by decide +kernel

def leaf0241 : Leaf 80 where
  rectangle := ⟨(7/40),(9/50),(87/160),(9/16)⟩
  data := momentData0086
  roots := ![111136137730944680941,43437469676563597274,37911325355044582144720,86417741920629314658699,90701600608766275450254]
  phase_lower := by decide +kernel
  phase_upper := by decide +kernel
  accepted := by decide +kernel

def leaf0242 : Leaf 80 where
  rectangle := ⟨(7/40),(9/50),(21/40),(87/160)⟩
  data := momentData0086
  roots := ![111136137730944680941,43437469676563597274,37911325355044582144720,86417741920629314658699,90701600608766275450254]
  phase_lower := by decide +kernel
  phase_upper := by decide +kernel
  accepted := by decide +kernel

def leaf0243 : Leaf 80 where
  rectangle := ⟨(17/100),(7/40),(87/160),(9/16)⟩
  data := momentData0086
  roots := ![108489077713221215146,41396462872842779156,37912678686830788069574,86417603362761037991798,90701600744902740690786]
  phase_lower := by decide +kernel
  phase_upper := by decide +kernel
  accepted := by decide +kernel

def leaf0244 : Leaf 80 where
  rectangle := ⟨(17/100),(7/40),(21/40),(87/160)⟩
  data := momentData0086
  roots := ![108489077713221215146,41396462872842779156,37912678686830788069574,86417603362761037991798,90701600744902740690786]
  phase_lower := by decide +kernel
  phase_upper := by decide +kernel
  accepted := by decide +kernel

def leaf0245 : Leaf 80 where
  rectangle := ⟨(67/400),(17/100),(189/320),(3/5)⟩
  data := momentData0088
  roots := ![77822332294019187295,21182409813081221547,48537361512187981736177,69658258136240882275899,87441269889271258999417]
  phase_lower := by decide +kernel
  phase_upper := by decide +kernel
  accepted := by decide +kernel

def leaf0246 : Leaf 80 where
  rectangle := ⟨(67/400),(17/100),(93/160),(189/320)⟩
  data := momentData0088
  roots := ![77822332294019187295,21182409813081221547,48537361512187981736177,69658258136240882275899,87441269889271258999417]
  phase_lower := by decide +kernel
  phase_upper := by decide +kernel
  accepted := by decide +kernel

def leaf0247 : Leaf 80 where
  rectangle := ⟨(33/200),(67/400),(189/320),(3/5)⟩
  data := momentData0088
  roots := ![79741364142199311511,20862083192791241465,48536033705478359227478,69658282826873035304459,87441271844296157813732]
  phase_lower := by decide +kernel
  phase_upper := by decide +kernel
  accepted := by decide +kernel

def leaf0248 : Leaf 80 where
  rectangle := ⟨(33/200),(67/400),(93/160),(189/320)⟩
  data := momentData0088
  roots := ![79741364142199311511,20862083192791241465,48536033705478359227478,69658282826873035304459,87441271844296157813732]
  phase_lower := by decide +kernel
  phase_upper := by decide +kernel
  accepted := by decide +kernel

def leaf0249 : Leaf 80 where
  rectangle := ⟨(33/200),(17/100),(9/16),(93/160)⟩
  data := momentData0087
  roots := ![151977268114418388490,41514500834853838349,42388082837878914833005,72661105235737312155802,89267035055399588435597]
  phase_lower := by decide +kernel
  phase_upper := by decide +kernel
  accepted := by decide +kernel

def leaf0250 : Leaf 80 where
  rectangle := ⟨(13/80),(33/200),(189/320),(3/5)⟩
  data := momentData0089
  roots := ![77571297102044691302,20069856794266482404,45208852596876583593864,69105455229559499803670,87763713128201321982873]
  phase_lower := by decide +kernel
  phase_upper := by decide +kernel
  accepted := by decide +kernel

def leaf0251 : Leaf 80 where
  rectangle := ⟨(13/80),(33/200),(93/160),(189/320)⟩
  data := momentData0089
  roots := ![77571297102044691302,20069856794266482404,45208852596876583593864,69105455229559499803670,87763713128201321982873]
  phase_lower := by decide +kernel
  phase_upper := by decide +kernel
  accepted := by decide +kernel

def leaf0252 : Leaf 80 where
  rectangle := ⟨(4/25),(13/80),(189/320),(3/5)⟩
  data := momentData0089
  roots := ![77715933540271107369,19599503993694404517,45207474025839536470457,69105479654428470681236,87763714781988034226024]
  phase_lower := by decide +kernel
  phase_upper := by decide +kernel
  accepted := by decide +kernel

def leaf0253 : Leaf 80 where
  rectangle := ⟨(4/25),(13/80),(93/160),(189/320)⟩
  data := momentData0089
  roots := ![77715933540271107369,19599503993694404517,45207474025839536470457,69105479654428470681236,87763714781988034226024]
  phase_lower := by decide +kernel
  phase_upper := by decide +kernel
  accepted := by decide +kernel

def leaf0254 : Leaf 80 where
  rectangle := ⟨(4/25),(33/200),(9/16),(93/160)⟩
  data := momentData0087
  roots := ![149592428361825367525,39510034912646359136,42385487682679188268028,72661132280958221878163,89267038433677207071202]
  phase_lower := by decide +kernel
  phase_upper := by decide +kernel
  accepted := by decide +kernel

def leaf0255 : Leaf 80 where
  rectangle := ⟨(33/200),(17/100),(87/160),(9/16)⟩
  data := momentData0090
  roots := ![126309815975608265562,40406244123816583153,39559445251117430701688,78466365755298288172455,90212853061287177689927]
  phase_lower := by decide +kernel
  phase_upper := by decide +kernel
  accepted := by decide +kernel

end Erdos513.Certificates.ArithmeticA3Data
