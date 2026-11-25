import Erdos513.Certificates.ArithmeticA5Moments01
import Erdos513.Certificates.ArithmeticA5Moments02

/- Original A5 integer rows with proposed endpoint enclosures. All proof
fields below are checked in the Lean kernel; no external computation is trusted. -/
set_option maxHeartbeats 0
set_option maxRecDepth 300000
set_option Elab.async false

namespace Erdos513.Certificates.ArithmeticA5Data
open ArithmeticA5Certificate ArithmeticRows EndpointInterval
open ArithmeticGroupedMoments

def leaf0064 : Leaf 80 where
  rectangle := ⟨(21/200),(11/100),(51/80),(13/20)⟩
  data := momentData0020
  roots := ![485688992710562306067,9949818412294248243,865006690208386879158,324049585392204858012,10864741586420058456]
  phase_lower := by decide +kernel
  phase_upper := by decide +kernel
  accepted := by decide +kernel

def leaf0065 : Leaf 80 where
  rectangle := ⟨(21/200),(11/100),(5/8),(51/80)⟩
  data := momentData0020
  roots := ![548129263070744299447,9835841558314470854,865006690208386879158,324049585392204858012,10864741586420058456]
  phase_lower := by decide +kernel
  phase_upper := by decide +kernel
  accepted := by decide +kernel

def leaf0066 : Leaf 80 where
  rectangle := ⟨(1/10),(21/200),(5/8),(13/20)⟩
  data := momentData0020
  roots := ![734030076835924424568,16262118132760609893,865015574440125284609,324049587706555657186,10864741573932943023]
  phase_lower := by decide +kernel
  phase_upper := by decide +kernel
  accepted := by decide +kernel

def leaf0067 : Leaf 80 where
  rectangle := ⟨(1/10),(11/100),(3/5),(49/80)⟩
  data := momentData0022
  roots := ![1140482895851748824666,7044542502051974415,845668303681572483240,323360901711066513369,10805001913785167462]
  phase_lower := by decide +kernel
  phase_upper := by decide +kernel
  accepted := by decide +kernel

def leaf0068 : Leaf 80 where
  rectangle := ⟨(1/10),(11/100),(49/80),(5/8)⟩
  data := momentData0022
  roots := ![800840507615045290038,7233781987138849395,845668303681572483240,323360901711066513369,10805001913785167462]
  phase_lower := by decide +kernel
  phase_upper := by decide +kernel
  accepted := by decide +kernel

def leaf0069 : Leaf 80 where
  rectangle := ⟨(3/25),(7/50),(19/20),1⟩
  data := momentData0024
  roots := ![6416039179254386399862,26074218405994502788,21268365621001797,1223647874326807648202,54456464484830560393]
  phase_lower := by decide +kernel
  phase_upper := by decide +kernel
  accepted := by decide +kernel

def leaf0070 : Leaf 80 where
  rectangle := ⟨(13/100),(7/50),(9/10),(19/20)⟩
  data := momentData0025
  roots := ![6712979882136200585832,770550181928838566319,49711903717620585,1228772696103774206501,54677227896227199273]
  phase_lower := by decide +kernel
  phase_upper := by decide +kernel
  accepted := by decide +kernel

def leaf0071 : Leaf 80 where
  rectangle := ⟨(3/25),(13/100),(9/10),(19/20)⟩
  data := momentData0025
  roots := ![6938453404330327785164,784019495643359789701,58593646211060137,1228772524433737915227,54677227811316560853]
  phase_lower := by decide +kernel
  phase_upper := by decide +kernel
  accepted := by decide +kernel

def leaf0072 : Leaf 80 where
  rectangle := ⟨(13/100),(7/50),(7/8),(9/10)⟩
  data := momentData0026
  roots := ![6167764065085889003873,0,2212293620955523655346,897450540253439471110,48273928456950754140]
  phase_lower := by decide +kernel
  phase_upper := by decide +kernel
  accepted := by decide +kernel

def leaf0073 : Leaf 80 where
  rectangle := ⟨(13/100),(7/50),(17/20),(7/8)⟩
  data := momentData0026
  roots := ![3778001363087088904776,87663346249703382534,2212293620955523655346,897450540253439471110,48273928456950754140]
  phase_lower := by decide +kernel
  phase_upper := by decide +kernel
  accepted := by decide +kernel

def leaf0074 : Leaf 80 where
  rectangle := ⟨(3/25),(13/100),(7/8),(9/10)⟩
  data := momentData0027
  roots := ![3972597170528137902248,63479026770079885243,666983033274335601942,1132125070009799093972,52470833502341732507]
  phase_lower := by decide +kernel
  phase_upper := by decide +kernel
  accepted := by decide +kernel

def leaf0075 : Leaf 80 where
  rectangle := ⟨(3/25),(13/100),(17/20),(7/8)⟩
  data := momentData0027
  roots := ![5228463168654109092863,798357850073426418116,666983033274335601942,1132125070009799093972,52470833502341732507]
  phase_lower := by decide +kernel
  phase_upper := by decide +kernel
  accepted := by decide +kernel

def leaf0076 : Leaf 80 where
  rectangle := ⟨(13/100),(7/50),(33/40),(17/20)⟩
  data := momentData0028
  roots := ![4109685554502800631555,129976037262976021861,3487551797828380780833,685023884096530972166,43240801043535245030]
  phase_lower := by decide +kernel
  phase_upper := by decide +kernel
  accepted := by decide +kernel

def leaf0077 : Leaf 80 where
  rectangle := ⟨(27/200),(7/50),(13/16),(33/40)⟩
  data := momentData0029
  roots := ![2077544275043575789568,87911205891805768771,3856993150160418017342,603359818098615876547,40735673776247421422]
  phase_lower := by decide +kernel
  phase_upper := by decide +kernel
  accepted := by decide +kernel

def leaf0078 : Leaf 80 where
  rectangle := ⟨(27/200),(7/50),(4/5),(13/16)⟩
  data := momentData0029
  roots := ![2574323778693732565009,578300992896678658313,3856993150160418017342,603359818098615876547,40735673776247421422]
  phase_lower := by decide +kernel
  phase_upper := by decide +kernel
  accepted := by decide +kernel

def leaf0079 : Leaf 80 where
  rectangle := ⟨(13/100),(27/200),(4/5),(33/40)⟩
  data := momentData0029
  roots := ![3709695606814487401148,667042594521495723279,3856986698884359176778,603359846659841265028,40735673793481800673]
  phase_lower := by decide +kernel
  phase_upper := by decide +kernel
  accepted := by decide +kernel

def leaf0080 : Leaf 80 where
  rectangle := ⟨(3/25),(13/100),(33/40),(17/20)⟩
  data := momentData0028
  roots := ![4609476042626585077461,137896932603413879492,3487540020965738324286,685023882848687782872,43240801044306326354]
  phase_lower := by decide +kernel
  phase_upper := by decide +kernel
  accepted := by decide +kernel

def leaf0081 : Leaf 80 where
  rectangle := ⟨(3/25),(13/100),(4/5),(33/40)⟩
  data := momentData0029
  roots := ![3974932397908189281933,675716953951259244505,3856980925960723646217,603359908556430872750,40735673824026252313]
  phase_lower := by decide +kernel
  phase_upper := by decide +kernel
  accepted := by decide +kernel

def leaf0082 : Leaf 80 where
  rectangle := ⟨(27/200),(7/50),(63/80),(4/5)⟩
  data := momentData0032
  roots := ![2087332347169203002790,109901864980183819206,5244153317451007857702,350861054703964632607,33072327376197657131]
  phase_lower := by decide +kernel
  phase_upper := by decide +kernel
  accepted := by decide +kernel

def leaf0083 : Leaf 80 where
  rectangle := ⟨(27/200),(7/50),(31/40),(63/80)⟩
  data := momentData0032
  roots := ![2565207653584334979919,617456024287089210948,5244153317451007857702,350861054703964632607,33072327376197657131]
  phase_lower := by decide +kernel
  phase_upper := by decide +kernel
  accepted := by decide +kernel

def leaf0084 : Leaf 80 where
  rectangle := ⟨(13/100),(27/200),(63/80),(4/5)⟩
  data := momentData0032
  roots := ![2267518467113136450462,111976072931174238509,5244146911330577733720,350861108495290498942,33072327406141157775]
  phase_lower := by decide +kernel
  phase_upper := by decide +kernel
  accepted := by decide +kernel

def leaf0085 : Leaf 80 where
  rectangle := ⟨(13/100),(27/200),(31/40),(63/80)⟩
  data := momentData0032
  roots := ![2339486948407029739466,619110744849104701378,5244146911330577733720,350861108495290498942,33072327406141157775]
  phase_lower := by decide +kernel
  phase_upper := by decide +kernel
  accepted := by decide +kernel

def leaf0086 : Leaf 80 where
  rectangle := ⟨(27/200),(7/50),(61/80),(31/40)⟩
  data := momentData0033
  roots := ![2057624928938999299530,147490348318861284383,6494573861502006742110,90708565936250651918,22908941421259708213]
  phase_lower := by decide +kernel
  phase_upper := by decide +kernel
  accepted := by decide +kernel

def leaf0087 : Leaf 80 where
  rectangle := ⟨(27/200),(7/50),(3/4),(61/80)⟩
  data := momentData0030
  roots := ![2080478357278450898534,193541168190797586895,6403207038897038554235,59314285912712065782,21242182625873303970]
  phase_lower := by decide +kernel
  phase_upper := by decide +kernel
  accepted := by decide +kernel

def leaf0088 : Leaf 80 where
  rectangle := ⟨(13/100),(27/200),(61/80),(31/40)⟩
  data := momentData0033
  roots := ![2171243946487582149318,147316924821354379541,6494569355061690501705,90708651891039066116,22908941463369711665]
  phase_lower := by decide +kernel
  phase_upper := by decide +kernel
  accepted := by decide +kernel

def leaf0089 : Leaf 80 where
  rectangle := ⟨(13/100),(27/200),(3/4),(61/80)⟩
  data := momentData0033
  roots := ![2236080005878062890733,732632095781442598257,6494569355061690501705,90708651891039066116,22908941463369711665]
  phase_lower := by decide +kernel
  phase_upper := by decide +kernel
  accepted := by decide +kernel

def leaf0090 : Leaf 80 where
  rectangle := ⟨(1/8),(13/100),(63/80),(4/5)⟩
  data := momentData0032
  roots := ![2457548378522650639770,113885349282294672958,5244141178809382790304,350861154571704112499,33072327430847895960]
  phase_lower := by decide +kernel
  phase_upper := by decide +kernel
  accepted := by decide +kernel

def leaf0091 : Leaf 80 where
  rectangle := ⟨(1/8),(13/100),(31/40),(63/80)⟩
  data := momentData0032
  roots := ![2130055935116698414989,620630979171905467298,5244141178809382790304,350861154571704112499,33072327430847895960]
  phase_lower := by decide +kernel
  phase_upper := by decide +kernel
  accepted := by decide +kernel

def leaf0092 : Leaf 80 where
  rectangle := ⟨(3/25),(1/8),(63/80),(4/5)⟩
  data := momentData0032
  roots := ![2639971061101525968354,115636474875099989550,5244136070926358432442,350861193794309161456,33072327451077664841]
  phase_lower := by decide +kernel
  phase_upper := by decide +kernel
  accepted := by decide +kernel

def leaf0093 : Leaf 80 where
  rectangle := ⟨(3/25),(1/8),(31/40),(63/80)⟩
  data := momentData0032
  roots := ![1985426385136713781945,622022360722180673757,5244136070926358432442,350861193794309161456,33072327451077664841]
  phase_lower := by decide +kernel
  phase_upper := by decide +kernel
  accepted := by decide +kernel

def leaf0094 : Leaf 80 where
  rectangle := ⟨(1/8),(13/100),(61/80),(31/40)⟩
  data := momentData0033
  roots := ![2300086003165849947002,147141756185872211387,6494565321414432462071,90708725591808060622,22908941498115190750]
  phase_lower := by decide +kernel
  phase_upper := by decide +kernel
  accepted := by decide +kernel

def leaf0095 : Leaf 80 where
  rectangle := ⟨(1/8),(13/100),(3/4),(61/80)⟩
  data := momentData0033
  roots := ![1972734937890070883789,732036788375924549714,6494565321414432462071,90708725591808060622,22908941498115190750]
  phase_lower := by decide +kernel
  phase_upper := by decide +kernel
  accepted := by decide +kernel

def leaf0096 : Leaf 80 where
  rectangle := ⟨(3/25),(1/8),(61/80),(31/40)⟩
  data := momentData0033
  roots := ![2423679676473033439208,146965471036327860245,6494561726277193012058,90708788398141067637,22908941526564651000]
  phase_lower := by decide +kernel
  phase_upper := by decide +kernel
  accepted := by decide +kernel

def leaf0097 : Leaf 80 where
  rectangle := ⟨(3/25),(1/8),(3/4),(61/80)⟩
  data := momentData0033
  roots := ![1768516256101135984914,731471998268034634930,6494561726277193012058,90708788398141067637,22908941526564651000]
  phase_lower := by decide +kernel
  phase_upper := by decide +kernel
  accepted := by decide +kernel

def leaf0098 : Leaf 80 where
  rectangle := ⟨(11/80),(7/50),(119/160),(3/4)⟩
  data := momentData0035
  roots := ![1562098217717153957051,0,6706303450516498512277,7624417901874418559,19815698439931746661]
  phase_lower := by decide +kernel
  phase_upper := by decide +kernel
  accepted := by decide +kernel

def leaf0099 : Leaf 80 where
  rectangle := ⟨(11/80),(7/50),(59/80),(119/160)⟩
  data := momentData0035
  roots := ![1049015342594424060713,96658624396970719880,6706303450516498512277,7624417901874418559,19815698439931746661]
  phase_lower := by decide +kernel
  phase_upper := by decide +kernel
  accepted := by decide +kernel

def leaf0100 : Leaf 80 where
  rectangle := ⟨(27/200),(11/80),(59/80),(119/160)⟩
  data := momentData0035
  roots := ![1054154497859653785917,95594363323904663765,6706302448185680802943,7624455758641731924,19815698466827247490]
  phase_lower := by decide +kernel
  phase_upper := by decide +kernel
  accepted := by decide +kernel

def leaf0101 : Leaf 80 where
  rectangle := ⟨(27/200),(11/80),(119/160),(3/4)⟩
  data := momentData0035
  roots := ![1602338056494176067217,0,6706302448185680802943,7624455758641731924,19815698466827247490]
  phase_lower := by decide +kernel
  phase_upper := by decide +kernel
  accepted := by decide +kernel

def leaf0102 : Leaf 80 where
  rectangle := ⟨(11/80),(7/50),(117/160),(59/80)⟩
  data := momentData0036
  roots := ![1064505680770254043753,92234330754481171111,6816963649307476993364,628891817080017,19910147869733861159]
  phase_lower := by decide +kernel
  phase_upper := by decide +kernel
  accepted := by decide +kernel

def leaf0103 : Leaf 80 where
  rectangle := ⟨(11/80),(7/50),(29/40),(117/160)⟩
  data := momentData0036
  roots := ![1279148270715551452799,399609713662452425216,6816963649307476993364,628891817080017,19910147869733861159]
  phase_lower := by decide +kernel
  phase_upper := by decide +kernel
  accepted := by decide +kernel

def leaf0104 : Leaf 80 where
  rectangle := ⟨(27/200),(11/80),(117/160),(59/80)⟩
  data := momentData0036
  roots := ![1085875511516780222250,91054612761396336663,6816962797767872574549,674218521908837,19910147896913511624]
  phase_lower := by decide +kernel
  phase_upper := by decide +kernel
  accepted := by decide +kernel

def leaf0105 : Leaf 80 where
  rectangle := ⟨(27/200),(11/80),(29/40),(117/160)⟩
  data := momentData0036
  roots := ![1117155230720064408832,398311858141006376582,6816962797767872574549,674218521908837,19910147896913511624]
  phase_lower := by decide +kernel
  phase_upper := by decide +kernel
  accepted := by decide +kernel

def leaf0106 : Leaf 80 where
  rectangle := ⟨(13/100),(27/200),(59/80),(119/160)⟩
  data := momentData0035
  roots := ![1207184124786463424116,96691306005373217045,6706302491834662261817,7624527879404179295,19815698513654587615]
  phase_lower := by decide +kernel
  phase_upper := by decide +kernel
  accepted := by decide +kernel

def leaf0107 : Leaf 80 where
  rectangle := ⟨(13/100),(27/200),(119/160),(3/4)⟩
  data := momentData0035
  roots := ![1761007923404251506833,0,6706302491834662261817,7624527879404179295,19815698513654587615]
  phase_lower := by decide +kernel
  phase_upper := by decide +kernel
  accepted := by decide +kernel

def leaf0108 : Leaf 80 where
  rectangle := ⟨(13/100),(27/200),(29/40),(117/160)⟩
  data := momentData0036
  roots := ![1031067733230481381842,399089693970412120975,6816963110458514770078,755999601361318,19910147944235623138]
  phase_lower := by decide +kernel
  phase_upper := by decide +kernel
  accepted := by decide +kernel

def leaf0109 : Leaf 80 where
  rectangle := ⟨(13/100),(27/200),(117/160),(59/80)⟩
  data := momentData0036
  roots := ![1233971747787338872248,91997299906179369780,6816963110458514770078,755999601361318,19910147944235623138]
  phase_lower := by decide +kernel
  phase_upper := by decide +kernel
  accepted := by decide +kernel

def leaf0110 : Leaf 80 where
  rectangle := ⟨(11/80),(7/50),(23/32),(29/40)⟩
  data := momentData0038
  roots := ![1065061490084711300540,106997749733570941040,6707559030005528992159,784445104845599,19633822946810120114]
  phase_lower := by decide +kernel
  phase_upper := by decide +kernel
  accepted := by decide +kernel

def leaf0111 : Leaf 80 where
  rectangle := ⟨(11/80),(7/50),(57/80),(23/32)⟩
  data := momentData0038
  roots := ![1278887332775964564739,447564791931297235444,6707559030005528992159,784445104845599,19633822946810120114]
  phase_lower := by decide +kernel
  phase_upper := by decide +kernel
  accepted := by decide +kernel

def leaf0112 : Leaf 80 where
  rectangle := ⟨(27/200),(11/80),(23/32),(29/40)⟩
  data := momentData0038
  roots := ![1064894372707959705699,105097329615483864672,6707559294968489405948,829941209175030,19633822974913434778]
  phase_lower := by decide +kernel
  phase_upper := by decide +kernel
  accepted := by decide +kernel

def leaf0113 : Leaf 80 where
  rectangle := ⟨(27/200),(11/80),(57/80),(23/32)⟩
  data := momentData0038
  roots := ![1104606635792931895889,445549366468383845239,6707559294968489405948,829941209175030,19633822974913434778]
  phase_lower := by decide +kernel
  phase_upper := by decide +kernel
  accepted := by decide +kernel

def leaf0114 : Leaf 80 where
  rectangle := ⟨(11/80),(7/50),(113/160),(57/80)⟩
  data := momentData0039
  roots := ![1056811924095733519985,123713778244777298156,6540392397857947356459,9034110194494943698,19421383364328846612]
  phase_lower := by decide +kernel
  phase_upper := by decide +kernel
  accepted := by decide +kernel

def leaf0115 : Leaf 80 where
  rectangle := ⟨(11/80),(7/50),(7/10),(113/160)⟩
  data := momentData0039
  roots := ![1268548551936165147200,502353858337308397119,6540392397857947356459,9034110194494943698,19421383364328846612]
  phase_lower := by decide +kernel
  phase_upper := by decide +kernel
  accepted := by decide +kernel

def leaf0116 : Leaf 80 where
  rectangle := ⟨(27/200),(11/80),(113/160),(57/80)⟩
  data := momentData0039
  roots := ![1033705381484447812545,121061187842812029689,6540394041704451084037,9034126529150844710,19421383390804303638]
  phase_lower := by decide +kernel
  phase_upper := by decide +kernel
  accepted := by decide +kernel

def leaf0117 : Leaf 80 where
  rectangle := ⟨(27/200),(11/80),(7/10),(113/160)⟩
  data := momentData0039
  roots := ![1083399140820410006391,499592993389265091103,6540394041704451084037,9034126529150844710,19421383390804303638]
  phase_lower := by decide +kernel
  phase_upper := by decide +kernel
  accepted := by decide +kernel

def leaf0118 : Leaf 80 where
  rectangle := ⟨(53/400),(27/200),(23/32),(29/40)⟩
  data := momentData0038
  roots := ![1076099591174839093143,103263570573913020023,6707559543990397258181,872334121559604,19633823000531668346]
  phase_lower := by decide +kernel
  phase_upper := by decide +kernel
  accepted := by decide +kernel

def leaf0119 : Leaf 80 where
  rectangle := ⟨(53/400),(27/200),(57/80),(23/32)⟩
  data := momentData0038
  roots := ![933494306991355302268,443604742565499181984,6707559543990397258181,872334121559604,19633823000531668346]
  phase_lower := by decide +kernel
  phase_upper := by decide +kernel
  accepted := by decide +kernel

def leaf0120 : Leaf 80 where
  rectangle := ⟨(13/100),(53/400),(23/32),(29/40)⟩
  data := momentData0038
  roots := ![1087062711780095189854,101495283290804547626,6707559777715555542227,911753733344387,19633823023843753804]
  phase_lower := by decide +kernel
  phase_upper := by decide +kernel
  accepted := by decide +kernel

def leaf0121 : Leaf 80 where
  rectangle := ⟨(13/100),(53/400),(57/80),(23/32)⟩
  data := momentData0038
  roots := ![776585346791141148491,441729654989504621869,6707559777715555542227,911753733344387,19633823023843753804]
  phase_lower := by decide +kernel
  phase_upper := by decide +kernel
  accepted := by decide +kernel

def leaf0122 : Leaf 80 where
  rectangle := ⟨(53/400),(27/200),(113/160),(57/80)⟩
  data := momentData0039
  roots := ![1022388611715337465678,118502398650414703998,6540395595617789811649,9034141678632526939,19421383414938582967]
  phase_lower := by decide +kernel
  phase_upper := by decide +kernel
  accepted := by decide +kernel

def leaf0123 : Leaf 80 where
  rectangle := ⟨(53/400),(27/200),(7/10),(113/160)⟩
  data := momentData0039
  roots := ![901568497776279810959,496929826024530057061,6540395595617789811649,9034141678632526939,19421383414938582967]
  phase_lower := by decide +kernel
  phase_upper := by decide +kernel
  accepted := by decide +kernel

def leaf0124 : Leaf 80 where
  rectangle := ⟨(13/100),(53/400),(113/160),(57/80)⟩
  data := momentData0039
  roots := ![1011247504679129497825,116035722615419463015,6540397062938053039990,9034155708579631173,19421383436900343268]
  phase_lower := by decide +kernel
  phase_upper := by decide +kernel
  accepted := by decide +kernel

def leaf0125 : Leaf 80 where
  rectangle := ⟨(13/100),(53/400),(7/10),(113/160)⟩
  data := momentData0039
  roots := ![726821983964220541669,494362596784937005862,6540397062938053039990,9034155708579631173,19421383436900343268]
  phase_lower := by decide +kernel
  phase_upper := by decide +kernel
  accepted := by decide +kernel

def leaf0126 : Leaf 80 where
  rectangle := ⟨(1/8),(13/100),(59/80),(3/4)⟩
  data := momentData0036
  roots := ![2814056631159347109564,0,6816961498070645165295,826637528486044,19910147983281633192]
  phase_lower := by decide +kernel
  phase_upper := by decide +kernel
  accepted := by decide +kernel

def leaf0127 : Leaf 80 where
  rectangle := ⟨(1/8),(13/100),(29/40),(59/80)⟩
  data := momentData0036
  roots := ![1736802501520529405202,487053784299652587932,6816961498070645165295,826637528486044,19910147983281633192]
  phase_lower := by decide +kernel
  phase_upper := by decide +kernel
  accepted := by decide +kernel

end Erdos513.Certificates.ArithmeticA5Data
