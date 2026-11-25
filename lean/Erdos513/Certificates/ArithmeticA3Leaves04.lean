import Erdos513.Certificates.ArithmeticA3Moments02
import Erdos513.Certificates.ArithmeticA3Moments03

/- Original A3 integer rows with proposed endpoint enclosures. All proof
fields below are checked in the Lean kernel; no external computation is trusted. -/
set_option maxHeartbeats 0
set_option maxRecDepth 300000
set_option Elab.async false

namespace Erdos513.Certificates.ArithmeticA3Data
open ArithmeticA3Certificate ArithmeticRows EndpointInterval
open ArithmeticA2Certificate (MomentData)

def leaf0256 : Leaf 80 where
  rectangle := ⟨(33/200),(17/100),(21/40),(87/160)⟩
  data := momentData0090
  roots := ![126309815975608265562,40406244123816583153,39559445251117430701688,78466365755298288172455,90212853061287177689927]
  phase_lower := by decide +kernel
  phase_upper := by decide +kernel
  accepted := by decide +kernel

def leaf0257 : Leaf 80 where
  rectangle := ⟨(4/25),(33/200),(87/160),(9/16)⟩
  data := momentData0090
  roots := ![120963130266829724928,37573151425911851910,39558855892431319686125,78466303760761389575245,90212854517788955809315]
  phase_lower := by decide +kernel
  phase_upper := by decide +kernel
  accepted := by decide +kernel

def leaf0258 : Leaf 80 where
  rectangle := ⟨(4/25),(33/200),(21/40),(87/160)⟩
  data := momentData0090
  roots := ![120963130266829724928,37573151425911851910,39558855892431319686125,78466303760761389575245,90212854517788955809315]
  phase_lower := by decide +kernel
  phase_upper := by decide +kernel
  accepted := by decide +kernel

def leaf0259 : Leaf 80 where
  rectangle := ⟨(17/100),(9/50),(39/80),(21/40)⟩
  data := momentData0091
  roots := ![161219891514173330111,80715201849381050781,34181639367249444957937,89967843697198989280829,89960338893045909260740]
  phase_lower := by decide +kernel
  phase_upper := by decide +kernel
  accepted := by decide +kernel

def leaf0260 : Leaf 80 where
  rectangle := ⟨(17/100),(9/50),(9/20),(39/80)⟩
  data := momentData0091
  roots := ![161219891514173330111,80715201849381050781,34181639367249444957937,89967843697198989280829,89960338893045909260740]
  phase_lower := by decide +kernel
  phase_upper := by decide +kernel
  accepted := by decide +kernel

def leaf0261 : Leaf 80 where
  rectangle := ⟨(4/25),(17/100),(39/80),(21/40)⟩
  data := momentData0091
  roots := ![152934068631632064805,72117063929408846168,34187559508195088388977,89967470698849000637003,89960338153354725392605]
  phase_lower := by decide +kernel
  phase_upper := by decide +kernel
  accepted := by decide +kernel

def leaf0262 : Leaf 80 where
  rectangle := ⟨(4/25),(17/100),(9/20),(39/80)⟩
  data := momentData0091
  roots := ![152934068631632064805,72117063929408846168,34187559508195088388977,89967470698849000637003,89960338153354725392605]
  phase_lower := by decide +kernel
  phase_upper := by decide +kernel
  accepted := by decide +kernel

def leaf0263 : Leaf 80 where
  rectangle := ⟨(9/50),(1/5),(3/8),(9/20)⟩
  data := momentData0092
  roots := ![29617224564735704705432,157857399416677950220,31506404731079199775196,81857185589294325030108,74986970584172046949531]
  phase_lower := by decide +kernel
  phase_upper := by decide +kernel
  accepted := by decide +kernel

def leaf0264 : Leaf 80 where
  rectangle := ⟨(9/50),(1/5),(3/10),(3/8)⟩
  data := momentData0092
  roots := ![29617224564735704705432,157857399416677950220,31506404731079199775196,81857185589294325030108,74986970584172046949531]
  phase_lower := by decide +kernel
  phase_upper := by decide +kernel
  accepted := by decide +kernel

def leaf0265 : Leaf 80 where
  rectangle := ⟨(17/100),(9/50),(3/8),(9/20)⟩
  data := momentData0093
  roots := ![71285341322956654975,74035063241891116237,23611576829663797451368,99532293728183540918705,88923166575580594994220]
  phase_lower := by decide +kernel
  phase_upper := by decide +kernel
  accepted := by decide +kernel

def leaf0266 : Leaf 80 where
  rectangle := ⟨(4/25),(17/100),(33/80),(9/20)⟩
  data := momentData0093
  roots := ![67748504222835566839,65074679779243233133,23616277454833186326511,99532202443504078407953,88923170908673680929977]
  phase_lower := by decide +kernel
  phase_upper := by decide +kernel
  accepted := by decide +kernel

def leaf0267 : Leaf 80 where
  rectangle := ⟨(4/25),(17/100),(3/8),(33/80)⟩
  data := momentData0093
  roots := ![67748504222835566839,65074679779243233133,23616277454833186326511,99532202443504078407953,88923170908673680929977]
  phase_lower := by decide +kernel
  phase_upper := by decide +kernel
  accepted := by decide +kernel

def leaf0268 : Leaf 80 where
  rectangle := ⟨(4/25),(9/50),(3/10),(3/8)⟩
  data := momentData0092
  roots := ![29738772268107874518754,126590249330486385587,31512280072734158424826,81857499473183475719238,74986975984752176661446]
  phase_lower := by decide +kernel
  phase_upper := by decide +kernel
  accepted := by decide +kernel

def leaf0269 : Leaf 80 where
  rectangle := ⟨(9/50),(1/5),(3/20),(3/10)⟩
  data := momentData0094
  roots := ![177261560135767520498523,73538740166733875011,25809634545879073611694,27399442456585956695693,13019796345803581497512]
  phase_lower := by decide +kernel
  phase_upper := by decide +kernel
  accepted := by decide +kernel

def leaf0270 : Leaf 80 where
  rectangle := ⟨(4/25),(9/50),(9/40),(3/10)⟩
  data := momentData0094
  roots := ![177062474236889672814742,57698369203303552386,25798207907565644731574,27400099619293401994904,13019742194247321118053]
  phase_lower := by decide +kernel
  phase_upper := by decide +kernel
  accepted := by decide +kernel

def leaf0271 : Leaf 80 where
  rectangle := ⟨(4/25),(9/50),(3/20),(9/40)⟩
  data := momentData0094
  roots := ![177062474236889672814742,57698369203303552386,25798207907565644731574,27400099619293401994904,13019742194247321118053]
  phase_lower := by decide +kernel
  phase_upper := by decide +kernel
  accepted := by decide +kernel

def leaf0272 : Leaf 80 where
  rectangle := ⟨(4/25),(1/5),0,(3/20)⟩
  data := momentData0094
  roots := ![177619586648793924076763,73547483529989419808,25810918688287059005319,27400259462102904862126,13019812541929593634428]
  phase_lower := by decide +kernel
  phase_upper := by decide +kernel
  accepted := by decide +kernel

def leaf0273 : Leaf 80 where
  rectangle := ⟨(19/80),(6/25),(189/320),(3/5)⟩
  data := momentData0099
  roots := ![46900036207959327722,36782909896759753914,49172763871781516595189,91642144254003230524222,85589568486715533007523]
  phase_lower := by decide +kernel
  phase_upper := by decide +kernel
  accepted := by decide +kernel

def leaf0274 : Leaf 80 where
  rectangle := ⟨(19/80),(6/25),(93/160),(189/320)⟩
  data := momentData0099
  roots := ![46900036207959327722,36782909896759753914,49172763871781516595189,91642144254003230524222,85589568486715533007523]
  phase_lower := by decide +kernel
  phase_upper := by decide +kernel
  accepted := by decide +kernel

def leaf0275 : Leaf 80 where
  rectangle := ⟨(47/200),(19/80),(189/320),(3/5)⟩
  data := momentData0099
  roots := ![46502775969653781966,35951770762790629237,49177321477543045530686,91641808280011592194196,85589567604643327343237]
  phase_lower := by decide +kernel
  phase_upper := by decide +kernel
  accepted := by decide +kernel

def leaf0276 : Leaf 80 where
  rectangle := ⟨(47/200),(19/80),(93/160),(189/320)⟩
  data := momentData0099
  roots := ![46502775969653781966,35951770762790629237,49177321477543045530686,91641808280011592194196,85589567604643327343237]
  phase_lower := by decide +kernel
  phase_upper := by decide +kernel
  accepted := by decide +kernel

def leaf0277 : Leaf 80 where
  rectangle := ⟨(47/200),(6/25),(9/16),(93/160)⟩
  data := momentData0098
  roots := ![97449307406091996330,73514386031263585229,55253831448144254464427,86651468074967635768221,84446029655032101829199]
  phase_lower := by decide +kernel
  phase_upper := by decide +kernel
  accepted := by decide +kernel

def leaf0278 : Leaf 80 where
  rectangle := ⟨(93/400),(47/200),(189/320),(3/5)⟩
  data := momentData0100
  roots := ![49791852220593896778,35636986403352879802,50329678602059146211554,92246159897737253195481,85509934570154212086939]
  phase_lower := by decide +kernel
  phase_upper := by decide +kernel
  accepted := by decide +kernel

def leaf0279 : Leaf 80 where
  rectangle := ⟨(93/400),(47/200),(93/160),(189/320)⟩
  data := momentData0100
  roots := ![49791852220593896778,35636986403352879802,50329678602059146211554,92246159897737253195481,85509934570154212086939]
  phase_lower := by decide +kernel
  phase_upper := by decide +kernel
  accepted := by decide +kernel

def leaf0280 : Leaf 80 where
  rectangle := ⟨(23/100),(93/400),(189/320),(3/5)⟩
  data := momentData0100
  roots := ![50079240099698716952,34850321459433676256,50333930273872356661678,92245858523278022317045,85509933340282432398435]
  phase_lower := by decide +kernel
  phase_upper := by decide +kernel
  accepted := by decide +kernel

def leaf0281 : Leaf 80 where
  rectangle := ⟨(23/100),(93/400),(93/160),(189/320)⟩
  data := momentData0100
  roots := ![50079240099698716952,34850321459433676256,50333930273872356661678,92245858523278022317045,85509933340282432398435]
  phase_lower := by decide +kernel
  phase_upper := by decide +kernel
  accepted := by decide +kernel

def leaf0282 : Leaf 80 where
  rectangle := ⟨(23/100),(47/200),(9/16),(93/160)⟩
  data := momentData0099
  roots := ![137204063668574707866,105655123504754509779,49186010795798695505788,91641486175519481018899,85589567205203337870832]
  phase_lower := by decide +kernel
  phase_upper := by decide +kernel
  accepted := by decide +kernel

def leaf0283 : Leaf 80 where
  rectangle := ⟨(23/100),(6/25),(21/40),(9/16)⟩
  data := momentData0097
  roots := ![186844931036627679460,143471884574880826972,52462180273441804375842,85057458492140442937340,85448215613603916309932]
  phase_lower := by decide +kernel
  phase_upper := by decide +kernel
  accepted := by decide +kernel

def leaf0284 : Leaf 80 where
  rectangle := ⟨(91/400),(23/100),(189/320),(3/5)⟩
  data := momentData0102
  roots := ![51624664084586698953,34154204858497420954,43471385658611761213585,91942787548742753534747,88048627414054485943276]
  phase_lower := by decide +kernel
  phase_upper := by decide +kernel
  accepted := by decide +kernel

def leaf0285 : Leaf 80 where
  rectangle := ⟨(91/400),(23/100),(93/160),(189/320)⟩
  data := momentData0102
  roots := ![51624664084586698953,34154204858497420954,43471385658611761213585,91942787548742753534747,88048627414054485943276]
  phase_lower := by decide +kernel
  phase_upper := by decide +kernel
  accepted := by decide +kernel

def leaf0286 : Leaf 80 where
  rectangle := ⟨(9/40),(91/400),(189/320),(3/5)⟩
  data := momentData0102
  roots := ![52009704716382035284,34002668124681781467,43474783401933533949897,91942533439309591369338,88048626209270730314916]
  phase_lower := by decide +kernel
  phase_upper := by decide +kernel
  accepted := by decide +kernel

def leaf0287 : Leaf 80 where
  rectangle := ⟨(9/40),(91/400),(93/160),(189/320)⟩
  data := momentData0102
  roots := ![52009704716382035284,34002668124681781467,43474783401933533949897,91942533439309591369338,88048626209270730314916]
  phase_lower := by decide +kernel
  phase_upper := by decide +kernel
  accepted := by decide +kernel

def leaf0288 : Leaf 80 where
  rectangle := ⟨(9/40),(23/100),(9/16),(93/160)⟩
  data := momentData0101
  roots := ![102609012352498636594,68258130771838627074,47683843888180739172217,90285965382878358494448,86764705973071534226796]
  phase_lower := by decide +kernel
  phase_upper := by decide +kernel
  accepted := by decide +kernel

def leaf0289 : Leaf 80 where
  rectangle := ⟨(89/400),(9/40),(189/320),(3/5)⟩
  data := momentData0103
  roots := ![61796243751892644800,33781215145073939082,48932480743954145321445,81347027095686413838056,87787560646416903017240]
  phase_lower := by decide +kernel
  phase_upper := by decide +kernel
  accepted := by decide +kernel

def leaf0290 : Leaf 80 where
  rectangle := ⟨(89/400),(9/40),(93/160),(189/320)⟩
  data := momentData0103
  roots := ![61796243751892644800,33781215145073939082,48932480743954145321445,81347027095686413838056,87787560646416903017240]
  phase_lower := by decide +kernel
  phase_upper := by decide +kernel
  accepted := by decide +kernel

def leaf0291 : Leaf 80 where
  rectangle := ⟨(11/50),(89/400),(189/320),(3/5)⟩
  data := momentData0103
  roots := ![61784855035726293606,33715554121145012961,48934786797578964600200,81346829338208411460997,87787560033906571772155]
  phase_lower := by decide +kernel
  phase_upper := by decide +kernel
  accepted := by decide +kernel

def leaf0292 : Leaf 80 where
  rectangle := ⟨(11/50),(89/400),(93/160),(189/320)⟩
  data := momentData0103
  roots := ![61784855035726293606,33715554121145012961,48934786797578964600200,81346829338208411460997,87787560033906571772155]
  phase_lower := by decide +kernel
  phase_upper := by decide +kernel
  accepted := by decide +kernel

def leaf0293 : Leaf 80 where
  rectangle := ⟨(11/50),(9/40),(9/16),(93/160)⟩
  data := momentData0102
  roots := ![152544559476599807877,99191134460949548543,43481515766502000689094,91942290269289406732334,88048625085186034240650]
  phase_lower := by decide +kernel
  phase_upper := by decide +kernel
  accepted := by decide +kernel

def leaf0294 : Leaf 80 where
  rectangle := ⟨(9/40),(23/100),(21/40),(9/16)⟩
  data := momentData0104
  roots := ![67087303438978677155,64077481344722904892,41422011301158036402546,98866609456286749411155,85665589593119888410315]
  phase_lower := by decide +kernel
  phase_upper := by decide +kernel
  accepted := by decide +kernel

def leaf0295 : Leaf 80 where
  rectangle := ⟨(11/50),(9/40),(21/40),(9/16)⟩
  data := momentData0104
  roots := ![64971999307290319480,61336257560044851260,41429825418678271408263,98866081558627799183238,85665594771230012865366]
  phase_lower := by decide +kernel
  phase_upper := by decide +kernel
  accepted := by decide +kernel

def leaf0296 : Leaf 80 where
  rectangle := ⟨(23/100),(6/25),(39/80),(21/40)⟩
  data := momentData0096
  roots := ![245418051129800101498,259301396879953047393,47532932933659464694246,93435777347649942503695,84789161743494383133139]
  phase_lower := by decide +kernel
  phase_upper := by decide +kernel
  accepted := by decide +kernel

def leaf0297 : Leaf 80 where
  rectangle := ⟨(23/100),(6/25),(9/20),(39/80)⟩
  data := momentData0096
  roots := ![245418051129800101498,259301396879953047393,47532932933659464694246,93435777347649942503695,84789161743494383133139]
  phase_lower := by decide +kernel
  phase_upper := by decide +kernel
  accepted := by decide +kernel

def leaf0298 : Leaf 80 where
  rectangle := ⟨(11/50),(23/100),(39/80),(21/40)⟩
  data := momentData0096
  roots := ![121422334110599000289,123653017141521010858,47548551991202810626062,93434724998335326240236,84789177525477808606025]
  phase_lower := by decide +kernel
  phase_upper := by decide +kernel
  accepted := by decide +kernel

def leaf0299 : Leaf 80 where
  rectangle := ⟨(11/50),(23/100),(9/20),(39/80)⟩
  data := momentData0096
  roots := ![121422334110599000289,123653017141521010858,47548551991202810626062,93434724998335326240236,84789177525477808606025]
  phase_lower := by decide +kernel
  phase_upper := by decide +kernel
  accepted := by decide +kernel

def leaf0300 : Leaf 80 where
  rectangle := ⟨(87/400),(11/50),(189/320),(3/5)⟩
  data := momentData0107
  roots := ![64874180594226972534,32365436093624763300,52600539058920097478849,81789385324386579121457,87253435005587767231509]
  phase_lower := by decide +kernel
  phase_upper := by decide +kernel
  accepted := by decide +kernel

def leaf0301 : Leaf 80 where
  rectangle := ⟨(87/400),(11/50),(93/160),(189/320)⟩
  data := momentData0107
  roots := ![64874180594226972534,32365436093624763300,52600539058920097478849,81789385324386579121457,87253435005587767231509]
  phase_lower := by decide +kernel
  phase_upper := by decide +kernel
  accepted := by decide +kernel

def leaf0302 : Leaf 80 where
  rectangle := ⟨(43/200),(87/400),(189/320),(3/5)⟩
  data := momentData0107
  roots := ![66518542633005090182,33015411775262041688,52602616081196691920998,81789225379018227574277,87253434801375943611453]
  phase_lower := by decide +kernel
  phase_upper := by decide +kernel
  accepted := by decide +kernel

def leaf0303 : Leaf 80 where
  rectangle := ⟨(43/200),(87/400),(93/160),(189/320)⟩
  data := momentData0107
  roots := ![66518542633005090182,33015411775262041688,52602616081196691920998,81789225379018227574277,87253434801375943611453]
  phase_lower := by decide +kernel
  phase_upper := by decide +kernel
  accepted := by decide +kernel

def leaf0304 : Leaf 80 where
  rectangle := ⟨(43/200),(11/50),(9/16),(93/160)⟩
  data := momentData0106
  roots := ![124361772555565110517,64393813450246767744,49319552673318766708635,80969768841629233977751,87743406788032119907341]
  phase_lower := by decide +kernel
  phase_upper := by decide +kernel
  accepted := by decide +kernel

def leaf0305 : Leaf 80 where
  rectangle := ⟨(17/80),(43/200),(189/320),(3/5)⟩
  data := momentData0108
  roots := ![61263247082768975991,30910768790921350376,41027541451703555510775,87981066667667635181104,90023050452606973473038]
  phase_lower := by decide +kernel
  phase_upper := by decide +kernel
  accepted := by decide +kernel

def leaf0306 : Leaf 80 where
  rectangle := ⟨(17/80),(43/200),(93/160),(189/320)⟩
  data := momentData0108
  roots := ![61263247082768975991,30910768790921350376,41027541451703555510775,87981066667667635181104,90023050452606973473038]
  phase_lower := by decide +kernel
  phase_upper := by decide +kernel
  accepted := by decide +kernel

def leaf0307 : Leaf 80 where
  rectangle := ⟨(21/100),(17/80),(189/320),(3/5)⟩
  data := momentData0108
  roots := ![61558997270564195631,30615362248782406182,41029103366838515024729,87980925994321152493037,90023050733957653977418]
  phase_lower := by decide +kernel
  phase_upper := by decide +kernel
  accepted := by decide +kernel

def leaf0308 : Leaf 80 where
  rectangle := ⟨(21/100),(17/80),(93/160),(189/320)⟩
  data := momentData0108
  roots := ![61558997270564195631,30615362248782406182,41029103366838515024729,87980925994321152493037,90023050733957653977418]
  phase_lower := by decide +kernel
  phase_upper := by decide +kernel
  accepted := by decide +kernel

def leaf0309 : Leaf 80 where
  rectangle := ⟨(21/100),(43/200),(9/16),(93/160)⟩
  data := momentData0106
  roots := ![122363879174733516470,62328879589543838062,49323477175013140432398,80969423426259987315129,87743405855537651280550]
  phase_lower := by decide +kernel
  phase_upper := by decide +kernel
  accepted := by decide +kernel

def leaf0310 : Leaf 80 where
  rectangle := ⟨(43/200),(11/50),(87/160),(9/16)⟩
  data := momentData0109
  roots := ![91362217437432904944,62338514605140987737,51900090549350205744484,84733877575123858301317,85798228301280065952149]
  phase_lower := by decide +kernel
  phase_upper := by decide +kernel
  accepted := by decide +kernel

def leaf0311 : Leaf 80 where
  rectangle := ⟨(43/200),(11/50),(21/40),(87/160)⟩
  data := momentData0109
  roots := ![91362217437432904944,62338514605140987737,51900090549350205744484,84733877575123858301317,85798228301280065952149]
  phase_lower := by decide +kernel
  phase_upper := by decide +kernel
  accepted := by decide +kernel

def leaf0312 : Leaf 80 where
  rectangle := ⟨(21/100),(43/200),(87/160),(9/16)⟩
  data := momentData0109
  roots := ![89183005835159492774,58618597393948145623,51906908502221451896597,84733420476577906976606,85798227258455074098596]
  phase_lower := by decide +kernel
  phase_upper := by decide +kernel
  accepted := by decide +kernel

def leaf0313 : Leaf 80 where
  rectangle := ⟨(21/100),(43/200),(21/40),(87/160)⟩
  data := momentData0109
  roots := ![89183005835159492774,58618597393948145623,51906908502221451896597,84733420476577906976606,85798227258455074098596]
  phase_lower := by decide +kernel
  phase_upper := by decide +kernel
  accepted := by decide +kernel

def leaf0314 : Leaf 80 where
  rectangle := ⟨(83/400),(21/100),(189/320),(3/5)⟩
  data := momentData0111
  roots := ![67665131554737633516,30244041282903461328,45639001490909690375367,83749231811766888954495,89350829012849604223911]
  phase_lower := by decide +kernel
  phase_upper := by decide +kernel
  accepted := by decide +kernel

def leaf0315 : Leaf 80 where
  rectangle := ⟨(83/400),(21/100),(93/160),(189/320)⟩
  data := momentData0111
  roots := ![67665131554737633516,30244041282903461328,45639001490909690375367,83749231811766888954495,89350829012849604223911]
  phase_lower := by decide +kernel
  phase_upper := by decide +kernel
  accepted := by decide +kernel

def leaf0316 : Leaf 80 where
  rectangle := ⟨(41/200),(83/400),(189/320),(3/5)⟩
  data := momentData0111
  roots := ![67962896739439355923,29940389946829206715,45640040649058937363411,83749126450642296434017,89350829737340227458587]
  phase_lower := by decide +kernel
  phase_upper := by decide +kernel
  accepted := by decide +kernel

def leaf0317 : Leaf 80 where
  rectangle := ⟨(41/200),(83/400),(93/160),(189/320)⟩
  data := momentData0111
  roots := ![67962896739439355923,29940389946829206715,45640040649058937363411,83749126450642296434017,89350829737340227458587]
  phase_lower := by decide +kernel
  phase_upper := by decide +kernel
  accepted := by decide +kernel

def leaf0318 : Leaf 80 where
  rectangle := ⟨(41/200),(21/100),(9/16),(93/160)⟩
  data := momentData0110
  roots := ![129166405175970249749,59183604457323720749,51170123035167750529182,81797153189309410225552,88324542739979637480794]
  phase_lower := by decide +kernel
  phase_upper := by decide +kernel
  accepted := by decide +kernel

def leaf0319 : Leaf 80 where
  rectangle := ⟨(81/400),(41/200),(189/320),(3/5)⟩
  data := momentData0112
  roots := ![75882626243253721521,29750223148829587653,49680870608807163516181,76111021776983489778317,88200985078548280639041]
  phase_lower := by decide +kernel
  phase_upper := by decide +kernel
  accepted := by decide +kernel

end Erdos513.Certificates.ArithmeticA3Data
