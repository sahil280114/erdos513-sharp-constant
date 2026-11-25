import Erdos513.Certificates.ArithmeticA3Moments02
import Erdos513.Certificates.ArithmeticA3Moments03
import Erdos513.Certificates.ArithmeticA3Moments04

/- Original A3 integer rows with proposed endpoint enclosures. All proof
fields below are checked in the Lean kernel; no external computation is trusted. -/
set_option maxHeartbeats 0
set_option maxRecDepth 300000
set_option Elab.async false

namespace Erdos513.Certificates.ArithmeticA3Data
open ArithmeticA3Certificate ArithmeticRows EndpointInterval
open ArithmeticA2Certificate (MomentData)

def leaf0320 : Leaf 80 where
  rectangle := ⟨(81/400),(41/200),(93/160),(189/320)⟩
  data := momentData0112
  roots := ![75882626243253721521,29750223148829587653,49680870608807163516181,76111021776983489778317,88200985078548280639041]
  phase_lower := by decide +kernel
  phase_upper := by decide +kernel
  accepted := by decide +kernel

def leaf0321 : Leaf 80 where
  rectangle := ⟨(1/5),(81/400),(189/320),(3/5)⟩
  data := momentData0112
  roots := ![74843337712916378377,29040839176091402210,49680861738862298998311,76110969498011449368427,88200987267500250182481]
  phase_lower := by decide +kernel
  phase_upper := by decide +kernel
  accepted := by decide +kernel

def leaf0322 : Leaf 80 where
  rectangle := ⟨(1/5),(81/400),(93/160),(189/320)⟩
  data := momentData0112
  roots := ![74843337712916378377,29040839176091402210,49680861738862298998311,76110969498011449368427,88200987267500250182481]
  phase_lower := by decide +kernel
  phase_upper := by decide +kernel
  accepted := by decide +kernel

def leaf0323 : Leaf 80 where
  rectangle := ⟨(1/5),(41/200),(9/16),(93/160)⟩
  data := momentData0111
  roots := ![199518164829595469013,87252273369828259601,45642979324072053042588,83749026049821676900230,89350831060351102528245]
  phase_lower := by decide +kernel
  phase_upper := by decide +kernel
  accepted := by decide +kernel

def leaf0324 : Leaf 80 where
  rectangle := ⟨(41/200),(21/100),(87/160),(9/16)⟩
  data := momentData0113
  roots := ![90333477813976355795,56394027281737598237,42215849981693604949318,90349329483583103273424,88164204747601801478942]
  phase_lower := by decide +kernel
  phase_upper := by decide +kernel
  accepted := by decide +kernel

def leaf0325 : Leaf 80 where
  rectangle := ⟨(41/200),(21/100),(21/40),(87/160)⟩
  data := momentData0113
  roots := ![90333477813976355795,56394027281737598237,42215849981693604949318,90349329483583103273424,88164204747601801478942]
  phase_lower := by decide +kernel
  phase_upper := by decide +kernel
  accepted := by decide +kernel

def leaf0326 : Leaf 80 where
  rectangle := ⟨(1/5),(41/200),(87/160),(9/16)⟩
  data := momentData0113
  roots := ![88566114528925352271,53672917944464965642,42221464222037980218332,90348951665915299399891,88164203780223680042720]
  phase_lower := by decide +kernel
  phase_upper := by decide +kernel
  accepted := by decide +kernel

def leaf0327 : Leaf 80 where
  rectangle := ⟨(1/5),(41/200),(21/40),(87/160)⟩
  data := momentData0113
  roots := ![88566114528925352271,53672917944464965642,42221464222037980218332,90348951665915299399891,88164203780223680042720]
  phase_lower := by decide +kernel
  phase_upper := by decide +kernel
  accepted := by decide +kernel

def leaf0328 : Leaf 80 where
  rectangle := ⟨(21/100),(11/50),(39/80),(21/40)⟩
  data := momentData0114
  roots := ![107649460154181911688,113092362488914676067,41198017945214708864540,92182938968535793607656,86466026469384501348563]
  phase_lower := by decide +kernel
  phase_upper := by decide +kernel
  accepted := by decide +kernel

def leaf0329 : Leaf 80 where
  rectangle := ⟨(21/100),(11/50),(9/20),(39/80)⟩
  data := momentData0114
  roots := ![107649460154181911688,113092362488914676067,41198017945214708864540,92182938968535793607656,86466026469384501348563]
  phase_lower := by decide +kernel
  phase_upper := by decide +kernel
  accepted := by decide +kernel

def leaf0330 : Leaf 80 where
  rectangle := ⟨(1/5),(21/100),(39/80),(21/40)⟩
  data := momentData0114
  roots := ![101995354763748083431,103433866542317239204,41209931476760568820841,92182276488375295510728,86466037159507999249338]
  phase_lower := by decide +kernel
  phase_upper := by decide +kernel
  accepted := by decide +kernel

def leaf0331 : Leaf 80 where
  rectangle := ⟨(1/5),(21/100),(9/20),(39/80)⟩
  data := momentData0114
  roots := ![101995354763748083431,103433866542317239204,41209931476760568820841,92182276488375295510728,86466037159507999249338]
  phase_lower := by decide +kernel
  phase_upper := by decide +kernel
  accepted := by decide +kernel

def leaf0332 : Leaf 80 where
  rectangle := ⟨(11/50),(6/25),(3/8),(9/20)⟩
  data := momentData0115
  roots := ![161810995267065738640095,108973328528273295146,30789609735218366234693,20796941012741906633345,17085468799615484633975]
  phase_lower := by decide +kernel
  phase_upper := by decide +kernel
  accepted := by decide +kernel

def leaf0333 : Leaf 80 where
  rectangle := ⟨(11/50),(6/25),(3/10),(3/8)⟩
  data := momentData0115
  roots := ![161810995267065738640095,108973328528273295146,30789609735218366234693,20796941012741906633345,17085468799615484633975]
  phase_lower := by decide +kernel
  phase_upper := by decide +kernel
  accepted := by decide +kernel

def leaf0334 : Leaf 80 where
  rectangle := ⟨(1/5),(11/50),(3/8),(9/20)⟩
  data := momentData0114
  roots := ![110047099271766406398,113092362488914676067,41209932184641631313580,92182939036551081271413,86466037160196023674400]
  phase_lower := by decide +kernel
  phase_upper := by decide +kernel
  accepted := by decide +kernel

def leaf0335 : Leaf 80 where
  rectangle := ⟨(1/5),(11/50),(3/10),(3/8)⟩
  data := momentData0115
  roots := ![161350920984544570078195,90792336812307631418,30798930137340584461642,20798956789477733589775,17085503297914798152742]
  phase_lower := by decide +kernel
  phase_upper := by decide +kernel
  accepted := by decide +kernel

def leaf0336 : Leaf 80 where
  rectangle := ⟨(1/5),(6/25),(3/20),(3/10)⟩
  data := momentData0095
  roots := ![196348132333327824535652,72841117947684539200,18101485285690224815682,17895093791007404658242,6319025680248153668974]
  phase_lower := by decide +kernel
  phase_upper := by decide +kernel
  accepted := by decide +kernel

def leaf0337 : Leaf 80 where
  rectangle := ⟨(1/5),(6/25),0,(3/20)⟩
  data := momentData0095
  roots := ![196348132333327824535652,72841117947684539200,18101485285690224815682,17895093791007404658242,6319025680248153668974]
  phase_lower := by decide +kernel
  phase_upper := by decide +kernel
  accepted := by decide +kernel

def leaf0338 : Leaf 80 where
  rectangle := ⟨(11/40),(7/25),(93/160),(3/5)⟩
  data := momentData0119
  roots := ![61321932662194088757,84044542210155474563,36032959382088748856269,37994655696652839398699,39313076919773031719925]
  phase_lower := by decide +kernel
  phase_upper := by decide +kernel
  accepted := by decide +kernel

def leaf0339 : Leaf 80 where
  rectangle := ⟨(11/40),(7/25),(9/16),(93/160)⟩
  data := momentData0119
  roots := ![61321932662194088757,84044542210155474563,36032959382088748856269,37994655696652839398699,39313076919773031719925]
  phase_lower := by decide +kernel
  phase_upper := by decide +kernel
  accepted := by decide +kernel

def leaf0340 : Leaf 80 where
  rectangle := ⟨(27/100),(11/40),(93/160),(3/5)⟩
  data := momentData0119
  roots := ![61266920203486500042,80682754831168507589,36044171006701402819798,37994161377457080431641,39313075866339273352044]
  phase_lower := by decide +kernel
  phase_upper := by decide +kernel
  accepted := by decide +kernel

def leaf0341 : Leaf 80 where
  rectangle := ⟨(27/100),(11/40),(9/16),(93/160)⟩
  data := momentData0119
  roots := ![61266920203486500042,80682754831168507589,36044171006701402819798,37994161377457080431641,39313075866339273352044]
  phase_lower := by decide +kernel
  phase_upper := by decide +kernel
  accepted := by decide +kernel

def leaf0342 : Leaf 80 where
  rectangle := ⟨(27/100),(7/25),(21/40),(9/16)⟩
  data := momentData0118
  roots := ![130158647284912093887,159372299689472633212,28270128300751783806898,47740549150878223356891,38681326887365433302671]
  phase_lower := by decide +kernel
  phase_upper := by decide +kernel
  accepted := by decide +kernel

def leaf0343 : Leaf 80 where
  rectangle := ⟨(53/200),(27/100),(93/160),(3/5)⟩
  data := momentData0120
  roots := ![51243014615527174049,81507066912762744751,40454470988411316969128,63947258658823088067284,41582069093868222727878]
  phase_lower := by decide +kernel
  phase_upper := by decide +kernel
  accepted := by decide +kernel

def leaf0344 : Leaf 80 where
  rectangle := ⟨(53/200),(27/100),(9/16),(93/160)⟩
  data := momentData0120
  roots := ![51243014615527174049,81507066912762744751,40454470988411316969128,63947258658823088067284,41582069093868222727878]
  phase_lower := by decide +kernel
  phase_upper := by decide +kernel
  accepted := by decide +kernel

def leaf0345 : Leaf 80 where
  rectangle := ⟨(13/50),(53/200),(93/160),(3/5)⟩
  data := momentData0120
  roots := ![51536938483115256751,78242222317891705647,40465958061830234787081,63946408317414421092289,41582087871977633385577]
  phase_lower := by decide +kernel
  phase_upper := by decide +kernel
  accepted := by decide +kernel

def leaf0346 : Leaf 80 where
  rectangle := ⟨(13/50),(53/200),(9/16),(93/160)⟩
  data := momentData0120
  roots := ![51536938483115256751,78242222317891705647,40465958061830234787081,63946408317414421092289,41582087871977633385577]
  phase_lower := by decide +kernel
  phase_upper := by decide +kernel
  accepted := by decide +kernel

def leaf0347 : Leaf 80 where
  rectangle := ⟨(13/50),(27/100),(21/40),(9/16)⟩
  data := momentData0119
  roots := ![179301625224999662593,233620724668182876868,36066248428456766664702,37993701778085644405947,39313096902537040681429]
  phase_lower := by decide +kernel
  phase_upper := by decide +kernel
  accepted := by decide +kernel

def leaf0348 : Leaf 80 where
  rectangle := ⟨(13/50),(7/25),(9/20),(21/40)⟩
  data := momentData0117
  roots := ![71557910935718802755509,274517606188138434532,55450697832096897481702,55092868429095188837865,48980775811802709250629]
  phase_lower := by decide +kernel
  phase_upper := by decide +kernel
  accepted := by decide +kernel

def leaf0349 : Leaf 80 where
  rectangle := ⟨(51/200),(13/50),(93/160),(3/5)⟩
  data := momentData0122
  roots := ![71175211772780973189,80380103642549679529,52690729869900210642530,93670893538836694442440,76260207245290738648731]
  phase_lower := by decide +kernel
  phase_upper := by decide +kernel
  accepted := by decide +kernel

def leaf0350 : Leaf 80 where
  rectangle := ⟨(51/200),(13/50),(9/16),(93/160)⟩
  data := momentData0122
  roots := ![71175211772780973189,80380103642549679529,52690729869900210642530,93670893538836694442440,76260207245290738648731]
  phase_lower := by decide +kernel
  phase_upper := by decide +kernel
  accepted := by decide +kernel

def leaf0351 : Leaf 80 where
  rectangle := ⟨(1/4),(51/200),(93/160),(3/5)⟩
  data := momentData0122
  roots := ![68442972367414728705,78243241942905663814,52701523156470428981001,93670061100669547550584,76260220775333150754551]
  phase_lower := by decide +kernel
  phase_upper := by decide +kernel
  accepted := by decide +kernel

def leaf0352 : Leaf 80 where
  rectangle := ⟨(1/4),(51/200),(9/16),(93/160)⟩
  data := momentData0122
  roots := ![68442972367414728705,78243241942905663814,52701523156470428981001,93670061100669547550584,76260220775333150754551]
  phase_lower := by decide +kernel
  phase_upper := by decide +kernel
  accepted := by decide +kernel

def leaf0353 : Leaf 80 where
  rectangle := ⟨(1/4),(13/50),(21/40),(9/16)⟩
  data := momentData0121
  roots := ![125638486707946484255,156485498375118227084,51277206499013316255922,94524960253631642303999,82372405167179500813635]
  phase_lower := by decide +kernel
  phase_upper := by decide +kernel
  accepted := by decide +kernel

def leaf0354 : Leaf 80 where
  rectangle := ⟨(99/400),(1/4),(93/160),(3/5)⟩
  data := momentData0124
  roots := ![47469273181069361710,40263138427994085930,55662247032628928279356,86208697533427687916703,84000769452991189933761]
  phase_lower := by decide +kernel
  phase_upper := by decide +kernel
  accepted := by decide +kernel

def leaf0355 : Leaf 80 where
  rectangle := ⟨(49/200),(99/400),(93/160),(3/5)⟩
  data := momentData0124
  roots := ![46883881932975872631,38733472841856477949,55667623345090824620055,86208296746424880796363,84000769069780876772761]
  phase_lower := by decide +kernel
  phase_upper := by decide +kernel
  accepted := by decide +kernel

def leaf0356 : Leaf 80 where
  rectangle := ⟨(49/200),(1/4),(9/16),(93/160)⟩
  data := momentData0123
  roots := ![72440243805936873428,75395958421524244470,47568689585787961431026,99322347108372338212391,83465820188415022039722]
  phase_lower := by decide +kernel
  phase_upper := by decide +kernel
  accepted := by decide +kernel

def leaf0357 : Leaf 80 where
  rectangle := ⟨(97/400),(49/200),(189/320),(3/5)⟩
  data := momentData0125
  roots := ![49240486773015827641,39027188316048069930,55796912408907679099639,87235901615168259304320,84090089264759499158177]
  phase_lower := by decide +kernel
  phase_upper := by decide +kernel
  accepted := by decide +kernel

def leaf0358 : Leaf 80 where
  rectangle := ⟨(97/400),(49/200),(93/160),(189/320)⟩
  data := momentData0125
  roots := ![49240486773015827641,39027188316048069930,55796912408907679099639,87235901615168259304320,84090089264759499158177]
  phase_lower := by decide +kernel
  phase_upper := by decide +kernel
  accepted := by decide +kernel

def leaf0359 : Leaf 80 where
  rectangle := ⟨(6/25),(97/400),(189/320),(3/5)⟩
  data := momentData0125
  roots := ![49094501787521443409,37349555174527525149,55801940631907298081048,87235535459519942427130,84090088280905603313950]
  phase_lower := by decide +kernel
  phase_upper := by decide +kernel
  accepted := by decide +kernel

def leaf0360 : Leaf 80 where
  rectangle := ⟨(6/25),(97/400),(93/160),(189/320)⟩
  data := momentData0125
  roots := ![49094501787521443409,37349555174527525149,55801940631907298081048,87235535459519942427130,84090088280905603313950]
  phase_lower := by decide +kernel
  phase_upper := by decide +kernel
  accepted := by decide +kernel

def leaf0361 : Leaf 80 where
  rectangle := ⟨(6/25),(49/200),(9/16),(93/160)⟩
  data := momentData0124
  roots := ![138676969416366908682,114569798380459841400,55677893581191418514956,86207911848508182945272,84000769476332973533302]
  phase_lower := by decide +kernel
  phase_upper := by decide +kernel
  accepted := by decide +kernel

def leaf0362 : Leaf 80 where
  rectangle := ⟨(6/25),(1/4),(21/40),(9/16)⟩
  data := momentData0121
  roots := ![118669997068933356242,145863141233744420205,51296919527253980044265,94523426302390450913897,82372433419217856098849]
  phase_lower := by decide +kernel
  phase_upper := by decide +kernel
  accepted := by decide +kernel

def leaf0363 : Leaf 80 where
  rectangle := ⟨(1/4),(13/50),(39/80),(21/40)⟩
  data := momentData0126
  roots := ![133017161036780947496045,92824623619375197018,48129269236342295828297,26939065463480443153492,23410702666066072645261]
  phase_lower := by decide +kernel
  phase_upper := by decide +kernel
  accepted := by decide +kernel

def leaf0364 : Leaf 80 where
  rectangle := ⟨(1/4),(13/50),(9/20),(39/80)⟩
  data := momentData0126
  roots := ![133017161036780947496045,92824623619375197018,48129269236342295828297,26939065463480443153492,23410702666066072645261]
  phase_lower := by decide +kernel
  phase_upper := by decide +kernel
  accepted := by decide +kernel

def leaf0365 : Leaf 80 where
  rectangle := ⟨(6/25),(1/4),(39/80),(21/40)⟩
  data := momentData0126
  roots := ![133154883294972435005736,85799542723504353384,48142524687026907351891,26938871054482744762913,23410829812047453759207]
  phase_lower := by decide +kernel
  phase_upper := by decide +kernel
  accepted := by decide +kernel

def leaf0366 : Leaf 80 where
  rectangle := ⟨(6/25),(1/4),(9/20),(39/80)⟩
  data := momentData0126
  roots := ![133154883294972435005736,85799542723504353384,48142524687026907351891,26938871054482744762913,23410829812047453759207]
  phase_lower := by decide +kernel
  phase_upper := by decide +kernel
  accepted := by decide +kernel

def leaf0367 : Leaf 80 where
  rectangle := ⟨(13/50),(7/25),(3/8),(9/20)⟩
  data := momentData0127
  roots := ![198513745844736258535895,83941486551049015406,20130469585914631622892,15383465307495442858582,2642121072845128614289]
  phase_lower := by decide +kernel
  phase_upper := by decide +kernel
  accepted := by decide +kernel

def leaf0368 : Leaf 80 where
  rectangle := ⟨(13/50),(7/25),(3/10),(3/8)⟩
  data := momentData0127
  roots := ![198513745844736258535895,83941486551049015406,20130469585914631622892,15383465307495442858582,2642121072845128614289]
  phase_lower := by decide +kernel
  phase_upper := by decide +kernel
  accepted := by decide +kernel

def leaf0369 : Leaf 80 where
  rectangle := ⟨(6/25),(13/50),(3/8),(9/20)⟩
  data := momentData0127
  roots := ![197745819171845744961004,71960743570919863134,20134302197218050102678,15387552533507966264392,2642268640703493558321]
  phase_lower := by decide +kernel
  phase_upper := by decide +kernel
  accepted := by decide +kernel

def leaf0370 : Leaf 80 where
  rectangle := ⟨(6/25),(13/50),(3/10),(3/8)⟩
  data := momentData0127
  roots := ![197745819171845744961004,71960743570919863134,20134302197218050102678,15387552533507966264392,2642268640703493558321]
  phase_lower := by decide +kernel
  phase_upper := by decide +kernel
  accepted := by decide +kernel

def leaf0371 : Leaf 80 where
  rectangle := ⟨(6/25),(7/25),(3/20),(3/10)⟩
  data := momentData0116
  roots := ![198169994800156388871019,82579916698068365069,13848977483855452043008,18928993867178099266986,10816039296354088565753]
  phase_lower := by decide +kernel
  phase_upper := by decide +kernel
  accepted := by decide +kernel

def leaf0372 : Leaf 80 where
  rectangle := ⟨(6/25),(7/25),0,(3/20)⟩
  data := momentData0116
  roots := ![198169994800156388871019,82579916698068365069,13848977483855452043008,18928993867178099266986,10816039296354088565753]
  phase_lower := by decide +kernel
  phase_upper := by decide +kernel
  accepted := by decide +kernel

def leaf0373 : Leaf 80 where
  rectangle := ⟨(31/100),(8/25),(9/16),(3/5)⟩
  data := momentData0130
  roots := ![126511707029522197458750,137225870789988433002,49569942541321546021470,29361114932070463345218,24896978060282630008300]
  phase_lower := by decide +kernel
  phase_upper := by decide +kernel
  accepted := by decide +kernel

def leaf0374 : Leaf 80 where
  rectangle := ⟨(31/100),(8/25),(21/40),(9/16)⟩
  data := momentData0130
  roots := ![126511707029522197458750,137225870789988433002,49569942541321546021470,29361114932070463345218,24896978060282630008300]
  phase_lower := by decide +kernel
  phase_upper := by decide +kernel
  accepted := by decide +kernel

def leaf0375 : Leaf 80 where
  rectangle := ⟨(3/10),(31/100),(9/16),(3/5)⟩
  data := momentData0131
  roots := ![125768423965024456771,89705127997789748268,21271734512246354937521,9476655046472747834085,75659312796635247886492]
  phase_lower := by decide +kernel
  phase_upper := by decide +kernel
  accepted := by decide +kernel

def leaf0376 : Leaf 80 where
  rectangle := ⟨(3/10),(31/100),(21/40),(9/16)⟩
  data := momentData0130
  roots := ![126597771798838997707109,128323992913277751419,49586056152678139992291,29362640845083411798948,24897161753370246594363]
  phase_lower := by decide +kernel
  phase_upper := by decide +kernel
  accepted := by decide +kernel

def leaf0377 : Leaf 80 where
  rectangle := ⟨(3/10),(8/25),(9/20),(21/40)⟩
  data := momentData0129
  roots := ![142026442431410674260699,237244824476693261113,42057093475353365485556,30176245739050323395343,20238566607018649031508]
  phase_lower := by decide +kernel
  phase_upper := by decide +kernel
  accepted := by decide +kernel

def leaf0378 : Leaf 80 where
  rectangle := ⟨(59/200),(3/10),(9/16),(3/5)⟩
  data := momentData0132
  roots := ![110540161374138739568,84568382322293812861,16784064976006625934466,15809231245754140361600,71232802855650774756835]
  phase_lower := by decide +kernel
  phase_upper := by decide +kernel
  accepted := by decide +kernel

def leaf0379 : Leaf 80 where
  rectangle := ⟨(29/100),(59/200),(93/160),(3/5)⟩
  data := momentData0132
  roots := ![110237016593633177709,81665681089386362924,16794263374665996417386,15810470337371413777016,71232784818846935896394]
  phase_lower := by decide +kernel
  phase_upper := by decide +kernel
  accepted := by decide +kernel

def leaf0380 : Leaf 80 where
  rectangle := ⟨(29/100),(59/200),(9/16),(93/160)⟩
  data := momentData0132
  roots := ![110237016593633177709,81665681089386362924,16794263374665996417386,15810470337371413777016,71232784818846935896394]
  phase_lower := by decide +kernel
  phase_upper := by decide +kernel
  accepted := by decide +kernel

def leaf0381 : Leaf 80 where
  rectangle := ⟨(29/100),(3/10),(21/40),(9/16)⟩
  data := momentData0131
  roots := ![365533013968910147402,251597840628225092487,21288726150007700441547,9480546234356333847822,75659334085355549868090]
  phase_lower := by decide +kernel
  phase_upper := by decide +kernel
  accepted := by decide +kernel

def leaf0382 : Leaf 80 where
  rectangle := ⟨(57/200),(29/100),(93/160),(3/5)⟩
  data := momentData0133
  roots := ![76496114942815080590,85572903094191014919,27788729841133921786120,25291657260925859188481,53062579207892562604868]
  phase_lower := by decide +kernel
  phase_upper := by decide +kernel
  accepted := by decide +kernel

def leaf0383 : Leaf 80 where
  rectangle := ⟨(57/200),(29/100),(9/16),(93/160)⟩
  data := momentData0133
  roots := ![76496114942815080590,85572903094191014919,27788729841133921786120,25291657260925859188481,53062579207892562604868]
  phase_lower := by decide +kernel
  phase_upper := by decide +kernel
  accepted := by decide +kernel

end Erdos513.Certificates.ArithmeticA3Data
