import Erdos513.Certificates.ArithmeticA2Moments02
import Erdos513.Certificates.ArithmeticA2Moments03

/- Original A2 integer rows with proposed endpoint enclosures. All proof
fields below are checked in the Lean kernel; no external computation is trusted. -/
set_option maxHeartbeats 0
set_option maxRecDepth 300000
set_option Elab.async false

namespace Erdos513.Certificates.ArithmeticA2Data
open ArithmeticA2Certificate ArithmeticRows EndpointInterval

def leaf0192 : Leaf 80 where
  rectangle := ⟨(261/800),(131/400),(183/256),(23/32)⟩
  data := momentData0080
  roots := ![370240619904455307769,69544624715719197229847,20602192506672363576757,8826651410893130751220,910471711986667581154]
  phase_lower := by decide +kernel
  phase_upper := by decide +kernel
  accepted := by decide +kernel

def leaf0193 : Leaf 80 where
  rectangle := ⟨(261/800),(131/400),(91/128),(183/256)⟩
  data := momentData0081
  roots := ![242194025117316749439,67386355034365027119167,19624024226120014625042,9252587439101459916120,1057193738292364279625]
  phase_lower := by decide +kernel
  phase_upper := by decide +kernel
  accepted := by decide +kernel

def leaf0194 : Leaf 80 where
  rectangle := ⟨(13/40),(261/800),(183/256),(23/32)⟩
  data := momentData0080
  roots := ![367498201863669028988,69038296150625692480752,20368763096485819542669,8692655712183883046681,893140835590130252879]
  phase_lower := by decide +kernel
  phase_upper := by decide +kernel
  accepted := by decide +kernel

def leaf0195 : Leaf 80 where
  rectangle := ⟨(521/1600),(261/800),(91/128),(183/256)⟩
  data := momentData0082
  roots := ![183561635887065197340,68975483231354243592060,20388586079399376104662,8691689924168946840750,889099058435231869295]
  phase_lower := by decide +kernel
  phase_upper := by decide +kernel
  accepted := by decide +kernel

def leaf0196 : Leaf 80 where
  rectangle := ⟨(13/40),(521/1600),(91/128),(183/256)⟩
  data := momentData0082
  roots := ![183789142184458910077,68723217683104479678835,20272415448910550334049,8625274545631855836074,880572758623503476591]
  phase_lower := by decide +kernel
  phase_upper := by decide +kernel
  accepted := by decide +kernel

def leaf0197 : Leaf 80 where
  rectangle := ⟨(523/1600),(131/400),(363/512),(91/128)⟩
  data := momentData0084
  roots := ![178938510120424053213,64394946126528739295668,20114590207310719619974,9518725622166556548056,874234305719663205949]
  phase_lower := by decide +kernel
  phase_upper := by decide +kernel
  accepted := by decide +kernel

def leaf0198 : Leaf 80 where
  rectangle := ⟨(523/1600),(131/400),(181/256),(363/512)⟩
  data := momentData0084
  roots := ![178938510120424053213,64394946126528739295668,20114590207310719619974,9518725622166556548056,874234305719663205949]
  phase_lower := by decide +kernel
  phase_upper := by decide +kernel
  accepted := by decide +kernel

def leaf0199 : Leaf 80 where
  rectangle := ⟨(261/800),(523/1600),(363/512),(91/128)⟩
  data := momentData0084
  roots := ![178019311155643376348,64160823412617881031439,20000581847898811019516,9446298659745463360024,865889359523848623847]
  phase_lower := by decide +kernel
  phase_upper := by decide +kernel
  accepted := by decide +kernel

def leaf0200 : Leaf 80 where
  rectangle := ⟨(261/800),(523/1600),(181/256),(363/512)⟩
  data := momentData0084
  roots := ![178019311155643376348,64160823412617881031439,20000581847898811019516,9446298659745463360024,865889359523848623847]
  phase_lower := by decide +kernel
  phase_upper := by decide +kernel
  accepted := by decide +kernel

def leaf0201 : Leaf 80 where
  rectangle := ⟨(523/1600),(131/400),(361/512),(181/256)⟩
  data := momentData0084
  roots := ![178938510120424053213,64394946126528739295668,20114590207310719619974,9518725622166556548056,874234305719663205949]
  phase_lower := by decide +kernel
  phase_upper := by decide +kernel
  accepted := by decide +kernel

def leaf0202 : Leaf 80 where
  rectangle := ⟨(523/1600),(131/400),(45/64),(361/512)⟩
  data := momentData0084
  roots := ![178938510120424053213,64394946126528739295668,20114590207310719619974,9518725622166556548056,874234305719663205949]
  phase_lower := by decide +kernel
  phase_upper := by decide +kernel
  accepted := by decide +kernel

def leaf0203 : Leaf 80 where
  rectangle := ⟨(261/800),(523/1600),(361/512),(181/256)⟩
  data := momentData0084
  roots := ![178019311155643376348,64160823412617881031439,20000581847898811019516,9446298659745463360024,865889359523848623847]
  phase_lower := by decide +kernel
  phase_upper := by decide +kernel
  accepted := by decide +kernel

def leaf0204 : Leaf 80 where
  rectangle := ⟨(261/800),(523/1600),(45/64),(361/512)⟩
  data := momentData0084
  roots := ![178019311155643376348,64160823412617881031439,20000581847898811019516,9446298659745463360024,865889359523848623847]
  phase_lower := by decide +kernel
  phase_upper := by decide +kernel
  accepted := by decide +kernel

def leaf0205 : Leaf 80 where
  rectangle := ⟨(521/1600),(261/800),(363/512),(91/128)⟩
  data := momentData0083
  roots := ![177233276505752064023,63821491176117549583426,19888313398575614307686,9384160338058937651471,859375097736130430640]
  phase_lower := by decide +kernel
  phase_upper := by decide +kernel
  accepted := by decide +kernel

def leaf0206 : Leaf 80 where
  rectangle := ⟨(521/1600),(261/800),(181/256),(363/512)⟩
  data := momentData0083
  roots := ![177233276505752064023,63821491176117549583426,19888313398575614307686,9384160338058937651471,859375097736130430640]
  phase_lower := by decide +kernel
  phase_upper := by decide +kernel
  accepted := by decide +kernel

def leaf0207 : Leaf 80 where
  rectangle := ⟨(13/40),(521/1600),(363/512),(91/128)⟩
  data := momentData0085
  roots := ![177300914147212538753,63757932495462437468809,19769183796384503194199,9302490156204244850456,848794102216281797521]
  phase_lower := by decide +kernel
  phase_upper := by decide +kernel
  accepted := by decide +kernel

def leaf0208 : Leaf 80 where
  rectangle := ⟨(13/40),(521/1600),(181/256),(363/512)⟩
  data := momentData0085
  roots := ![177300914147212538753,63757932495462437468809,19769183796384503194199,9302490156204244850456,848794102216281797521]
  phase_lower := by decide +kernel
  phase_upper := by decide +kernel
  accepted := by decide +kernel

def leaf0209 : Leaf 80 where
  rectangle := ⟨(521/1600),(261/800),(361/512),(181/256)⟩
  data := momentData0083
  roots := ![177233276505752064023,63821491176117549583426,19888313398575614307686,9384160338058937651471,859375097736130430640]
  phase_lower := by decide +kernel
  phase_upper := by decide +kernel
  accepted := by decide +kernel

def leaf0210 : Leaf 80 where
  rectangle := ⟨(521/1600),(261/800),(45/64),(361/512)⟩
  data := momentData0083
  roots := ![177233276505752064023,63821491176117549583426,19888313398575614307686,9384160338058937651471,859375097736130430640]
  phase_lower := by decide +kernel
  phase_upper := by decide +kernel
  accepted := by decide +kernel

def leaf0211 : Leaf 80 where
  rectangle := ⟨(13/40),(521/1600),(361/512),(181/256)⟩
  data := momentData0085
  roots := ![177300914147212538753,63757932495462437468809,19769183796384503194199,9302490156204244850456,848794102216281797521]
  phase_lower := by decide +kernel
  phase_upper := by decide +kernel
  accepted := by decide +kernel

def leaf0212 : Leaf 80 where
  rectangle := ⟨(13/40),(521/1600),(45/64),(361/512)⟩
  data := momentData0085
  roots := ![177300914147212538753,63757932495462437468809,19769183796384503194199,9302490156204244850456,848794102216281797521]
  phase_lower := by decide +kernel
  phase_upper := by decide +kernel
  accepted := by decide +kernel

def leaf0213 : Leaf 80 where
  rectangle := ⟨(527/1600),(33/100),(359/512),(45/64)⟩
  data := momentData0088
  roots := ![169974239921669339811,56307096871012304608199,20972444104131199989602,10815492275672267255554,1004582682437531545159]
  phase_lower := by decide +kernel
  phase_upper := by decide +kernel
  accepted := by decide +kernel

def leaf0214 : Leaf 80 where
  rectangle := ⟨(527/1600),(33/100),(179/256),(359/512)⟩
  data := momentData0088
  roots := ![169974239921669339811,56307096871012304608199,20972444104131199989602,10815492275672267255554,1004582682437531545159]
  phase_lower := by decide +kernel
  phase_upper := by decide +kernel
  accepted := by decide +kernel

def leaf0215 : Leaf 80 where
  rectangle := ⟨(263/800),(527/1600),(359/512),(45/64)⟩
  data := momentData0088
  roots := ![170477101847408428640,56105428182705194162911,20854579113701621743496,10733871269171661208924,995104348067519885887]
  phase_lower := by decide +kernel
  phase_upper := by decide +kernel
  accepted := by decide +kernel

def leaf0216 : Leaf 80 where
  rectangle := ⟨(263/800),(527/1600),(179/256),(359/512)⟩
  data := momentData0088
  roots := ![170477101847408428640,56105428182705194162911,20854579113701621743496,10733871269171661208924,995104348067519885887]
  phase_lower := by decide +kernel
  phase_upper := by decide +kernel
  accepted := by decide +kernel

def leaf0217 : Leaf 80 where
  rectangle := ⟨(527/1600),(33/100),(357/512),(179/256)⟩
  data := momentData0089
  roots := ![164293961890998968127,52800312488434681717598,19574733131805955966676,11457836175664188755819,1320126306117827022911]
  phase_lower := by decide +kernel
  phase_upper := by decide +kernel
  accepted := by decide +kernel

def leaf0218 : Leaf 80 where
  rectangle := ⟨(527/1600),(33/100),(89/128),(357/512)⟩
  data := momentData0089
  roots := ![164293961890998968127,52800312488434681717598,19574733131805955966676,11457836175664188755819,1320126306117827022911]
  phase_lower := by decide +kernel
  phase_upper := by decide +kernel
  accepted := by decide +kernel

def leaf0219 : Leaf 80 where
  rectangle := ⟨(263/800),(527/1600),(357/512),(179/256)⟩
  data := momentData0089
  roots := ![163872897599639594111,52611315285083214857960,19465104368930954457069,11371356808482604165559,1307656505889737528636]
  phase_lower := by decide +kernel
  phase_upper := by decide +kernel
  accepted := by decide +kernel

def leaf0220 : Leaf 80 where
  rectangle := ⟨(263/800),(527/1600),(89/128),(357/512)⟩
  data := momentData0089
  roots := ![163872897599639594111,52611315285083214857960,19465104368930954457069,11371356808482604165559,1307656505889737528636]
  phase_lower := by decide +kernel
  phase_upper := by decide +kernel
  accepted := by decide +kernel

def leaf0221 : Leaf 80 where
  rectangle := ⟨(21/64),(263/800),(359/512),(45/64)⟩
  data := momentData0087
  roots := ![169170449062928987603,55887181314301516620178,20735036271363686250395,10653405553239268672647,985966613944035868253]
  phase_lower := by decide +kernel
  phase_upper := by decide +kernel
  accepted := by decide +kernel

def leaf0222 : Leaf 80 where
  rectangle := ⟨(21/64),(263/800),(179/256),(359/512)⟩
  data := momentData0087
  roots := ![169170449062928987603,55887181314301516620178,20735036271363686250395,10653405553239268672647,985966613944035868253]
  phase_lower := by decide +kernel
  phase_upper := by decide +kernel
  accepted := by decide +kernel

def leaf0223 : Leaf 80 where
  rectangle := ⟨(131/400),(21/64),(359/512),(45/64)⟩
  data := momentData0090
  roots := ![172526366894993854698,59441442423599707850751,20023991078500392950337,10243568894916601388870,977453656733136873406]
  phase_lower := by decide +kernel
  phase_upper := by decide +kernel
  accepted := by decide +kernel

def leaf0224 : Leaf 80 where
  rectangle := ⟨(131/400),(21/64),(179/256),(359/512)⟩
  data := momentData0090
  roots := ![172526366894993854698,59441442423599707850751,20023991078500392950337,10243568894916601388870,977453656733136873406]
  phase_lower := by decide +kernel
  phase_upper := by decide +kernel
  accepted := by decide +kernel

def leaf0225 : Leaf 80 where
  rectangle := ⟨(21/64),(263/800),(357/512),(179/256)⟩
  data := momentData0091
  roots := ![162636216476878231280,52508852347073065311538,19372551493576556095971,11279328316368724324923,1291130445269229585988]
  phase_lower := by decide +kernel
  phase_upper := by decide +kernel
  accepted := by decide +kernel

def leaf0226 : Leaf 80 where
  rectangle := ⟨(21/64),(263/800),(89/128),(357/512)⟩
  data := momentData0091
  roots := ![162636216476878231280,52508852347073065311538,19372551493576556095971,11279328316368724324923,1291130445269229585988]
  phase_lower := by decide +kernel
  phase_upper := by decide +kernel
  accepted := by decide +kernel

def leaf0227 : Leaf 80 where
  rectangle := ⟨(131/400),(21/64),(357/512),(179/256)⟩
  data := momentData0091
  roots := ![162837099814673057702,52320042526600230941944,19263621528344044341117,11193871792125734565919,1278888708703144905475]
  phase_lower := by decide +kernel
  phase_upper := by decide +kernel
  accepted := by decide +kernel

def leaf0228 : Leaf 80 where
  rectangle := ⟨(131/400),(21/64),(89/128),(357/512)⟩
  data := momentData0091
  roots := ![162837099814673057702,52320042526600230941944,19263621528344044341117,11193871792125734565919,1278888708703144905475]
  phase_lower := by decide +kernel
  phase_upper := by decide +kernel
  accepted := by decide +kernel

def leaf0229 : Leaf 80 where
  rectangle := ⟨(527/1600),(33/100),(355/512),(89/128)⟩
  data := momentData0093
  roots := ![159509267414650695941,48464323183991891306978,20510260768710752672003,11763526604743515232903,1323683125454502513947]
  phase_lower := by decide +kernel
  phase_upper := by decide +kernel
  accepted := by decide +kernel

def leaf0230 : Leaf 80 where
  rectangle := ⟨(527/1600),(33/100),(177/256),(355/512)⟩
  data := momentData0093
  roots := ![159509267414650695941,48464323183991891306978,20510260768710752672003,11763526604743515232903,1323683125454502513947]
  phase_lower := by decide +kernel
  phase_upper := by decide +kernel
  accepted := by decide +kernel

def leaf0231 : Leaf 80 where
  rectangle := ⟨(263/800),(527/1600),(355/512),(89/128)⟩
  data := momentData0092
  roots := ![152628480132391804367,45114643413773630522023,19395325304011336236479,12219527242058685883201,1552144180816540463702]
  phase_lower := by decide +kernel
  phase_upper := by decide +kernel
  accepted := by decide +kernel

def leaf0232 : Leaf 80 where
  rectangle := ⟨(263/800),(527/1600),(177/256),(355/512)⟩
  data := momentData0092
  roots := ![152628480132391804367,45114643413773630522023,19395325304011336236479,12219527242058685883201,1552144180816540463702]
  phase_lower := by decide +kernel
  phase_upper := by decide +kernel
  accepted := by decide +kernel

def leaf0233 : Leaf 80 where
  rectangle := ⟨(527/1600),(33/100),(353/512),(177/256)⟩
  data := momentData0094
  roots := ![147203519189719562916,40626059107774774069548,20822388375667566142438,12550937142232196342037,1545978102432000426402]
  phase_lower := by decide +kernel
  phase_upper := by decide +kernel
  accepted := by decide +kernel

def leaf0234 : Leaf 80 where
  rectangle := ⟨(527/1600),(33/100),(11/16),(353/512)⟩
  data := momentData0094
  roots := ![147203519189719562916,40626059107774774069548,20822388375667566142438,12550937142232196342037,1545978102432000426402]
  phase_lower := by decide +kernel
  phase_upper := by decide +kernel
  accepted := by decide +kernel

def leaf0235 : Leaf 80 where
  rectangle := ⟨(263/800),(527/1600),(353/512),(177/256)⟩
  data := momentData0092
  roots := ![152628480132391804367,45114643413773630522023,19395325304011336236479,12219527242058685883201,1552144180816540463702]
  phase_lower := by decide +kernel
  phase_upper := by decide +kernel
  accepted := by decide +kernel

def leaf0236 : Leaf 80 where
  rectangle := ⟨(263/800),(527/1600),(11/16),(353/512)⟩
  data := momentData0092
  roots := ![152628480132391804367,45114643413773630522023,19395325304011336236479,12219527242058685883201,1552144180816540463702]
  phase_lower := by decide +kernel
  phase_upper := by decide +kernel
  accepted := by decide +kernel

def leaf0237 : Leaf 80 where
  rectangle := ⟨(21/64),(263/800),(355/512),(89/128)⟩
  data := momentData0092
  roots := ![150632630244703441049,44953867320180645888561,19286861952208137694076,12127137804349877389846,1537461071838316935787]
  phase_lower := by decide +kernel
  phase_upper := by decide +kernel
  accepted := by decide +kernel

def leaf0238 : Leaf 80 where
  rectangle := ⟨(21/64),(263/800),(177/256),(355/512)⟩
  data := momentData0092
  roots := ![150632630244703441049,44953867320180645888561,19286861952208137694076,12127137804349877389846,1537461071838316935787]
  phase_lower := by decide +kernel
  phase_upper := by decide +kernel
  accepted := by decide +kernel

def leaf0239 : Leaf 80 where
  rectangle := ⟨(131/400),(21/64),(355/512),(89/128)⟩
  data := momentData0095
  roots := ![157704648491761000555,48020184552491573738502,20178065336112031290259,11494834973351258273984,1283668198766616090436]
  phase_lower := by decide +kernel
  phase_upper := by decide +kernel
  accepted := by decide +kernel

def leaf0240 : Leaf 80 where
  rectangle := ⟨(131/400),(21/64),(177/256),(355/512)⟩
  data := momentData0095
  roots := ![157704648491761000555,48020184552491573738502,20178065336112031290259,11494834973351258273984,1283668198766616090436]
  phase_lower := by decide +kernel
  phase_upper := by decide +kernel
  accepted := by decide +kernel

def leaf0241 : Leaf 80 where
  rectangle := ⟨(21/64),(263/800),(353/512),(177/256)⟩
  data := momentData0096
  roots := ![151437806836323660408,44879695982170612549926,19281979988492067738361,12130984847514376069090,1539638223447258138311]
  phase_lower := by decide +kernel
  phase_upper := by decide +kernel
  accepted := by decide +kernel

def leaf0242 : Leaf 80 where
  rectangle := ⟨(21/64),(263/800),(11/16),(353/512)⟩
  data := momentData0096
  roots := ![151437806836323660408,44879695982170612549926,19281979988492067738361,12130984847514376069090,1539638223447258138311]
  phase_lower := by decide +kernel
  phase_upper := by decide +kernel
  accepted := by decide +kernel

def leaf0243 : Leaf 80 where
  rectangle := ⟨(131/400),(21/64),(353/512),(177/256)⟩
  data := momentData0096
  roots := ![150838430781887933127,44719406496298756712272,19173935049113879017202,12039090093509690971250,1525046060853380808416]
  phase_lower := by decide +kernel
  phase_upper := by decide +kernel
  accepted := by decide +kernel

def leaf0244 : Leaf 80 where
  rectangle := ⟨(131/400),(21/64),(11/16),(353/512)⟩
  data := momentData0096
  roots := ![150838430781887933127,44719406496298756712272,19173935049113879017202,12039090093509690971250,1525046060853380808416]
  phase_lower := by decide +kernel
  phase_upper := by decide +kernel
  accepted := by decide +kernel

def leaf0245 : Leaf 80 where
  rectangle := ⟨(523/1600),(131/400),(359/512),(45/64)⟩
  data := momentData0098
  roots := ![172650547449025966710,59311863983597805520834,19927473196071487537580,10159423521602014816506,963774867199689758081]
  phase_lower := by decide +kernel
  phase_upper := by decide +kernel
  accepted := by decide +kernel

def leaf0246 : Leaf 80 where
  rectangle := ⟨(523/1600),(131/400),(179/256),(359/512)⟩
  data := momentData0098
  roots := ![172650547449025966710,59311863983597805520834,19927473196071487537580,10159423521602014816506,963774867199689758081]
  phase_lower := by decide +kernel
  phase_upper := by decide +kernel
  accepted := by decide +kernel

def leaf0247 : Leaf 80 where
  rectangle := ⟨(261/800),(523/1600),(359/512),(45/64)⟩
  data := momentData0098
  roots := ![171084087516501423572,59096835839573323939162,19814625916093262415167,10082143095687343553272,954593484849442694315]
  phase_lower := by decide +kernel
  phase_upper := by decide +kernel
  accepted := by decide +kernel

def leaf0248 : Leaf 80 where
  rectangle := ⟨(261/800),(523/1600),(179/256),(359/512)⟩
  data := momentData0098
  roots := ![171084087516501423572,59096835839573323939162,19814625916093262415167,10082143095687343553272,954593484849442694315]
  phase_lower := by decide +kernel
  phase_upper := by decide +kernel
  accepted := by decide +kernel

def leaf0249 : Leaf 80 where
  rectangle := ⟨(523/1600),(131/400),(357/512),(179/256)⟩
  data := momentData0099
  roots := ![162014521779221810200,52215005131123186841739,19171901265878536299257,11102990960418145336153,1262688154256897140669]
  phase_lower := by decide +kernel
  phase_upper := by decide +kernel
  accepted := by decide +kernel

def leaf0250 : Leaf 80 where
  rectangle := ⟨(523/1600),(131/400),(89/128),(357/512)⟩
  data := momentData0099
  roots := ![162014521779221810200,52215005131123186841739,19171901265878536299257,11102990960418145336153,1262688154256897140669]
  phase_lower := by decide +kernel
  phase_upper := by decide +kernel
  accepted := by decide +kernel

def leaf0251 : Leaf 80 where
  rectangle := ⟨(261/800),(523/1600),(357/512),(179/256)⟩
  data := momentData0099
  roots := ![160779525067995405322,52026396322956954315969,19063667476922928112657,11018548642388559611505,1250670927221371151709]
  phase_lower := by decide +kernel
  phase_upper := by decide +kernel
  accepted := by decide +kernel

def leaf0252 : Leaf 80 where
  rectangle := ⟨(261/800),(523/1600),(89/128),(357/512)⟩
  data := momentData0099
  roots := ![160779525067995405322,52026396322956954315969,19063667476922928112657,11018548642388559611505,1250670927221371151709]
  phase_lower := by decide +kernel
  phase_upper := by decide +kernel
  accepted := by decide +kernel

def leaf0253 : Leaf 80 where
  rectangle := ⟨(521/1600),(261/800),(359/512),(45/64)⟩
  data := momentData0100
  roots := ![170901347718126663162,58966617678070562748191,19718935431375736681840,9998970827629259771213,941165031949962849749]
  phase_lower := by decide +kernel
  phase_upper := by decide +kernel
  accepted := by decide +kernel

def leaf0254 : Leaf 80 where
  rectangle := ⟨(521/1600),(261/800),(179/256),(359/512)⟩
  data := momentData0100
  roots := ![170901347718126663162,58966617678070562748191,19718935431375736681840,9998970827629259771213,941165031949962849749]
  phase_lower := by decide +kernel
  phase_upper := by decide +kernel
  accepted := by decide +kernel

def leaf0255 : Leaf 80 where
  rectangle := ⟨(13/40),(521/1600),(359/512),(45/64)⟩
  data := momentData0100
  roots := ![169997631526523318908,58751880966324169370805,19606825463366352892956,9922619188184712762755,932165221214157331997]
  phase_lower := by decide +kernel
  phase_upper := by decide +kernel
  accepted := by decide +kernel

end Erdos513.Certificates.ArithmeticA2Data
