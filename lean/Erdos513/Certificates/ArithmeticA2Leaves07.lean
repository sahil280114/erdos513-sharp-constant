import Erdos513.Certificates.ArithmeticA2Moments05

/- Original A2 integer rows with proposed endpoint enclosures. All proof
fields below are checked in the Lean kernel; no external computation is trusted. -/
set_option maxHeartbeats 0
set_option maxRecDepth 300000
set_option Elab.async false

namespace Erdos513.Certificates.ArithmeticA2Data
open ArithmeticA2Certificate ArithmeticRows EndpointInterval

def leaf0448 : Leaf 80 where
  rectangle := ⟨(513/1600),(1027/3200),(89/128),(713/1024)⟩
  data := momentData0172
  roots := ![79296517626558762169,55652688495099687719831,16021336309321847816402,10100579964838623929675,1434638832119550505562]
  phase_lower := by decide +kernel
  phase_upper := by decide +kernel
  accepted := by decide +kernel

def leaf0449 : Leaf 80 where
  rectangle := ⟨(41/128),(513/1600),(715/1024),(179/256)⟩
  data := momentData0173
  roots := ![82392997930415502159,58049310169250367272627,17357972272736508658336,9559649023826187173356,1154794236962634420503]
  phase_lower := by decide +kernel
  phase_upper := by decide +kernel
  accepted := by decide +kernel

def leaf0450 : Leaf 80 where
  rectangle := ⟨(41/128),(513/1600),(357/512),(715/1024)⟩
  data := momentData0173
  roots := ![82392997930415502159,58049310169250367272627,17357972272736508658336,9559649023826187173356,1154794236962634420503]
  phase_lower := by decide +kernel
  phase_upper := by decide +kernel
  accepted := by decide +kernel

def leaf0451 : Leaf 80 where
  rectangle := ⟨(8/25),(41/128),(715/1024),(179/256)⟩
  data := momentData0173
  roots := ![81471794747222225520,57941517400764802844704,17307635622921311890305,9522438114259094719700,1149168437122858428123]
  phase_lower := by decide +kernel
  phase_upper := by decide +kernel
  accepted := by decide +kernel

def leaf0452 : Leaf 80 where
  rectangle := ⟨(8/25),(41/128),(357/512),(715/1024)⟩
  data := momentData0173
  roots := ![81471794747222225520,57941517400764802844704,17307635622921311890305,9522438114259094719700,1149168437122858428123]
  phase_lower := by decide +kernel
  phase_upper := by decide +kernel
  accepted := by decide +kernel

def leaf0453 : Leaf 80 where
  rectangle := ⟨(41/128),(513/1600),(713/1024),(357/512)⟩
  data := momentData0174
  roots := ![79601541823871549731,55585502597499355873185,15982899902736515179952,10058973006212814738459,1425915148148693250560]
  phase_lower := by decide +kernel
  phase_upper := by decide +kernel
  accepted := by decide +kernel

def leaf0454 : Leaf 80 where
  rectangle := ⟨(41/128),(513/1600),(89/128),(713/1024)⟩
  data := momentData0174
  roots := ![79601541823871549731,55585502597499355873185,15982899902736515179952,10058973006212814738459,1425915148148693250560]
  phase_lower := by decide +kernel
  phase_upper := by decide +kernel
  accepted := by decide +kernel

def leaf0455 : Leaf 80 where
  rectangle := ⟨(8/25),(41/128),(713/1024),(357/512)⟩
  data := momentData0174
  roots := ![78751532835364539404,55482245903026099313873,15936698811666282490639,10019814878924627876752,1418968380783273525527]
  phase_lower := by decide +kernel
  phase_upper := by decide +kernel
  accepted := by decide +kernel

def leaf0456 : Leaf 80 where
  rectangle := ⟨(8/25),(41/128),(89/128),(713/1024)⟩
  data := momentData0174
  roots := ![78751532835364539404,55482245903026099313873,15936698811666282490639,10019814878924627876752,1418968380783273525527]
  phase_lower := by decide +kernel
  phase_upper := by decide +kernel
  accepted := by decide +kernel

def leaf0457 : Leaf 80 where
  rectangle := ⟨(1031/3200),(129/400),(711/1024),(89/128)⟩
  data := momentData0177
  roots := ![78037258831808024499,50863505279678411496871,18348634575103127652576,10429322677128499547113,1160499408395383711902]
  phase_lower := by decide +kernel
  phase_upper := by decide +kernel
  accepted := by decide +kernel

def leaf0458 : Leaf 80 where
  rectangle := ⟨(1031/3200),(129/400),(355/512),(711/1024)⟩
  data := momentData0177
  roots := ![78037258831808024499,50863505279678411496871,18348634575103127652576,10429322677128499547113,1160499408395383711902]
  phase_lower := by decide +kernel
  phase_upper := by decide +kernel
  accepted := by decide +kernel

def leaf0459 : Leaf 80 where
  rectangle := ⟨(103/320),(1031/3200),(711/1024),(89/128)⟩
  data := momentData0177
  roots := ![78573415582733485715,50769945709743680155492,18295956156473204753577,10388989026347467413905,1154881566472705908737]
  phase_lower := by decide +kernel
  phase_upper := by decide +kernel
  accepted := by decide +kernel

def leaf0460 : Leaf 80 where
  rectangle := ⟨(103/320),(1031/3200),(355/512),(711/1024)⟩
  data := momentData0177
  roots := ![78573415582733485715,50769945709743680155492,18295956156473204753577,10388989026347467413905,1154881566472705908737]
  phase_lower := by decide +kernel
  phase_upper := by decide +kernel
  accepted := by decide +kernel

def leaf0461 : Leaf 80 where
  rectangle := ⟨(1031/3200),(129/400),(709/1024),(355/512)⟩
  data := momentData0178
  roots := ![76600720355920437667,48988052258207693214150,17607617887449832574593,10752164736057468122564,1316409860140051617643]
  phase_lower := by decide +kernel
  phase_upper := by decide +kernel
  accepted := by decide +kernel

def leaf0462 : Leaf 80 where
  rectangle := ⟨(1031/3200),(129/400),(177/256),(709/1024)⟩
  data := momentData0178
  roots := ![76600720355920437667,48988052258207693214150,17607617887449832574593,10752164736057468122564,1316409860140051617643]
  phase_lower := by decide +kernel
  phase_upper := by decide +kernel
  accepted := by decide +kernel

def leaf0463 : Leaf 80 where
  rectangle := ⟨(103/320),(1031/3200),(709/1024),(355/512)⟩
  data := momentData0178
  roots := ![76146253173670548065,48897961282058772862588,17557185349708145751656,10710577830365161997230,1310035086292919979703]
  phase_lower := by decide +kernel
  phase_upper := by decide +kernel
  accepted := by decide +kernel

def leaf0464 : Leaf 80 where
  rectangle := ⟨(103/320),(1031/3200),(177/256),(709/1024)⟩
  data := momentData0178
  roots := ![76146253173670548065,48897961282058772862588,17557185349708145751656,10710577830365161997230,1310035086292919979703]
  phase_lower := by decide +kernel
  phase_upper := by decide +kernel
  accepted := by decide +kernel

def leaf0465 : Leaf 80 where
  rectangle := ⟨(1029/3200),(103/320),(711/1024),(89/128)⟩
  data := momentData0176
  roots := ![78481044136612983488,50647464066861662792283,18237798411329909719462,10350622841971146998888,1150209829645757311303]
  phase_lower := by decide +kernel
  phase_upper := by decide +kernel
  accepted := by decide +kernel

def leaf0466 : Leaf 80 where
  rectangle := ⟨(1029/3200),(103/320),(355/512),(711/1024)⟩
  data := momentData0176
  roots := ![78481044136612983488,50647464066861662792283,18237798411329909719462,10350622841971146998888,1150209829645757311303]
  phase_lower := by decide +kernel
  phase_upper := by decide +kernel
  accepted := by decide +kernel

def leaf0467 : Leaf 80 where
  rectangle := ⟨(257/800),(1029/3200),(711/1024),(89/128)⟩
  data := momentData0179
  roots := ![78273582934479343700,50622573042594755435398,18198941428296759082521,10305932294455530635546,1141878404553982535589]
  phase_lower := by decide +kernel
  phase_upper := by decide +kernel
  accepted := by decide +kernel

def leaf0468 : Leaf 80 where
  rectangle := ⟨(257/800),(1029/3200),(355/512),(711/1024)⟩
  data := momentData0179
  roots := ![78273582934479343700,50622573042594755435398,18198941428296759082521,10305932294455530635546,1141878404553982535589]
  phase_lower := by decide +kernel
  phase_upper := by decide +kernel
  accepted := by decide +kernel

def leaf0469 : Leaf 80 where
  rectangle := ⟨(1029/3200),(103/320),(709/1024),(355/512)⟩
  data := momentData0180
  roots := ![75806656441856060343,48840852260826399182299,17513081315080626268140,10667595277426088503294,1302362026463350090702]
  phase_lower := by decide +kernel
  phase_upper := by decide +kernel
  accepted := by decide +kernel

def leaf0470 : Leaf 80 where
  rectangle := ⟨(1029/3200),(103/320),(177/256),(709/1024)⟩
  data := momentData0180
  roots := ![75806656441856060343,48840852260826399182299,17513081315080626268140,10667595277426088503294,1302362026463350090702]
  phase_lower := by decide +kernel
  phase_upper := by decide +kernel
  accepted := by decide +kernel

def leaf0471 : Leaf 80 where
  rectangle := ⟨(257/800),(1029/3200),(709/1024),(355/512)⟩
  data := momentData0180
  roots := ![76288676823196832975,48750825503292756141152,17462816925462195833636,10626255120071136694081,1296043155720959580270]
  phase_lower := by decide +kernel
  phase_upper := by decide +kernel
  accepted := by decide +kernel

def leaf0472 : Leaf 80 where
  rectangle := ⟨(257/800),(1029/3200),(177/256),(709/1024)⟩
  data := momentData0180
  roots := ![76288676823196832975,48750825503292756141152,17462816925462195833636,10626255120071136694081,1296043155720959580270]
  phase_lower := by decide +kernel
  phase_upper := by decide +kernel
  accepted := by decide +kernel

def leaf0473 : Leaf 80 where
  rectangle := ⟨(1031/3200),(129/400),(707/1024),(177/256)⟩
  data := momentData0182
  roots := ![75684846996792840856,47852780379203137325961,17204764998109066782288,10952771953246921663887,1414226050309509783826]
  phase_lower := by decide +kernel
  phase_upper := by decide +kernel
  accepted := by decide +kernel

def leaf0474 : Leaf 80 where
  rectangle := ⟨(1031/3200),(129/400),(353/512),(707/1024)⟩
  data := momentData0182
  roots := ![75684846996792840856,47852780379203137325961,17204764998109066782288,10952771953246921663887,1414226050309509783826]
  phase_lower := by decide +kernel
  phase_upper := by decide +kernel
  accepted := by decide +kernel

def leaf0475 : Leaf 80 where
  rectangle := ⟨(103/320),(1031/3200),(707/1024),(177/256)⟩
  data := momentData0182
  roots := ![74812701825273882987,47764797795122166149236,17155561168813683800116,10910406128937017711519,1407376741138092276084]
  phase_lower := by decide +kernel
  phase_upper := by decide +kernel
  accepted := by decide +kernel

def leaf0476 : Leaf 80 where
  rectangle := ⟨(103/320),(1031/3200),(353/512),(707/1024)⟩
  data := momentData0182
  roots := ![74812701825273882987,47764797795122166149236,17155561168813683800116,10910406128937017711519,1407376741138092276084]
  phase_lower := by decide +kernel
  phase_upper := by decide +kernel
  accepted := by decide +kernel

def leaf0477 : Leaf 80 where
  rectangle := ⟨(1031/3200),(129/400),(705/1024),(353/512)⟩
  data := momentData0183
  roots := ![72989721505517318190,43602382360445871896491,18288284027915776407837,11212996989135816260885,1383506299472513945075]
  phase_lower := by decide +kernel
  phase_upper := by decide +kernel
  accepted := by decide +kernel

def leaf0478 : Leaf 80 where
  rectangle := ⟨(1031/3200),(129/400),(11/16),(705/1024)⟩
  data := momentData0183
  roots := ![72989721505517318190,43602382360445871896491,18288284027915776407837,11212996989135816260885,1383506299472513945075]
  phase_lower := by decide +kernel
  phase_upper := by decide +kernel
  accepted := by decide +kernel

def leaf0479 : Leaf 80 where
  rectangle := ⟨(103/320),(1031/3200),(705/1024),(353/512)⟩
  data := momentData0183
  roots := ![72318803557965625451,43522669615270589428266,18235946630825052216859,11169638710794666891919,1376811257677214373429]
  phase_lower := by decide +kernel
  phase_upper := by decide +kernel
  accepted := by decide +kernel

def leaf0480 : Leaf 80 where
  rectangle := ⟨(103/320),(1031/3200),(11/16),(705/1024)⟩
  data := momentData0183
  roots := ![72318803557965625451,43522669615270589428266,18235946630825052216859,11169638710794666891919,1376811257677214373429]
  phase_lower := by decide +kernel
  phase_upper := by decide +kernel
  accepted := by decide +kernel

def leaf0481 : Leaf 80 where
  rectangle := ⟨(1029/3200),(103/320),(707/1024),(177/256)⟩
  data := momentData0184
  roots := ![74542464859962188427,47715161870054487941200,17114927366708569582274,10865683822001697653969,1398722527273077380466]
  phase_lower := by decide +kernel
  phase_upper := by decide +kernel
  accepted := by decide +kernel

def leaf0482 : Leaf 80 where
  rectangle := ⟨(1029/3200),(103/320),(353/512),(707/1024)⟩
  data := momentData0184
  roots := ![74542464859962188427,47715161870054487941200,17114927366708569582274,10865683822001697653969,1398722527273077380466]
  phase_lower := by decide +kernel
  phase_upper := by decide +kernel
  accepted := by decide +kernel

def leaf0483 : Leaf 80 where
  rectangle := ⟨(257/800),(1029/3200),(707/1024),(177/256)⟩
  data := momentData0184
  roots := ![75318530692103932177,47627230223145687189077,17065879297461277704524,10823573056958472510246,1391935294776215552920]
  phase_lower := by decide +kernel
  phase_upper := by decide +kernel
  accepted := by decide +kernel

def leaf0484 : Leaf 80 where
  rectangle := ⟨(257/800),(1029/3200),(353/512),(707/1024)⟩
  data := momentData0184
  roots := ![75318530692103932177,47627230223145687189077,17065879297461277704524,10823573056958472510246,1391935294776215552920]
  phase_lower := by decide +kernel
  phase_upper := by decide +kernel
  accepted := by decide +kernel

def leaf0485 : Leaf 80 where
  rectangle := ⟨(1029/3200),(103/320),(705/1024),(353/512)⟩
  data := momentData0181
  roots := ![72109485626531845768,43522168574251259350740,18193114395738155282889,11121954515978639534933,1367376146187461767947]
  phase_lower := by decide +kernel
  phase_upper := by decide +kernel
  accepted := by decide +kernel

def leaf0486 : Leaf 80 where
  rectangle := ⟨(1029/3200),(103/320),(11/16),(705/1024)⟩
  data := momentData0181
  roots := ![72109485626531845768,43522168574251259350740,18193114395738155282889,11121954515978639534933,1367376146187461767947]
  phase_lower := by decide +kernel
  phase_upper := by decide +kernel
  accepted := by decide +kernel

def leaf0487 : Leaf 80 where
  rectangle := ⟨(257/800),(1029/3200),(705/1024),(353/512)⟩
  data := momentData0184
  roots := ![75318530692103932177,47627230223145687189077,17065879297461277704524,10823573056958472510246,1391935294776215552920]
  phase_lower := by decide +kernel
  phase_upper := by decide +kernel
  accepted := by decide +kernel

def leaf0488 : Leaf 80 where
  rectangle := ⟨(257/800),(1029/3200),(11/16),(705/1024)⟩
  data := momentData0184
  roots := ![75318530692103932177,47627230223145687189077,17065879297461277704524,10823573056958472510246,1391935294776215552920]
  phase_lower := by decide +kernel
  phase_upper := by decide +kernel
  accepted := by decide +kernel

def leaf0489 : Leaf 80 where
  rectangle := ⟨(1027/3200),(257/800),(711/1024),(89/128)⟩
  data := momentData0186
  roots := ![77249531999916209108,50568744891271600238425,18154524537421105942006,10263208958659517809803,1134513408173384902742]
  phase_lower := by decide +kernel
  phase_upper := by decide +kernel
  accepted := by decide +kernel

def leaf0490 : Leaf 80 where
  rectangle := ⟨(1027/3200),(257/800),(355/512),(711/1024)⟩
  data := momentData0186
  roots := ![77249531999916209108,50568744891271600238425,18154524537421105942006,10263208958659517809803,1134513408173384902742]
  phase_lower := by decide +kernel
  phase_upper := by decide +kernel
  accepted := by decide +kernel

def leaf0491 : Leaf 80 where
  rectangle := ⟨(513/1600),(1027/3200),(711/1024),(89/128)⟩
  data := momentData0186
  roots := ![78048468764522761317,50475299967966797156927,18102190962616399474658,10223362799721413027597,1129000181241352942797]
  phase_lower := by decide +kernel
  phase_upper := by decide +kernel
  accepted := by decide +kernel

def leaf0492 : Leaf 80 where
  rectangle := ⟨(513/1600),(1027/3200),(355/512),(711/1024)⟩
  data := momentData0186
  roots := ![78048468764522761317,50475299967966797156927,18102190962616399474658,10223362799721413027597,1129000181241352942797]
  phase_lower := by decide +kernel
  phase_upper := by decide +kernel
  accepted := by decide +kernel

def leaf0493 : Leaf 80 where
  rectangle := ⟨(1027/3200),(257/800),(709/1024),(355/512)⟩
  data := momentData0187
  roots := ![75671395403405548878,48693525595591242669281,17418957073252374633622,10583521510009335811665,1288430387528130020078]
  phase_lower := by decide +kernel
  phase_upper := by decide +kernel
  accepted := by decide +kernel

def leaf0494 : Leaf 80 where
  rectangle := ⟨(1027/3200),(257/800),(177/256),(709/1024)⟩
  data := momentData0187
  roots := ![75671395403405548878,48693525595591242669281,17418957073252374633622,10583521510009335811665,1288430387528130020078]
  phase_lower := by decide +kernel
  phase_upper := by decide +kernel
  accepted := by decide +kernel

def leaf0495 : Leaf 80 where
  rectangle := ⟨(513/1600),(1027/3200),(709/1024),(355/512)⟩
  data := momentData0187
  roots := ![75775649745096913037,48603563923832618881072,17368860381367960751754,10542427143836625743539,1282167069360115149953]
  phase_lower := by decide +kernel
  phase_upper := by decide +kernel
  accepted := by decide +kernel

def leaf0496 : Leaf 80 where
  rectangle := ⟨(513/1600),(1027/3200),(177/256),(709/1024)⟩
  data := momentData0187
  roots := ![75775649745096913037,48603563923832618881072,17368860381367960751754,10542427143836625743539,1282167069360115149953]
  phase_lower := by decide +kernel
  phase_upper := by decide +kernel
  accepted := by decide +kernel

def leaf0497 : Leaf 80 where
  rectangle := ⟨(41/128),(513/1600),(711/1024),(89/128)⟩
  data := momentData0185
  roots := ![77634883426523822300,50353326051547005717840,18045062329112373502753,10185367071156112526372,1124361097146968963672]
  phase_lower := by decide +kernel
  phase_upper := by decide +kernel
  accepted := by decide +kernel

def leaf0498 : Leaf 80 where
  rectangle := ⟨(41/128),(513/1600),(355/512),(711/1024)⟩
  data := momentData0185
  roots := ![77634883426523822300,50353326051547005717840,18045062329112373502753,10185367071156112526372,1124361097146968963672]
  phase_lower := by decide +kernel
  phase_upper := by decide +kernel
  accepted := by decide +kernel

def leaf0499 : Leaf 80 where
  rectangle := ⟨(8/25),(41/128),(711/1024),(89/128)⟩
  data := momentData0188
  roots := ![77670463049772571474,50327664179528415435988,18005819385742305060478,10141310040097112953821,1116243061146480670883]
  phase_lower := by decide +kernel
  phase_upper := by decide +kernel
  accepted := by decide +kernel

def leaf0500 : Leaf 80 where
  rectangle := ⟨(8/25),(41/128),(355/512),(711/1024)⟩
  data := momentData0188
  roots := ![77670463049772571474,50327664179528415435988,18005819385742305060478,10141310040097112953821,1116243061146480670883]
  phase_lower := by decide +kernel
  phase_upper := by decide +kernel
  accepted := by decide +kernel

def leaf0501 : Leaf 80 where
  rectangle := ⟨(41/128),(513/1600),(709/1024),(355/512)⟩
  data := momentData0189
  roots := ![74824916081845334716,48545807330138234921568,17325181046661381765430,10499965804480069684453,1274628202608240770054]
  phase_lower := by decide +kernel
  phase_upper := by decide +kernel
  accepted := by decide +kernel

def leaf0502 : Leaf 80 where
  rectangle := ⟨(41/128),(513/1600),(177/256),(709/1024)⟩
  data := momentData0189
  roots := ![74824916081845334716,48545807330138234921568,17325181046661381765430,10499965804480069684453,1274628202608240770054]
  phase_lower := by decide +kernel
  phase_upper := by decide +kernel
  accepted := by decide +kernel

def leaf0503 : Leaf 80 where
  rectangle := ⟨(8/25),(41/128),(709/1024),(355/512)⟩
  data := momentData0189
  roots := ![75965662828315941385,48455912140624793636905,17275251784041059918773,10459116180209676244167,1268420019778518707629]
  phase_lower := by decide +kernel
  phase_upper := by decide +kernel
  accepted := by decide +kernel

def leaf0504 : Leaf 80 where
  rectangle := ⟨(8/25),(41/128),(177/256),(709/1024)⟩
  data := momentData0189
  roots := ![75965662828315941385,48455912140624793636905,17275251784041059918773,10459116180209676244167,1268420019778518707629]
  phase_lower := by decide +kernel
  phase_upper := by decide +kernel
  accepted := by decide +kernel

def leaf0505 : Leaf 80 where
  rectangle := ⟨(1027/3200),(257/800),(707/1024),(177/256)⟩
  data := momentData0191
  roots := ![73967903806622075433,48282907809330768316306,16143689924713692341054,10874805432725782664435,1519786341591808750290]
  phase_lower := by decide +kernel
  phase_upper := by decide +kernel
  accepted := by decide +kernel

def leaf0506 : Leaf 80 where
  rectangle := ⟨(1027/3200),(257/800),(353/512),(707/1024)⟩
  data := momentData0191
  roots := ![73967903806622075433,48282907809330768316306,16143689924713692341054,10874805432725782664435,1519786341591808750290]
  phase_lower := by decide +kernel
  phase_upper := by decide +kernel
  accepted := by decide +kernel

def leaf0507 : Leaf 80 where
  rectangle := ⟨(513/1600),(1027/3200),(707/1024),(177/256)⟩
  data := momentData0191
  roots := ![74805263858101429781,48193797254860243656171,16097337468838956795170,10832568735440947695279,1512398601067374466046]
  phase_lower := by decide +kernel
  phase_upper := by decide +kernel
  accepted := by decide +kernel

def leaf0508 : Leaf 80 where
  rectangle := ⟨(513/1600),(1027/3200),(353/512),(707/1024)⟩
  data := momentData0191
  roots := ![74805263858101429781,48193797254860243656171,16097337468838956795170,10832568735440947695279,1512398601067374466046]
  phase_lower := by decide +kernel
  phase_upper := by decide +kernel
  accepted := by decide +kernel

def leaf0509 : Leaf 80 where
  rectangle := ⟨(1027/3200),(257/800),(705/1024),(353/512)⟩
  data := momentData0191
  roots := ![73967903806622075433,48282907809330768316306,16143689924713692341054,10874805432725782664435,1519786341591808750290]
  phase_lower := by decide +kernel
  phase_upper := by decide +kernel
  accepted := by decide +kernel

def leaf0510 : Leaf 80 where
  rectangle := ⟨(1027/3200),(257/800),(11/16),(705/1024)⟩
  data := momentData0191
  roots := ![73967903806622075433,48282907809330768316306,16143689924713692341054,10874805432725782664435,1519786341591808750290]
  phase_lower := by decide +kernel
  phase_upper := by decide +kernel
  accepted := by decide +kernel

def leaf0511 : Leaf 80 where
  rectangle := ⟨(513/1600),(1027/3200),(705/1024),(353/512)⟩
  data := momentData0191
  roots := ![74805263858101429781,48193797254860243656171,16097337468838956795170,10832568735440947695279,1512398601067374466046]
  phase_lower := by decide +kernel
  phase_upper := by decide +kernel
  accepted := by decide +kernel

end Erdos513.Certificates.ArithmeticA2Data
