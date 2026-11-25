import Erdos513.Certificates.ArithmeticA2Moments03
import Erdos513.Certificates.ArithmeticA2Moments04

/- Original A2 integer rows with proposed endpoint enclosures. All proof
fields below are checked in the Lean kernel; no external computation is trusted. -/
set_option maxHeartbeats 0
set_option maxRecDepth 300000
set_option Elab.async false

namespace Erdos513.Certificates.ArithmeticA2Data
open ArithmeticA2Certificate ArithmeticRows EndpointInterval

def leaf0320 : Leaf 80 where
  rectangle := ⟨(8/25),(513/1600),(363/512),(91/128)⟩
  data := momentData0124
  roots := ![178032441363090947297,66869619997112829818449,19409497537683376604623,8093946794250350782568,803457782936231121089]
  phase_lower := by decide +kernel
  phase_upper := by decide +kernel
  accepted := by decide +kernel

def leaf0321 : Leaf 80 where
  rectangle := ⟨(8/25),(513/1600),(181/256),(363/512)⟩
  data := momentData0124
  roots := ![178032441363090947297,66869619997112829818449,19409497537683376604623,8093946794250350782568,803457782936231121089]
  phase_lower := by decide +kernel
  phase_upper := by decide +kernel
  accepted := by decide +kernel

def leaf0322 : Leaf 80 where
  rectangle := ⟨(513/1600),(257/800),(361/512),(181/256)⟩
  data := momentData0125
  roots := ![172974017102959837516,63028020728863509033418,19331930159597803113880,8658074030299996005085,726725814164292565923]
  phase_lower := by decide +kernel
  phase_upper := by decide +kernel
  accepted := by decide +kernel

def leaf0323 : Leaf 80 where
  rectangle := ⟨(1027/3200),(257/800),(45/64),(361/512)⟩
  data := momentData0126
  roots := ![85829178916784824607,62962577716975954593393,19343109630785764032025,8658470124273407210173,725997044469225162161]
  phase_lower := by decide +kernel
  phase_upper := by decide +kernel
  accepted := by decide +kernel

def leaf0324 : Leaf 80 where
  rectangle := ⟨(513/1600),(1027/3200),(45/64),(361/512)⟩
  data := momentData0126
  roots := ![87208689034088550001,62845589476043682596414,19287101903061807627145,8624838620711823241517,722458875237325530002]
  phase_lower := by decide +kernel
  phase_upper := by decide +kernel
  accepted := by decide +kernel

def leaf0325 : Leaf 80 where
  rectangle := ⟨(8/25),(513/1600),(361/512),(181/256)⟩
  data := momentData0124
  roots := ![178032441363090947297,66869619997112829818449,19409497537683376604623,8093946794250350782568,803457782936231121089]
  phase_lower := by decide +kernel
  phase_upper := by decide +kernel
  accepted := by decide +kernel

def leaf0326 : Leaf 80 where
  rectangle := ⟨(41/128),(513/1600),(45/64),(361/512)⟩
  data := momentData0127
  roots := ![86505421637622127362,62762710420327229092949,19230472101066639367655,8590307740244281030506,718370550091231532134]
  phase_lower := by decide +kernel
  phase_upper := by decide +kernel
  accepted := by decide +kernel

def leaf0327 : Leaf 80 where
  rectangle := ⟨(8/25),(41/128),(45/64),(361/512)⟩
  data := momentData0127
  roots := ![85806314296994518259,62645830924759972506927,19174679183341868175381,8556875893636358748359,714862872880039857350]
  phase_lower := by decide +kernel
  phase_upper := by decide +kernel
  accepted := by decide +kernel

def leaf0328 : Leaf 80 where
  rectangle := ⟨(519/1600),(13/40),(359/512),(45/64)⟩
  data := momentData0130
  roots := ![169285620194847804321,58620440105001952293656,19511974488516165379449,9840473879152216248904,918988303303199256482]
  phase_lower := by decide +kernel
  phase_upper := by decide +kernel
  accepted := by decide +kernel

def leaf0329 : Leaf 80 where
  rectangle := ⟨(519/1600),(13/40),(179/256),(359/512)⟩
  data := momentData0130
  roots := ![169285620194847804321,58620440105001952293656,19511974488516165379449,9840473879152216248904,918988303303199256482]
  phase_lower := by decide +kernel
  phase_upper := by decide +kernel
  accepted := by decide +kernel

def leaf0330 : Leaf 80 where
  rectangle := ⟨(259/800),(519/1600),(359/512),(45/64)⟩
  data := momentData0130
  roots := ![168793214430330965003,58406003833071059652693,19400599028417539082629,9765043218105942982737,910167274197896260679]
  phase_lower := by decide +kernel
  phase_upper := by decide +kernel
  accepted := by decide +kernel

def leaf0331 : Leaf 80 where
  rectangle := ⟨(259/800),(519/1600),(179/256),(359/512)⟩
  data := momentData0130
  roots := ![168793214430330965003,58406003833071059652693,19400599028417539082629,9765043218105942982737,910167274197896260679]
  phase_lower := by decide +kernel
  phase_upper := by decide +kernel
  accepted := by decide +kernel

def leaf0332 : Leaf 80 where
  rectangle := ⟨(519/1600),(13/40),(357/512),(179/256)⟩
  data := momentData0131
  roots := ![159430543893763032546,51612764778594326140999,18774401628682763200704,10757162927425814741371,1207676438857794686303]
  phase_lower := by decide +kernel
  phase_upper := by decide +kernel
  accepted := by decide +kernel

def leaf0333 : Leaf 80 where
  rectangle := ⟨(519/1600),(13/40),(89/128),(357/512)⟩
  data := momentData0131
  roots := ![159430543893763032546,51612764778594326140999,18774401628682763200704,10757162927425814741371,1207676438857794686303]
  phase_lower := by decide +kernel
  phase_upper := by decide +kernel
  accepted := by decide +kernel

def leaf0334 : Leaf 80 where
  rectangle := ⟨(259/800),(519/1600),(357/512),(179/256)⟩
  data := momentData0131
  roots := ![158064270350060824537,51424627632738009496059,18667556772489374855386,10674720141531183270593,1196095379405633278721]
  phase_lower := by decide +kernel
  phase_upper := by decide +kernel
  accepted := by decide +kernel

def leaf0335 : Leaf 80 where
  rectangle := ⟨(259/800),(519/1600),(89/128),(357/512)⟩
  data := momentData0132
  roots := ![106050795116584308979,51411732945871459432558,18661951597529752259861,10675898031612549459284,1196681633105023747929]
  phase_lower := by decide +kernel
  phase_upper := by decide +kernel
  accepted := by decide +kernel

def leaf0336 : Leaf 80 where
  rectangle := ⟨(517/1600),(259/800),(359/512),(45/64)⟩
  data := momentData0133
  roots := ![168637012999919101922,58154732658567389173495,19245816111528125711212,9696734129423995682553,904960284904728799982]
  phase_lower := by decide +kernel
  phase_upper := by decide +kernel
  accepted := by decide +kernel

def leaf0337 : Leaf 80 where
  rectangle := ⟨(517/1600),(259/800),(179/256),(359/512)⟩
  data := momentData0134
  roots := ![112833569489999274751,58093382982469496014924,19229943387706486178494,9701484577170033768510,907773254998043792766]
  phase_lower := by decide +kernel
  phase_upper := by decide +kernel
  accepted := by decide +kernel

def leaf0338 : Leaf 80 where
  rectangle := ⟨(129/400),(517/1600),(359/512),(45/64)⟩
  data := momentData0133
  roots := ![167069302532780994308,57941045410009175522728,19135527800938278935699,9622118041820447389349,896241027942254032952]
  phase_lower := by decide +kernel
  phase_upper := by decide +kernel
  accepted := by decide +kernel

def leaf0339 : Leaf 80 where
  rectangle := ⟨(1033/3200),(517/1600),(179/256),(359/512)⟩
  data := momentData0135
  roots := ![83858141503138978592,57910244746598151633821,19126644302350962739239,9623900357971594351216,897049129350498558590]
  phase_lower := by decide +kernel
  phase_upper := by decide +kernel
  accepted := by decide +kernel

def leaf0340 : Leaf 80 where
  rectangle := ⟨(129/400),(1033/3200),(179/256),(359/512)⟩
  data := momentData0135
  roots := ![83703528050612002643,57803593194110339249751,19071683625683163057645,9586747269445041888551,892711000301002249683]
  phase_lower := by decide +kernel
  phase_upper := by decide +kernel
  accepted := by decide +kernel

def leaf0341 : Leaf 80 where
  rectangle := ⟨(207/640),(259/800),(357/512),(179/256)⟩
  data := momentData0136
  roots := ![135573171090809315525,55117394292048146623499,17838207669416369193177,10281037851459540722022,1210095079897207149331]
  phase_lower := by decide +kernel
  phase_upper := by decide +kernel
  accepted := by decide +kernel

def leaf0342 : Leaf 80 where
  rectangle := ⟨(517/1600),(207/640),(357/512),(179/256)⟩
  data := momentData0136
  roots := ![81279487573241672269,55016100122247704216385,17787212403064086518636,10241418955145129510215,1204253214311096338168]
  phase_lower := by decide +kernel
  phase_upper := by decide +kernel
  accepted := by decide +kernel

def leaf0343 : Leaf 80 where
  rectangle := ⟨(207/640),(259/800),(89/128),(357/512)⟩
  data := momentData0137
  roots := ![78214748784044236271,51255831605765302317828,18562460951259560191366,10591067941304760624178,1183296376791066550262]
  phase_lower := by decide +kernel
  phase_upper := by decide +kernel
  accepted := by decide +kernel

def leaf0344 : Leaf 80 where
  rectangle := ⟨(517/1600),(207/640),(89/128),(357/512)⟩
  data := momentData0137
  roots := ![79590390482767499272,51161973550029293471259,18509382780705338597542,10550267394559439409026,1177590054279876872285]
  phase_lower := by decide +kernel
  phase_upper := by decide +kernel
  accepted := by decide +kernel

def leaf0345 : Leaf 80 where
  rectangle := ⟨(1033/3200),(517/1600),(357/512),(179/256)⟩
  data := momentData0136
  roots := ![80896168383734728895,54914879443334321119642,17736311492533084551678,10201914566939211794179,1198434019346015367871]
  phase_lower := by decide +kernel
  phase_upper := by decide +kernel
  accepted := by decide +kernel

def leaf0346 : Leaf 80 where
  rectangle := ⟨(129/400),(1033/3200),(715/1024),(179/256)⟩
  data := momentData0136
  roots := ![134719324024826173486,54813732348651197172434,17685504870059662882900,10162524466934706453915,1192637428028243375760]
  phase_lower := by decide +kernel
  phase_upper := by decide +kernel
  accepted := by decide +kernel

def leaf0347 : Leaf 80 where
  rectangle := ⟨(129/400),(1033/3200),(357/512),(715/1024)⟩
  data := momentData0136
  roots := ![134719324024826173486,54813732348651197172434,17685504870059662882900,10162524466934706453915,1192637428028243375760]
  phase_lower := by decide +kernel
  phase_upper := by decide +kernel
  accepted := by decide +kernel

def leaf0348 : Leaf 80 where
  rectangle := ⟨(1033/3200),(517/1600),(713/1024),(357/512)⟩
  data := momentData0138
  roots := ![78902640231902295089,51106089154432309577107,18464548967217332579099,10506870413783663313645,1170069891014207098320]
  phase_lower := by decide +kernel
  phase_upper := by decide +kernel
  accepted := by decide +kernel

def leaf0349 : Leaf 80 where
  rectangle := ⟨(1033/3200),(517/1600),(89/128),(713/1024)⟩
  data := momentData0138
  roots := ![78902640231902295089,51106089154432309577107,18464548967217332579099,10506870413783663313645,1170069891014207098320]
  phase_lower := by decide +kernel
  phase_upper := by decide +kernel
  accepted := by decide +kernel

def leaf0350 : Leaf 80 where
  rectangle := ⟨(129/400),(1033/3200),(713/1024),(357/512)⟩
  data := momentData0138
  roots := ![78245110076111017360,51012291157288288266529,18411643721016667658115,10466315678681215152116,1164416538676590300121]
  phase_lower := by decide +kernel
  phase_upper := by decide +kernel
  accepted := by decide +kernel

def leaf0351 : Leaf 80 where
  rectangle := ⟨(129/400),(1033/3200),(89/128),(713/1024)⟩
  data := momentData0138
  roots := ![78245110076111017360,51012291157288288266529,18411643721016667658115,10466315678681215152116,1164416538676590300121]
  phase_lower := by decide +kernel
  phase_upper := by decide +kernel
  accepted := by decide +kernel

def leaf0352 : Leaf 80 where
  rectangle := ⟨(519/1600),(13/40),(355/512),(89/128)⟩
  data := momentData0141
  roots := ![106575740096086803970,51458765601218575948954,18740692009627555948492,10767943714735095405702,1214097452160526584805]
  phase_lower := by decide +kernel
  phase_upper := by decide +kernel
  accepted := by decide +kernel

def leaf0353 : Leaf 80 where
  rectangle := ⟨(519/1600),(13/40),(177/256),(355/512)⟩
  data := momentData0142
  roots := ![103791251518794640515,49583799750632434630512,17990615479399955706577,11095494379989736590366,1373856315197562148416]
  phase_lower := by decide +kernel
  phase_upper := by decide +kernel
  accepted := by decide +kernel

def leaf0354 : Leaf 80 where
  rectangle := ⟨(1037/3200),(519/1600),(355/512),(89/128)⟩
  data := momentData0143
  roots := ![79494910963977700474,51303806471833291027075,18641340030462497176756,10682477684087640610854,1200504441335910438578]
  phase_lower := by decide +kernel
  phase_upper := by decide +kernel
  accepted := by decide +kernel

def leaf0355 : Leaf 80 where
  rectangle := ⟨(259/800),(1037/3200),(355/512),(89/128)⟩
  data := momentData0143
  roots := ![79094787877272518952,51210082738481240465841,18588145600230720205678,10641404580936217342050,1194726228839960257073]
  phase_lower := by decide +kernel
  phase_upper := by decide +kernel
  accepted := by decide +kernel

def leaf0356 : Leaf 80 where
  rectangle := ⟨(1037/3200),(519/1600),(177/256),(355/512)⟩
  data := momentData0144
  roots := ![77293274684339563135,49428875470777750880656,17893342742830226606610,11008868472435648885343,1359307562624633007666]
  phase_lower := by decide +kernel
  phase_upper := by decide +kernel
  accepted := by decide +kernel

def leaf0357 : Leaf 80 where
  rectangle := ⟨(259/800),(1037/3200),(177/256),(355/512)⟩
  data := momentData0144
  roots := ![77430604345709727143,49338597022393411710520,17842404108340606516127,10966535557890282711721,1352762720641757710390]
  phase_lower := by decide +kernel
  phase_upper := by decide +kernel
  accepted := by decide +kernel

def leaf0358 : Leaf 80 where
  rectangle := ⟨(519/1600),(13/40),(353/512),(177/256)⟩
  data := momentData0146
  roots := ![98863108878310050328,44204408639210343525699,18690853101219502918446,11569062825961298416324,1441513448810977154762]
  phase_lower := by decide +kernel
  phase_upper := by decide +kernel
  accepted := by decide +kernel

def leaf0359 : Leaf 80 where
  rectangle := ⟨(519/1600),(13/40),(11/16),(353/512)⟩
  data := momentData0146
  roots := ![98863108878310050328,44204408639210343525699,18690853101219502918446,11569062825961298416324,1441513448810977154762]
  phase_lower := by decide +kernel
  phase_upper := by decide +kernel
  accepted := by decide +kernel

def leaf0360 : Leaf 80 where
  rectangle := ⟨(1037/3200),(519/1600),(353/512),(177/256)⟩
  data := momentData0147
  roots := ![73851472969429995373,44073791977110420929363,18592211116335973983228,11477641114939792950668,1425878672444911392580]
  phase_lower := by decide +kernel
  phase_upper := by decide +kernel
  accepted := by decide +kernel

def leaf0361 : Leaf 80 where
  rectangle := ⟨(259/800),(1037/3200),(707/1024),(177/256)⟩
  data := momentData0147
  roots := ![73169211583627290307,43993772275332004474835,18539329198329227390018,11433517023279797055139,1419018154696528493702]
  phase_lower := by decide +kernel
  phase_upper := by decide +kernel
  accepted := by decide +kernel

def leaf0362 : Leaf 80 where
  rectangle := ⟨(259/800),(1037/3200),(353/512),(707/1024)⟩
  data := momentData0147
  roots := ![73169211583627290307,43993772275332004474835,18539329198329227390018,11433517023279797055139,1419018154696528493702]
  phase_lower := by decide +kernel
  phase_upper := by decide +kernel
  accepted := by decide +kernel

def leaf0363 : Leaf 80 where
  rectangle := ⟨(1037/3200),(519/1600),(11/16),(353/512)⟩
  data := momentData0147
  roots := ![73851472969429995373,44073791977110420929363,18592211116335973983228,11477641114939792950668,1425878672444911392580]
  phase_lower := by decide +kernel
  phase_upper := by decide +kernel
  accepted := by decide +kernel

def leaf0364 : Leaf 80 where
  rectangle := ⟨(259/800),(1037/3200),(705/1024),(353/512)⟩
  data := momentData0147
  roots := ![73169211583627290307,43993772275332004474835,18539329198329227390018,11433517023279797055139,1419018154696528493702]
  phase_lower := by decide +kernel
  phase_upper := by decide +kernel
  accepted := by decide +kernel

def leaf0365 : Leaf 80 where
  rectangle := ⟨(259/800),(1037/3200),(11/16),(705/1024)⟩
  data := momentData0147
  roots := ![73169211583627290307,43993772275332004474835,18539329198329227390018,11433517023279797055139,1419018154696528493702]
  phase_lower := by decide +kernel
  phase_upper := by decide +kernel
  accepted := by decide +kernel

def leaf0366 : Leaf 80 where
  rectangle := ⟨(207/640),(259/800),(711/1024),(89/128)⟩
  data := momentData0149
  roots := ![79147807054213336596,51157366347951551813058,18543414777334452552770,10597570079412443207523,1187041768788948926259]
  phase_lower := by decide +kernel
  phase_upper := by decide +kernel
  accepted := by decide +kernel

def leaf0367 : Leaf 80 where
  rectangle := ⟨(207/640),(259/800),(355/512),(711/1024)⟩
  data := momentData0149
  roots := ![79147807054213336596,51157366347951551813058,18543414777334452552770,10597570079412443207523,1187041768788948926259]
  phase_lower := by decide +kernel
  phase_upper := by decide +kernel
  accepted := by decide +kernel

def leaf0368 : Leaf 80 where
  rectangle := ⟨(517/1600),(207/640),(711/1024),(89/128)⟩
  data := momentData0149
  roots := ![78782752175615426967,51063696117881352973753,18490392625326285906731,10556744513758118393046,1181317425216699562666]
  phase_lower := by decide +kernel
  phase_upper := by decide +kernel
  accepted := by decide +kernel

def leaf0369 : Leaf 80 where
  rectangle := ⟨(517/1600),(207/640),(355/512),(711/1024)⟩
  data := momentData0149
  roots := ![78782752175615426967,51063696117881352973753,18490392625326285906731,10556744513758118393046,1181317425216699562666]
  phase_lower := by decide +kernel
  phase_upper := by decide +kernel
  accepted := by decide +kernel

def leaf0370 : Leaf 80 where
  rectangle := ⟨(207/640),(259/800),(709/1024),(355/512)⟩
  data := momentData0150
  roots := ![76944559054777360956,49282069775544316085130,17797720356386202959789,10922799643210621847299,1344885314186366553347]
  phase_lower := by decide +kernel
  phase_upper := by decide +kernel
  accepted := by decide +kernel

def leaf0371 : Leaf 80 where
  rectangle := ⟨(207/640),(259/800),(177/256),(709/1024)⟩
  data := momentData0150
  roots := ![76944559054777360956,49282069775544316085130,17797720356386202959789,10922799643210621847299,1344885314186366553347]
  phase_lower := by decide +kernel
  phase_upper := by decide +kernel
  accepted := by decide +kernel

def leaf0372 : Leaf 80 where
  rectangle := ⟨(517/1600),(207/640),(709/1024),(355/512)⟩
  data := momentData0150
  roots := ![77118496975096842459,49191852943429494748829,17746950774223213507717,10880716359967801996910,1338397539491639096060]
  phase_lower := by decide +kernel
  phase_upper := by decide +kernel
  accepted := by decide +kernel

def leaf0373 : Leaf 80 where
  rectangle := ⟨(517/1600),(207/640),(177/256),(709/1024)⟩
  data := momentData0150
  roots := ![77118496975096842459,49191852943429494748829,17746950774223213507717,10880716359967801996910,1338397539491639096060]
  phase_lower := by decide +kernel
  phase_upper := by decide +kernel
  accepted := by decide +kernel

def leaf0374 : Leaf 80 where
  rectangle := ⟨(1033/3200),(517/1600),(711/1024),(89/128)⟩
  data := momentData0148
  roots := ![79611827551559347187,50940791668915565815862,18431778903784378306063,10517924017858318765224,1176565798456051868349]
  phase_lower := by decide +kernel
  phase_upper := by decide +kernel
  accepted := by decide +kernel

def leaf0375 : Leaf 80 where
  rectangle := ⟨(1033/3200),(517/1600),(355/512),(711/1024)⟩
  data := momentData0148
  roots := ![79611827551559347187,50940791668915565815862,18431778903784378306063,10517924017858318765224,1176565798456051868349]
  phase_lower := by decide +kernel
  phase_upper := by decide +kernel
  accepted := by decide +kernel

def leaf0376 : Leaf 80 where
  rectangle := ⟨(129/400),(1033/3200),(711/1024),(89/128)⟩
  data := momentData0151
  roots := ![79052845796912201936,50916863119549544174329,18392980840430345265911,10472617777889572156134,1168041099588374962044]
  phase_lower := by decide +kernel
  phase_upper := by decide +kernel
  accepted := by decide +kernel

def leaf0377 : Leaf 80 where
  rectangle := ⟨(129/400),(1033/3200),(355/512),(711/1024)⟩
  data := momentData0151
  roots := ![79052845796912201936,50916863119549544174329,18392980840430345265911,10472617777889572156134,1168041099588374962044]
  phase_lower := by decide +kernel
  phase_upper := by decide +kernel
  accepted := by decide +kernel

def leaf0378 : Leaf 80 where
  rectangle := ⟨(1033/3200),(517/1600),(709/1024),(355/512)⟩
  data := momentData0152
  roots := ![76786399254889485951,49135297060869480535734,17702470249051435268930,10837217944458423810315,1330584445035237514154]
  phase_lower := by decide +kernel
  phase_upper := by decide +kernel
  accepted := by decide +kernel

def leaf0379 : Leaf 80 where
  rectangle := ⟨(1033/3200),(517/1600),(177/256),(709/1024)⟩
  data := momentData0152
  roots := ![76786399254889485951,49135297060869480535734,17702470249051435268930,10837217944458423810315,1330584445035237514154]
  phase_lower := by decide +kernel
  phase_upper := by decide +kernel
  accepted := by decide +kernel

def leaf0380 : Leaf 80 where
  rectangle := ⟨(129/400),(1033/3200),(709/1024),(355/512)⟩
  data := momentData0152
  roots := ![76622348466496070284,49045142382005501982546,17651869389994784331114,10795383386039396368085,1324153368324324832827]
  phase_lower := by decide +kernel
  phase_upper := by decide +kernel
  accepted := by decide +kernel

def leaf0381 : Leaf 80 where
  rectangle := ⟨(129/400),(1033/3200),(177/256),(709/1024)⟩
  data := momentData0152
  roots := ![76622348466496070284,49045142382005501982546,17651869389994784331114,10795383386039396368085,1324153368324324832827]
  phase_lower := by decide +kernel
  phase_upper := by decide +kernel
  accepted := by decide +kernel

def leaf0382 : Leaf 80 where
  rectangle := ⟨(207/640),(259/800),(707/1024),(177/256)⟩
  data := momentData0154
  roots := ![73174346694828272255,43956009993068855359237,18494258834260550580107,11386792765247735431203,1410353714177734826830]
  phase_lower := by decide +kernel
  phase_upper := by decide +kernel
  accepted := by decide +kernel

def leaf0383 : Leaf 80 where
  rectangle := ⟨(207/640),(259/800),(353/512),(707/1024)⟩
  data := momentData0154
  roots := ![73174346694828272255,43956009993068855359237,18494258834260550580107,11386792765247735431203,1410353714177734826830]
  phase_lower := by decide +kernel
  phase_upper := by decide +kernel
  accepted := by decide +kernel

end Erdos513.Certificates.ArithmeticA2Data
