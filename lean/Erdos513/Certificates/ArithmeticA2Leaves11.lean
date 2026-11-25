import Erdos513.Certificates.ArithmeticA2Moments07
import Erdos513.Certificates.ArithmeticA2Moments08

/- Original A2 integer rows with proposed endpoint enclosures. All proof
fields below are checked in the Lean kernel; no external computation is trusted. -/
set_option maxHeartbeats 0
set_option maxRecDepth 300000
set_option Elab.async false

namespace Erdos513.Certificates.ArithmeticA2Data
open ArithmeticA2Certificate ArithmeticRows EndpointInterval

def leaf0704 : Leaf 80 where
  rectangle := ⟨(259/800),(1037/3200),(349/512),(699/1024)⟩
  data := momentData0250
  roots := ![66396034160051889424,36410144413290895947005,19149713655149479154359,12105943996863019753165,1576969127585882781657]
  phase_lower := by decide +kernel
  phase_upper := by decide +kernel
  accepted := by decide +kernel

def leaf0705 : Leaf 80 where
  rectangle := ⟨(1037/3200),(519/1600),(87/128),(349/512)⟩
  data := momentData0250
  roots := ![68095793568134620594,36475585904460548954329,19204180153715271781865,12152657434655137916537,1584591958135836512094]
  phase_lower := by decide +kernel
  phase_upper := by decide +kernel
  accepted := by decide +kernel

def leaf0706 : Leaf 80 where
  rectangle := ⟨(259/800),(1037/3200),(87/128),(349/512)⟩
  data := momentData0250
  roots := ![66396034160051889424,36410144413290895947005,19149713655149479154359,12105943996863019753165,1576969127585882781657]
  phase_lower := by decide +kernel
  phase_upper := by decide +kernel
  accepted := by decide +kernel

def leaf0707 : Leaf 80 where
  rectangle := ⟨(207/640),(259/800),(703/1024),(11/16)⟩
  data := momentData0252
  roots := ![73393565906948410106,43723333045155423930306,18470252555665445608505,11399555321176710776599,1418107921102299046991]
  phase_lower := by decide +kernel
  phase_upper := by decide +kernel
  accepted := by decide +kernel

def leaf0708 : Leaf 80 where
  rectangle := ⟨(207/640),(259/800),(351/512),(703/1024)⟩
  data := momentData0252
  roots := ![73393565906948410106,43723333045155423930306,18470252555665445608505,11399555321176710776599,1418107921102299046991]
  phase_lower := by decide +kernel
  phase_upper := by decide +kernel
  accepted := by decide +kernel

def leaf0709 : Leaf 80 where
  rectangle := ⟨(517/1600),(207/640),(703/1024),(11/16)⟩
  data := momentData0252
  roots := ![73279004351836836340,43643785679286057738031,18417612445912222421144,11355646612930196302142,1411271771663906644581]
  phase_lower := by decide +kernel
  phase_upper := by decide +kernel
  accepted := by decide +kernel

def leaf0710 : Leaf 80 where
  rectangle := ⟨(517/1600),(207/640),(351/512),(703/1024)⟩
  data := momentData0252
  roots := ![73279004351836836340,43643785679286057738031,18417612445912222421144,11355646612930196302142,1411271771663906644581]
  phase_lower := by decide +kernel
  phase_upper := by decide +kernel
  accepted := by decide +kernel

def leaf0711 : Leaf 80 where
  rectangle := ⟨(207/640),(259/800),(701/1024),(351/512)⟩
  data := momentData0252
  roots := ![73393565906948410106,43723333045155423930306,18470252555665445608505,11399555321176710776599,1418107921102299046991]
  phase_lower := by decide +kernel
  phase_upper := by decide +kernel
  accepted := by decide +kernel

def leaf0712 : Leaf 80 where
  rectangle := ⟨(207/640),(259/800),(175/256),(701/1024)⟩
  data := momentData0252
  roots := ![73393565906948410106,43723333045155423930306,18470252555665445608505,11399555321176710776599,1418107921102299046991]
  phase_lower := by decide +kernel
  phase_upper := by decide +kernel
  accepted := by decide +kernel

def leaf0713 : Leaf 80 where
  rectangle := ⟨(517/1600),(207/640),(701/1024),(351/512)⟩
  data := momentData0252
  roots := ![73279004351836836340,43643785679286057738031,18417612445912222421144,11355646612930196302142,1411271771663906644581]
  phase_lower := by decide +kernel
  phase_upper := by decide +kernel
  accepted := by decide +kernel

def leaf0714 : Leaf 80 where
  rectangle := ⟨(517/1600),(207/640),(175/256),(701/1024)⟩
  data := momentData0252
  roots := ![73279004351836836340,43643785679286057738031,18417612445912222421144,11355646612930196302142,1411271771663906644581]
  phase_lower := by decide +kernel
  phase_upper := by decide +kernel
  accepted := by decide +kernel

def leaf0715 : Leaf 80 where
  rectangle := ⟨(1033/3200),(517/1600),(703/1024),(11/16)⟩
  data := momentData0253
  roots := ![72896962003850577064,43604593553859635544737,18373199403034361139896,11309159719304372019125,1402655123697121032937]
  phase_lower := by decide +kernel
  phase_upper := by decide +kernel
  accepted := by decide +kernel

def leaf0716 : Leaf 80 where
  rectangle := ⟨(1033/3200),(517/1600),(351/512),(703/1024)⟩
  data := momentData0253
  roots := ![72896962003850577064,43604593553859635544737,18373199403034361139896,11309159719304372019125,1402655123697121032937]
  phase_lower := by decide +kernel
  phase_upper := by decide +kernel
  accepted := by decide +kernel

def leaf0717 : Leaf 80 where
  rectangle := ⟨(129/400),(1033/3200),(703/1024),(11/16)⟩
  data := momentData0253
  roots := ![73154982892680975539,43525075455449000130998,18320728290483666325199,11265514595729137462938,1395880481226918922909]
  phase_lower := by decide +kernel
  phase_upper := by decide +kernel
  accepted := by decide +kernel

def leaf0718 : Leaf 80 where
  rectangle := ⟨(129/400),(1033/3200),(351/512),(703/1024)⟩
  data := momentData0253
  roots := ![73154982892680975539,43525075455449000130998,18320728290483666325199,11265514595729137462938,1395880481226918922909]
  phase_lower := by decide +kernel
  phase_upper := by decide +kernel
  accepted := by decide +kernel

def leaf0719 : Leaf 80 where
  rectangle := ⟨(1033/3200),(517/1600),(701/1024),(351/512)⟩
  data := momentData0253
  roots := ![72896962003850577064,43604593553859635544737,18373199403034361139896,11309159719304372019125,1402655123697121032937]
  phase_lower := by decide +kernel
  phase_upper := by decide +kernel
  accepted := by decide +kernel

def leaf0720 : Leaf 80 where
  rectangle := ⟨(1033/3200),(517/1600),(175/256),(701/1024)⟩
  data := momentData0253
  roots := ![72896962003850577064,43604593553859635544737,18373199403034361139896,11309159719304372019125,1402655123697121032937]
  phase_lower := by decide +kernel
  phase_upper := by decide +kernel
  accepted := by decide +kernel

def leaf0721 : Leaf 80 where
  rectangle := ⟨(129/400),(1033/3200),(701/1024),(351/512)⟩
  data := momentData0253
  roots := ![73154982892680975539,43525075455449000130998,18320728290483666325199,11265514595729137462938,1395880481226918922909]
  phase_lower := by decide +kernel
  phase_upper := by decide +kernel
  accepted := by decide +kernel

def leaf0722 : Leaf 80 where
  rectangle := ⟨(129/400),(1033/3200),(175/256),(701/1024)⟩
  data := momentData0253
  roots := ![73154982892680975539,43525075455449000130998,18320728290483666325199,11265514595729137462938,1395880481226918922909]
  phase_lower := by decide +kernel
  phase_upper := by decide +kernel
  accepted := by decide +kernel

def leaf0723 : Leaf 80 where
  rectangle := ⟨(207/640),(259/800),(699/1024),(175/256)⟩
  data := momentData0254
  roots := ![67976981789047766608,36389787880884232494073,19100877449873175334856,12056803166227328154833,1567601397111610967961]
  phase_lower := by decide +kernel
  phase_upper := by decide +kernel
  accepted := by decide +kernel

def leaf0724 : Leaf 80 where
  rectangle := ⟨(207/640),(259/800),(349/512),(699/1024)⟩
  data := momentData0254
  roots := ![67976981789047766608,36389787880884232494073,19100877449873175334856,12056803166227328154833,1567601397111610967961]
  phase_lower := by decide +kernel
  phase_upper := by decide +kernel
  accepted := by decide +kernel

def leaf0725 : Leaf 80 where
  rectangle := ⟨(517/1600),(207/640),(699/1024),(175/256)⟩
  data := momentData0251
  roots := ![70830922109070718986,40962066945080441308639,17616597077108275181823,11806334917720708258187,1609824773263412846477]
  phase_lower := by decide +kernel
  phase_upper := by decide +kernel
  accepted := by decide +kernel

def leaf0726 : Leaf 80 where
  rectangle := ⟨(517/1600),(207/640),(349/512),(699/1024)⟩
  data := momentData0251
  roots := ![70830922109070718986,40962066945080441308639,17616597077108275181823,11806334917720708258187,1609824773263412846477]
  phase_lower := by decide +kernel
  phase_upper := by decide +kernel
  accepted := by decide +kernel

def leaf0727 : Leaf 80 where
  rectangle := ⟨(207/640),(259/800),(697/1024),(349/512)⟩
  data := momentData0254
  roots := ![67976981789047766608,36389787880884232494073,19100877449873175334856,12056803166227328154833,1567601397111610967961]
  phase_lower := by decide +kernel
  phase_upper := by decide +kernel
  accepted := by decide +kernel

def leaf0728 : Leaf 80 where
  rectangle := ⟨(207/640),(259/800),(87/128),(697/1024)⟩
  data := momentData0254
  roots := ![67976981789047766608,36389787880884232494073,19100877449873175334856,12056803166227328154833,1567601397111610967961]
  phase_lower := by decide +kernel
  phase_upper := by decide +kernel
  accepted := by decide +kernel

def leaf0729 : Leaf 80 where
  rectangle := ⟨(517/1600),(207/640),(697/1024),(349/512)⟩
  data := momentData0254
  roots := ![65944512436745087481,36324338331592070738691,19046591664443772245385,12010368279371844615541,1560045832125292375929]
  phase_lower := by decide +kernel
  phase_upper := by decide +kernel
  accepted := by decide +kernel

def leaf0730 : Leaf 80 where
  rectangle := ⟨(517/1600),(207/640),(87/128),(697/1024)⟩
  data := momentData0254
  roots := ![65944512436745087481,36324338331592070738691,19046591664443772245385,12010368279371844615541,1560045832125292375929]
  phase_lower := by decide +kernel
  phase_upper := by decide +kernel
  accepted := by decide +kernel

def leaf0731 : Leaf 80 where
  rectangle := ⟨(1033/3200),(517/1600),(699/1024),(175/256)⟩
  data := momentData0251
  roots := ![68641972217405265091,40887563839654616163253,17566542539995825689320,11760805072950548204327,1602052984639926548480]
  phase_lower := by decide +kernel
  phase_upper := by decide +kernel
  accepted := by decide +kernel

def leaf0732 : Leaf 80 where
  rectangle := ⟨(1033/3200),(517/1600),(349/512),(699/1024)⟩
  data := momentData0251
  roots := ![68641972217405265091,40887563839654616163253,17566542539995825689320,11760805072950548204327,1602052984639926548480]
  phase_lower := by decide +kernel
  phase_upper := by decide +kernel
  accepted := by decide +kernel

def leaf0733 : Leaf 80 where
  rectangle := ⟨(129/400),(1033/3200),(699/1024),(175/256)⟩
  data := momentData0253
  roots := ![73154982892680975539,43525075455449000130998,18320728290483666325199,11265514595729137462938,1395880481226918922909]
  phase_lower := by decide +kernel
  phase_upper := by decide +kernel
  accepted := by decide +kernel

def leaf0734 : Leaf 80 where
  rectangle := ⟨(129/400),(1033/3200),(349/512),(699/1024)⟩
  data := momentData0253
  roots := ![73154982892680975539,43525075455449000130998,18320728290483666325199,11265514595729137462938,1395880481226918922909]
  phase_lower := by decide +kernel
  phase_upper := by decide +kernel
  accepted := by decide +kernel

def leaf0735 : Leaf 80 where
  rectangle := ⟨(1033/3200),(517/1600),(697/1024),(349/512)⟩
  data := momentData0251
  roots := ![68641972217405265091,40887563839654616163253,17566542539995825689320,11760805072950548204327,1602052984639926548480]
  phase_lower := by decide +kernel
  phase_upper := by decide +kernel
  accepted := by decide +kernel

def leaf0736 : Leaf 80 where
  rectangle := ⟨(1033/3200),(517/1600),(87/128),(697/1024)⟩
  data := momentData0251
  roots := ![68641972217405265091,40887563839654616163253,17566542539995825689320,11760805072950548204327,1602052984639926548480]
  phase_lower := by decide +kernel
  phase_upper := by decide +kernel
  accepted := by decide +kernel

def leaf0737 : Leaf 80 where
  rectangle := ⟨(129/400),(1033/3200),(697/1024),(349/512)⟩
  data := momentData0251
  roots := ![114931737757562122420,40813110642346467344216,17516578267855394046271,11715406853660997304255,1594311307772928513007]
  phase_lower := by decide +kernel
  phase_upper := by decide +kernel
  accepted := by decide +kernel

def leaf0738 : Leaf 80 where
  rectangle := ⟨(129/400),(1033/3200),(87/128),(697/1024)⟩
  data := momentData0251
  roots := ![114931737757562122420,40813110642346467344216,17516578267855394046271,11715406853660997304255,1594311307772928513007]
  phase_lower := by decide +kernel
  phase_upper := by decide +kernel
  accepted := by decide +kernel

def leaf0739 : Leaf 80 where
  rectangle := ⟨(519/1600),(13/40),(347/512),(87/128)⟩
  data := momentData0256
  roots := ![84889561772209736107,30932857065788325935545,20799473840788776912660,12493976236423553474082,1582101463277054972210]
  phase_lower := by decide +kernel
  phase_upper := by decide +kernel
  accepted := by decide +kernel

def leaf0740 : Leaf 80 where
  rectangle := ⟨(519/1600),(13/40),(173/256),(347/512)⟩
  data := momentData0255
  roots := ![127251790657781747350,30838854106154931552385,20825683700307676617855,12496035815854917679821,1582519233108144699770]
  phase_lower := by decide +kernel
  phase_upper := by decide +kernel
  accepted := by decide +kernel

def leaf0741 : Leaf 80 where
  rectangle := ⟨(1037/3200),(519/1600),(347/512),(87/128)⟩
  data := momentData0254
  roots := ![157776337752741662551,36520807885652139951790,19209744014491412994373,12150075882360716409060,1582800444105285931246]
  phase_lower := by decide +kernel
  phase_upper := by decide +kernel
  accepted := by decide +kernel

def leaf0742 : Leaf 80 where
  rectangle := ⟨(259/800),(1037/3200),(347/512),(87/128)⟩
  data := momentData0254
  roots := ![112811747992983323804,36455277761099848537175,19155261547591511652340,12103372281915216799344,1575186239324673373267]
  phase_lower := by decide +kernel
  phase_upper := by decide +kernel
  accepted := by decide +kernel

def leaf0743 : Leaf 80 where
  rectangle := ⟨(259/800),(519/1600),(173/256),(347/512)⟩
  data := momentData0254
  roots := ![180095342089117054698,36528816631754290898042,19211564316436082047676,12150165778018243522290,1582800444105285931246]
  phase_lower := by decide +kernel
  phase_upper := by decide +kernel
  accepted := by decide +kernel

def leaf0744 : Leaf 80 where
  rectangle := ⟨(519/1600),(13/40),(345/512),(173/256)⟩
  data := momentData0256
  roots := ![84889561772209736107,30932857065788325935545,20799473840788776912660,12493976236423553474082,1582101463277054972210]
  phase_lower := by decide +kernel
  phase_upper := by decide +kernel
  accepted := by decide +kernel

def leaf0745 : Leaf 80 where
  rectangle := ⟨(519/1600),(13/40),(43/64),(345/512)⟩
  data := momentData0256
  roots := ![84889561772209736107,30932857065788325935545,20799473840788776912660,12493976236423553474082,1582101463277054972210]
  phase_lower := by decide +kernel
  phase_upper := by decide +kernel
  accepted := by decide +kernel

def leaf0746 : Leaf 80 where
  rectangle := ⟨(259/800),(519/1600),(345/512),(173/256)⟩
  data := momentData0257
  roots := ![125158304226530843332,30414966387563551370769,20791388315010461947881,12402922829136727315318,1569120588310242173665]
  phase_lower := by decide +kernel
  phase_upper := by decide +kernel
  accepted := by decide +kernel

def leaf0747 : Leaf 80 where
  rectangle := ⟨(259/800),(519/1600),(43/64),(345/512)⟩
  data := momentData0257
  roots := ![125158304226530843332,30414966387563551370769,20791388315010461947881,12402922829136727315318,1569120588310242173665]
  phase_lower := by decide +kernel
  phase_upper := by decide +kernel
  accepted := by decide +kernel

def leaf0748 : Leaf 80 where
  rectangle := ⟨(207/640),(259/800),(347/512),(87/128)⟩
  data := momentData0254
  roots := ![67976981789047766608,36389787880884232494073,19100877449873175334856,12056803166227328154833,1567601397111610967961]
  phase_lower := by decide +kernel
  phase_upper := by decide +kernel
  accepted := by decide +kernel

def leaf0749 : Leaf 80 where
  rectangle := ⟨(517/1600),(207/640),(347/512),(87/128)⟩
  data := momentData0254
  roots := ![65944512436745087481,36324338331592070738691,19046591664443772245385,12010368279371844615541,1560045832125292375929]
  phase_lower := by decide +kernel
  phase_upper := by decide +kernel
  accepted := by decide +kernel

def leaf0750 : Leaf 80 where
  rectangle := ⟨(517/1600),(259/800),(173/256),(347/512)⟩
  data := momentData0254
  roots := ![90295828636849806894,36397735738852652967279,19102676841540597636969,12056891684106043491479,1567601397111610967961]
  phase_lower := by decide +kernel
  phase_upper := by decide +kernel
  accepted := by decide +kernel

def leaf0751 : Leaf 80 where
  rectangle := ⟨(1033/3200),(517/1600),(695/1024),(87/128)⟩
  data := momentData0254
  roots := ![110391089108157617580,36258929199656293110857,18992404134229847233656,11964067365648088012398,1552519459193746489027]
  phase_lower := by decide +kernel
  phase_upper := by decide +kernel
  accepted := by decide +kernel

def leaf0752 : Leaf 80 where
  rectangle := ⟨(1033/3200),(517/1600),(347/512),(695/1024)⟩
  data := momentData0254
  roots := ![110391089108157617580,36258929199656293110857,18992404134229847233656,11964067365648088012398,1552519459193746489027]
  phase_lower := by decide +kernel
  phase_upper := by decide +kernel
  accepted := by decide +kernel

def leaf0753 : Leaf 80 where
  rectangle := ⟨(129/400),(1033/3200),(695/1024),(87/128)⟩
  data := momentData0254
  roots := ![154708718677831329956,36193560571356054756087,18938314801977624923171,11917900169580037113740,1545022193313640258042]
  phase_lower := by decide +kernel
  phase_upper := by decide +kernel
  accepted := by decide +kernel

def leaf0754 : Leaf 80 where
  rectangle := ⟨(129/400),(1033/3200),(347/512),(695/1024)⟩
  data := momentData0254
  roots := ![154708718677831329956,36193560571356054756087,18938314801977624923171,11917900169580037113740,1545022193313640258042]
  phase_lower := by decide +kernel
  phase_upper := by decide +kernel
  accepted := by decide +kernel

def leaf0755 : Leaf 80 where
  rectangle := ⟨(1033/3200),(517/1600),(693/1024),(347/512)⟩
  data := momentData0254
  roots := ![110391089108157617580,36258929199656293110857,18992404134229847233656,11964067365648088012398,1552519459193746489027]
  phase_lower := by decide +kernel
  phase_upper := by decide +kernel
  accepted := by decide +kernel

def leaf0756 : Leaf 80 where
  rectangle := ⟨(1033/3200),(517/1600),(173/256),(693/1024)⟩
  data := momentData0254
  roots := ![110391089108157617580,36258929199656293110857,18992404134229847233656,11964067365648088012398,1552519459193746489027]
  phase_lower := by decide +kernel
  phase_upper := by decide +kernel
  accepted := by decide +kernel

def leaf0757 : Leaf 80 where
  rectangle := ⟨(129/400),(1033/3200),(693/1024),(347/512)⟩
  data := momentData0254
  roots := ![154708718677831329956,36193560571356054756087,18938314801977624923171,11917900169580037113740,1545022193313640258042]
  phase_lower := by decide +kernel
  phase_upper := by decide +kernel
  accepted := by decide +kernel

def leaf0758 : Leaf 80 where
  rectangle := ⟨(129/400),(1033/3200),(173/256),(693/1024)⟩
  data := momentData0254
  roots := ![154708718677831329956,36193560571356054756087,18938314801977624923171,11917900169580037113740,1545022193313640258042]
  phase_lower := by decide +kernel
  phase_upper := by decide +kernel
  accepted := by decide +kernel

def leaf0759 : Leaf 80 where
  rectangle := ⟨(517/1600),(259/800),(345/512),(173/256)⟩
  data := momentData0258
  roots := ![126008679604326843782,30340872343070591177323,20673997499561577514372,12309850558254531518822,1553118588551971958814]
  phase_lower := by decide +kernel
  phase_upper := by decide +kernel
  accepted := by decide +kernel

def leaf0760 : Leaf 80 where
  rectangle := ⟨(517/1600),(259/800),(43/64),(345/512)⟩
  data := momentData0258
  roots := ![126008679604326843782,30340872343070591177323,20673997499561577514372,12309850558254531518822,1553118588551971958814]
  phase_lower := by decide +kernel
  phase_upper := by decide +kernel
  accepted := by decide +kernel

def leaf0761 : Leaf 80 where
  rectangle := ⟨(1033/3200),(517/1600),(345/512),(173/256)⟩
  data := momentData0259
  roots := ![62542609707510468230,30333172889958223361699,20529374484337104406141,12214151682324466153894,1537324571703008195169]
  phase_lower := by decide +kernel
  phase_upper := by decide +kernel
  accepted := by decide +kernel

def leaf0762 : Leaf 80 where
  rectangle := ⟨(129/400),(1033/3200),(691/1024),(173/256)⟩
  data := momentData0259
  roots := ![62282319421872145193,30279452515680956840071,20470880626039640675614,12167031085827473042793,1529904646497413074240]
  phase_lower := by decide +kernel
  phase_upper := by decide +kernel
  accepted := by decide +kernel

def leaf0763 : Leaf 80 where
  rectangle := ⟨(129/400),(1033/3200),(345/512),(691/1024)⟩
  data := momentData0259
  roots := ![62282319421872145193,30279452515680956840071,20470880626039640675614,12167031085827473042793,1529904646497413074240]
  phase_lower := by decide +kernel
  phase_upper := by decide +kernel
  accepted := by decide +kernel

def leaf0764 : Leaf 80 where
  rectangle := ⟨(129/400),(517/1600),(43/64),(345/512)⟩
  data := momentData0258
  roots := ![124106194263884320940,30233699995870993536354,20556522169120478772972,12215191000493681437856,1538184015821260509388]
  phase_lower := by decide +kernel
  phase_upper := by decide +kernel
  accepted := by decide +kernel

def leaf0765 : Leaf 80 where
  rectangle := ⟨(1031/3200),(129/400),(703/1024),(11/16)⟩
  data := momentData0262
  roots := ![72718899535543084288,43485451683691472348390,18276541533580349708202,11219317897340106800697,1387340729135422759034]
  phase_lower := by decide +kernel
  phase_upper := by decide +kernel
  accepted := by decide +kernel

def leaf0766 : Leaf 80 where
  rectangle := ⟨(1031/3200),(129/400),(351/512),(703/1024)⟩
  data := momentData0262
  roots := ![72718899535543084288,43485451683691472348390,18276541533580349708202,11219317897340106800697,1387340729135422759034]
  phase_lower := by decide +kernel
  phase_upper := by decide +kernel
  accepted := by decide +kernel

def leaf0767 : Leaf 80 where
  rectangle := ⟨(103/320),(1031/3200),(703/1024),(11/16)⟩
  data := momentData0262
  roots := ![72718029343409931013,43405964118774157732811,18224239045480866262938,11175935248838714968160,1380627159704263602788]
  phase_lower := by decide +kernel
  phase_upper := by decide +kernel
  accepted := by decide +kernel

end Erdos513.Certificates.ArithmeticA2Data
