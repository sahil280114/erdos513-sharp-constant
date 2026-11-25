import Erdos513.Certificates.ArithmeticA8Moments00

/- Original A8 rows, Howe--Huffman--Kohlmeyer--Kruer, Hexagon 2611.00583v1.
AI-assisted certificate generation. Every proof field is kernel checked;
the external arithmetic only proposes witnesses. -/
set_option maxHeartbeats 0
set_option maxRecDepth 300000
set_option Elab.async false

namespace Erdos513.Certificates.ArithmeticA8Data
open ArithmeticA6Certificate ArithmeticRows EndpointInterval
open ArithmeticGroupedMoments

def leaf0640 : Leaf 80 where
  rectangle := ⟨(509/1600),(51/160),(1097/1600),(2199/3200)⟩
  data := momentData0005
  roots := ![247342695208168086840,2611698318382335485,631111012710314263000,22382628332834311778,12091143140510978999]
  phase_lower := by decide +kernel
  phase_upper := by decide +kernel
  accepted := by decide +kernel

def leaf0641 : Leaf 80 where
  rectangle := ⟨(509/1600),(51/160),(2199/3200),(551/800)⟩
  data := momentData0005
  roots := ![275469713438060005570,2729436853791759722,631081034935290546098,22382628332834311778,12091143140510978999]
  phase_lower := by decide +kernel
  phase_upper := by decide +kernel
  accepted := by decide +kernel

def leaf0642 : Leaf 80 where
  rectangle := ⟨(127/400),(509/1600),(2199/3200),(551/800)⟩
  data := momentData0005
  roots := ![304089747576985367002,2407240104698559698,631020903662585433386,22382688831188477314,12091142735496221688]
  phase_lower := by decide +kernel
  phase_upper := by decide +kernel
  accepted := by decide +kernel

def leaf0643 : Leaf 80 where
  rectangle := ⟨(127/400),(509/1600),(1097/1600),(2199/3200)⟩
  data := momentData0005
  roots := ![275629354018895879116,2309776955656052621,631050876459042803159,22382688831188477314,12091142735496221688]
  phase_lower := by decide +kernel
  phase_upper := by decide +kernel
  accepted := by decide +kernel

def leaf0644 : Leaf 80 where
  rectangle := ⟨(509/1600),(51/160),(273/400),(1097/1600)⟩
  data := momentData0005
  roots := ![278216824054774198714,2511740011846068773,637602329165072018026,22382628332834311778,12091143140510978999]
  phase_lower := by decide +kernel
  phase_upper := by decide +kernel
  accepted := by decide +kernel

def leaf0645 : Leaf 80 where
  rectangle := ⟨(127/400),(509/1600),(2189/3200),(1097/1600)⟩
  data := momentData0005
  roots := ![247599470962108713154,2212079580028883750,631080379823916963823,22382688831188477314,12091142735496221688]
  phase_lower := by decide +kernel
  phase_upper := by decide +kernel
  accepted := by decide +kernel

def leaf0646 : Leaf 80 where
  rectangle := ⟨(127/400),(509/1600),(273/400),(2189/3200)⟩
  data := momentData0005
  roots := ![220002644959973841670,2114151466612032580,631109404360673302155,22382688831188477314,12091142735496221688]
  phase_lower := by decide +kernel
  phase_upper := by decide +kernel
  accepted := by decide +kernel

def leaf0647 : Leaf 80 where
  rectangle := ⟨(253/800),(127/400),(1107/1600),(139/200)⟩
  data := momentData0006
  roots := ![1063828164904547314338,-491518853010333667,116142832164030297,175009582185885881351,29566506943144954254]
  phase_lower := by decide +kernel
  phase_upper := by decide +kernel
  accepted := by decide +kernel

def leaf0648 : Leaf 80 where
  rectangle := ⟨(253/800),(127/400),(551/800),(2209/3200)⟩
  data := momentData0006
  roots := ![1074743331079673201624,-507329015878261445,116771012631600397,175009582185885881351,29566506943144954254]
  phase_lower := by decide +kernel
  phase_upper := by decide +kernel
  accepted := by decide +kernel

def leaf0649 : Leaf 80 where
  rectangle := ⟨(253/800),(127/400),(2209/3200),(1107/1600)⟩
  data := momentData0006
  roots := ![1003289921281270427876,-502694255542182928,116082153663527957,175009582185885881351,29566506943144954254]
  phase_lower := by decide +kernel
  phase_upper := by decide +kernel
  accepted := by decide +kernel

def leaf0650 : Leaf 80 where
  rectangle := ⟨(63/200),(253/800),(1107/1600),(139/200)⟩
  data := momentData0006
  roots := ![1029185602453845922444,1094685994906629726,91848167919198722,175009872080237544380,29566506451618311850]
  phase_lower := by decide +kernel
  phase_upper := by decide +kernel
  accepted := by decide +kernel

def leaf0651 : Leaf 80 where
  rectangle := ⟨(101/320),(253/800),(2209/3200),(1107/1600)⟩
  data := momentData0006
  roots := ![911194464060071973335,-246716160220303990,74020593213342529,175009685800316684438,29566506451618311850]
  phase_lower := by decide +kernel
  phase_upper := by decide +kernel
  accepted := by decide +kernel

def leaf0652 : Leaf 80 where
  rectangle := ⟨(101/320),(253/800),(551/800),(2209/3200)⟩
  data := momentData0006
  roots := ![981726104874361625335,-249092068169802884,74314859138794762,175009685800316684438,29566506451618311850]
  phase_lower := by decide +kernel
  phase_upper := by decide +kernel
  accepted := by decide +kernel

def leaf0653 : Leaf 80 where
  rectangle := ⟨(63/200),(101/320),(2209/3200),(1107/1600)⟩
  data := momentData0006
  roots := ![893530575962766181157,575238550272041503,61959504149750966,175009830502960967882,29566506209471480860]
  phase_lower := by decide +kernel
  phase_upper := by decide +kernel
  accepted := by decide +kernel

def leaf0654 : Leaf 80 where
  rectangle := ⟨(63/200),(101/320),(551/800),(2209/3200)⟩
  data := momentData0006
  roots := ![963497211513383276724,568120533886457800,61893674102629584,175009830502960967882,29566506209471480860]
  phase_lower := by decide +kernel
  phase_upper := by decide +kernel
  accepted := by decide +kernel

def leaf0655 : Leaf 80 where
  rectangle := ⟨(507/1600),(127/400),(2199/3200),(551/800)⟩
  data := momentData0005
  roots := ![332653387190359983288,2086298597879648322,630961129925915891377,22382748855195621704,12091142334440433794]
  phase_lower := by decide +kernel
  phase_upper := by decide +kernel
  accepted := by decide +kernel

def leaf0656 : Leaf 80 where
  rectangle := ⟨(507/1600),(127/400),(1097/1600),(2199/3200)⟩
  data := momentData0005
  roots := ![303860273384989524062,2009031300208695478,630991097777606274455,22382748855195621704,12091142334440433794]
  phase_lower := by decide +kernel
  phase_upper := by decide +kernel
  accepted := by decide +kernel

def leaf0657 : Leaf 80 where
  rectangle := ⟨(253/800),(507/1600),(2199/3200),(551/800)⟩
  data := momentData0005
  roots := ![361160632278183854432,1766609883557193375,630901712265273879344,22382808407645736887,12091141937312570549]
  phase_lower := by decide +kernel
  phase_upper := by decide +kernel
  accepted := by decide +kernel

def leaf0658 : Leaf 80 where
  rectangle := ⟨(253/800),(507/1600),(1097/1600),(2199/3200)⟩
  data := momentData0005
  roots := ![332035453306449021683,1709459058566690024,630931675205845373062,22382808407645736887,12091141937312570549]
  phase_lower := by decide +kernel
  phase_upper := by decide +kernel
  accepted := by decide +kernel

def leaf0659 : Leaf 80 where
  rectangle := ⟨(507/1600),(127/400),(2189/3200),(1097/1600)⟩
  data := momentData0005
  roots := ![275496671715300240471,1931571064174420191,631020596245351988881,22382748855195621704,12091142334440433794]
  phase_lower := by decide +kernel
  phase_upper := by decide +kernel
  accepted := by decide +kernel

def leaf0660 : Leaf 80 where
  rectangle := ⟨(507/1600),(127/400),(273/400),(2189/3200)⟩
  data := momentData0005
  roots := ![247565132232367987859,1853920624208267307,631049615933523185689,22382748855195621704,12091142334440433794]
  phase_lower := by decide +kernel
  phase_upper := by decide +kernel
  accepted := by decide +kernel

def leaf0661 : Leaf 80 where
  rectangle := ⟨(253/800),(507/1600),(2189/3200),(1097/1600)⟩
  data := momentData0005
  roots := ![303338790073247650167,1652156421505553598,630961168809942023645,22382808407645736887,12091141937312570549]
  phase_lower := by decide +kernel
  phase_upper := by decide +kernel
  accepted := by decide +kernel

def leaf0662 : Leaf 80 where
  rectangle := ⟨(253/800),(507/1600),(273/400),(2189/3200)⟩
  data := momentData0005
  roots := ![275073196120507237220,1594703955408207615,630990183682832539140,22382808407645736887,12091141937312570549]
  phase_lower := by decide +kernel
  phase_upper := by decide +kernel
  accepted := by decide +kernel

def leaf0663 : Leaf 80 where
  rectangle := ⟨(101/320),(253/800),(2199/3200),(551/800)⟩
  data := momentData0005
  roots := ![389611482840456980430,1448171511953362637,630842649224164879325,22382867491317952947,12091141544081937122]
  phase_lower := by decide +kernel
  phase_upper := by decide +kernel
  accepted := by decide +kernel

def leaf0664 : Leaf 80 where
  rectangle := ⟨(101/320),(253/800),(1097/1600),(2199/3200)⟩
  data := momentData0005
  roots := ![360154893783274371975,1411057937256462222,630872607287114652949,22382867491317952947,12091141544081937122]
  phase_lower := by decide +kernel
  phase_upper := by decide +kernel
  accepted := by decide +kernel

def leaf0665 : Leaf 80 where
  rectangle := ⟨(1009/3200),(101/320),(2199/3200),(551/800)⟩
  data := momentData0005
  roots := ![389521706245350941759,603034187974339638,630781439853082459745,22382888440613987169,12091141153192426263]
  phase_lower := by decide +kernel
  phase_upper := by decide +kernel
  accepted := by decide +kernel

def leaf0666 : Leaf 80 where
  rectangle := ⟨(63/200),(1009/3200),(4403/6400),(551/800)⟩
  data := momentData0005
  roots := ![375956919682787109570,445548680136012961,627565393551347117894,22382917724654939232,12091140959958271819]
  phase_lower := by decide +kernel
  phase_upper := by decide +kernel
  accepted := by decide +kernel

def leaf0667 : Leaf 80 where
  rectangle := ⟨(63/200),(1009/3200),(2199/3200),(4403/6400)⟩
  data := momentData0005
  roots := ![360873128257576492407,441189568834627138,627572939176819036392,22382917724654939232,12091140959958271819]
  phase_lower := by decide +kernel
  phase_upper := by decide +kernel
  accepted := by decide +kernel

def leaf0668 : Leaf 80 where
  rectangle := ⟨(63/200),(101/320),(1097/1600),(2199/3200)⟩
  data := momentData0005
  roots := ![388218594815465574940,1113846030753174012,630813892568276693759,22382926108980565841,12091141154717738689]
  phase_lower := by decide +kernel
  phase_upper := by decide +kernel
  accepted := by decide +kernel

def leaf0669 : Leaf 80 where
  rectangle := ⟨(101/320),(253/800),(2189/3200),(1097/1600)⟩
  data := momentData0005
  roots := ![331125826035950942237,1373833515171124834,630902096060890912479,22382867491317952947,12091141544081937122]
  phase_lower := by decide +kernel
  phase_upper := by decide +kernel
  accepted := by decide +kernel

def leaf0670 : Leaf 80 where
  rectangle := ⟨(101/320),(253/800),(273/400),(2189/3200)⟩
  data := momentData0005
  roots := ![302526836624391589748,1336499480295421619,630931106151654743924,22382867491317952947,12091141544081937122]
  phase_lower := by decide +kernel
  phase_upper := by decide +kernel
  accepted := by decide +kernel

def leaf0671 : Leaf 80 where
  rectangle := ⟨(63/200),(101/320),(2189/3200),(1097/1600)⟩
  data := momentData0005
  roots := ![358857779603410116683,1096620642407759595,630843376544910861118,22382926108980565841,12091141154717738689]
  phase_lower := by decide +kernel
  phase_upper := by decide +kernel
  accepted := by decide +kernel

def leaf0672 : Leaf 80 where
  rectangle := ⟨(63/200),(101/320),(273/400),(2189/3200)⟩
  data := momentData0005
  roots := ![329926053744021045444,1079325699278670884,630872381886551879020,22382926108980565841,12091141154717738689]
  phase_lower := by decide +kernel
  phase_upper := by decide +kernel
  accepted := by decide +kernel

def leaf0673 : Leaf 80 where
  rectangle := ⟨(51/160),(8/25),(1087/1600),(273/400)⟩
  data := momentData0005
  roots := ![227667262639314110853,3858437402912284399,637843067294048444255,22382585041600640403,12091143965787024661]
  phase_lower := by decide +kernel
  phase_upper := by decide +kernel
  accepted := by decide +kernel

def leaf0674 : Leaf 80 where
  rectangle := ⟨(51/160),(8/25),(541/800),(1087/1600)⟩
  data := momentData0005
  roots := ![178037512605017679318,3544660088729422684,637953330939760458341,22382585041600640403,12091143965787024661]
  phase_lower := by decide +kernel
  phase_upper := by decide +kernel
  accepted := by decide +kernel

def leaf0675 : Leaf 80 where
  rectangle := ⟨(127/400),(51/160),(1087/1600),(273/400)⟩
  data := momentData0005
  roots := ![281411680433113009846,3358365387281920764,637720451633785715511,22382706240340818490,12091143143692382958]
  phase_lower := by decide +kernel
  phase_upper := by decide +kernel
  accepted := by decide +kernel

def leaf0676 : Leaf 80 where
  rectangle := ⟨(127/400),(51/160),(541/800),(1087/1600)⟩
  data := momentData0005
  roots := ![229525966463992554786,3126679189015265510,637830677560418739464,22382706240340818490,12091143143692382958]
  phase_lower := by decide +kernel
  phase_upper := by decide +kernel
  accepted := by decide +kernel

def leaf0677 : Leaf 80 where
  rectangle := ⟨(51/160),(8/25),(1077/1600),(541/800)⟩
  data := momentData0005
  roots := ![220511771302458159259,3229408226856539743,638059460464851430481,22382585041600640403,12091143965787024661]
  phase_lower := by decide +kernel
  phase_upper := by decide +kernel
  accepted := by decide +kernel

def leaf0678 : Leaf 80 where
  rectangle := ⟨(51/160),(8/25),(67/100),(1077/1600)⟩
  data := momentData0005
  roots := ![275113775694473940780,2912728250878950081,638161307848471409940,22382585041600640403,12091143965787024661]
  phase_lower := by decide +kernel
  phase_upper := by decide +kernel
  accepted := by decide +kernel

def leaf0679 : Leaf 80 where
  rectangle := ⟨(127/400),(51/160),(1077/1600),(541/800)⟩
  data := momentData0005
  roots := ![199167916538442592936,2893819568784953791,637936770213761617626,22382706240340818490,12091143143692382958]
  phase_lower := by decide +kernel
  phase_upper := by decide +kernel
  accepted := by decide +kernel

def leaf0680 : Leaf 80 where
  rectangle := ⟨(127/400),(51/160),(67/100),(1077/1600)⟩
  data := momentData0005
  roots := ![252336453535790343614,2659820087931235136,638038581600814292655,22382706240340818490,12091143143692382958]
  phase_lower := by decide +kernel
  phase_upper := by decide +kernel
  accepted := by decide +kernel

def leaf0681 : Leaf 80 where
  rectangle := ⟨(507/1600),(127/400),(2179/3200),(273/400)⟩
  data := momentData0005
  roots := ![220068205916423601933,1776082745525971049,631078147443782678272,22382748855195621704,12091142334440433794]
  phase_lower := by decide +kernel
  phase_upper := by decide +kernel
  accepted := by decide +kernel

def leaf0682 : Leaf 80 where
  rectangle := ⟨(507/1600),(127/400),(1087/1600),(2179/3200)⟩
  data := momentData0005
  roots := ![193008444546807373432,1698060224182273117,631106181377524318518,22382748855195621704,12091142334440433794]
  phase_lower := by decide +kernel
  phase_upper := by decide +kernel
  accepted := by decide +kernel

def leaf0683 : Leaf 80 where
  rectangle := ⟨(253/800),(507/1600),(2179/3200),(273/400)⟩
  data := momentData0005
  roots := ![247241225979753226792,1537103666363880820,631018710427074327135,22382808407645736887,12091141937312570549]
  phase_lower := by decide +kernel
  phase_upper := by decide +kernel
  accepted := by decide +kernel

def leaf0684 : Leaf 80 where
  rectangle := ⟨(253/800),(507/1600),(1087/1600),(2179/3200)⟩
  data := momentData0005
  roots := ![219845435042381676787,1479357583562875016,631046739644951635118,22382808407645736887,12091141937312570549]
  phase_lower := by decide +kernel
  phase_upper := by decide +kernel
  accepted := by decide +kernel

def leaf0685 : Leaf 80 where
  rectangle := ⟨(507/1600),(127/400),(541/800),(2169/3200)⟩
  data := momentData0005
  roots := ![140210626969646730129,1541472592234443189,631160718934568556227,22382748855195621704,12091142334440433794]
  phase_lower := by decide +kernel
  phase_upper := by decide +kernel
  accepted := by decide +kernel

def leaf0686 : Leaf 80 where
  rectangle := ⟨(507/1600),(127/400),(2169/3200),(1087/1600)⟩
  data := momentData0005
  roots := ![166388400570559950150,1619855887122997701,631133708338347649545,22382748855195621704,12091142334440433794]
  phase_lower := by decide +kernel
  phase_upper := by decide +kernel
  accepted := by decide +kernel

def leaf0687 : Leaf 80 where
  rectangle := ⟨(253/800),(507/1600),(2169/3200),(1087/1600)⟩
  data := momentData0005
  roots := ![192888379428567037481,1421467759340910715,631074261940949966280,22382808407645736887,12091141937312570549]
  phase_lower := by decide +kernel
  phase_upper := by decide +kernel
  accepted := by decide +kernel

def leaf0688 : Leaf 80 where
  rectangle := ⟨(253/800),(507/1600),(541/800),(2169/3200)⟩
  data := momentData0005
  roots := ![166372615854802058642,1363436269221520504,631101267924266492015,22382808407645736887,12091141937312570549]
  phase_lower := by decide +kernel
  phase_upper := by decide +kernel
  accepted := by decide +kernel

def leaf0689 : Leaf 80 where
  rectangle := ⟨(101/320),(253/800),(2179/3200),(273/400)⟩
  data := momentData0005
  roots := ![274360483624422863404,1299057082583173891,630959628162851953583,22382867491317952947,12091141544081937122]
  phase_lower := by decide +kernel
  phase_upper := by decide +kernel
  accepted := by decide +kernel

def leaf0690 : Leaf 80 where
  rectangle := ⟨(101/320),(253/800),(1087/1600),(2179/3200)⟩
  data := momentData0005
  roots := ![246629326032383193892,1261507587381803759,630987652697650973947,22382867491317952947,12091141544081937122]
  phase_lower := by decide +kernel
  phase_upper := by decide +kernel
  accepted := by decide +kernel

def leaf0691 : Leaf 80 where
  rectangle := ⟨(63/200),(101/320),(2179/3200),(273/400)⟩
  data := momentData0005
  roots := ![301425978850432511771,1061961698168159426,630900899197527785326,22382926108980565841,12091141154717738689]
  phase_lower := by decide +kernel
  phase_upper := by decide +kernel
  accepted := by decide +kernel

def leaf0692 : Leaf 80 where
  rectangle := ⟨(63/200),(101/320),(1087/1600),(2179/3200)⟩
  data := momentData0005
  roots := ![273360117516811924744,1044529143594981259,630928919081885015506,22382926108980565841,12091141154717738689]
  phase_lower := by decide +kernel
  phase_upper := by decide +kernel
  accepted := by decide +kernel

def leaf0693 : Leaf 80 where
  rectangle := ⟨(101/320),(253/800),(2169/3200),(1087/1600)⟩
  data := momentData0005
  roots := ![219335923634346922512,1223852275468980626,631015170361417043922,22382867491317952947,12091141544081937122]
  phase_lower := by decide +kernel
  phase_upper := by decide +kernel
  accepted := by decide +kernel

def leaf0694 : Leaf 80 where
  rectangle := ⟨(101/320),(253/800),(541/800),(2169/3200)⟩
  data := momentData0005
  roots := ![192482836873979098927,1186092443088043548,631042171764222384626,22382867491317952947,12091141544081937122]
  phase_lower := by decide +kernel
  phase_upper := by decide +kernel
  accepted := by decide +kernel

def leaf0695 : Leaf 80 where
  rectangle := ⟨(63/200),(101/320),(2169/3200),(1087/1600)⟩
  data := momentData0005
  roots := ![245731033187899605243,1027028547823374228,630956432145862348565,22382926108980565841,12091141154717738689]
  phase_lower := by decide +kernel
  phase_upper := by decide +kernel
  accepted := by decide +kernel

def leaf0696 : Leaf 80 where
  rectangle := ⟨(63/200),(101/320),(541/800),(2169/3200)⟩
  data := momentData0005
  roots := ![218541290027177850983,1009460430891536405,630983429000400847538,22382926108980565841,12091141154717738689]
  phase_lower := by decide +kernel
  phase_upper := by decide +kernel
  accepted := by decide +kernel

def leaf0697 : Leaf 80 where
  rectangle := ⟨(507/1600),(127/400),(1077/1600),(541/800)⟩
  data := momentData0005
  roots := ![174844786665615042324,1475020429671622508,637814189642546623023,22382748855195621704,12091142334440433794]
  phase_lower := by decide +kernel
  phase_upper := by decide +kernel
  accepted := by decide +kernel

def leaf0698 : Leaf 80 where
  rectangle := ⟨(253/800),(507/1600),(2159/3200),(541/800)⟩
  data := momentData0005
  roots := ![140300701500066974399,1305265211956459885,631127748211356162842,22382808407645736887,12091141937312570549]
  phase_lower := by decide +kernel
  phase_upper := by decide +kernel
  accepted := by decide +kernel

def leaf0699 : Leaf 80 where
  rectangle := ⟨(253/800),(507/1600),(1077/1600),(2159/3200)⟩
  data := momentData0005
  roots := ![114675193870625248638,1246956709564105229,631153693428513199805,22382808407645736887,12091141937312570549]
  phase_lower := by decide +kernel
  phase_upper := by decide +kernel
  accepted := by decide +kernel

def leaf0700 : Leaf 80 where
  rectangle := ⟨(507/1600),(127/400),(67/100),(1077/1600)⟩
  data := momentData0005
  roots := ![192256592914555545752,1317678348893919043,637916880050053479735,22382748855195621704,12091142334440433794]
  phase_lower := by decide +kernel
  phase_upper := by decide +kernel
  accepted := by decide +kernel

def leaf0701 : Leaf 80 where
  rectangle := ⟨(253/800),(507/1600),(2149/3200),(1077/1600)⟩
  data := momentData0005
  roots := ![99121902300703311722,1188512907365808433,631179094214487628356,22382808407645736887,12091141937312570549]
  phase_lower := by decide +kernel
  phase_upper := by decide +kernel
  accepted := by decide +kernel

def leaf0702 : Leaf 80 where
  rectangle := ⟨(253/800),(507/1600),(67/100),(2149/3200)⟩
  data := momentData0005
  roots := ![125051765903823223707,1129935974020177688,631203941223136496485,22382808407645736887,12091141937312570549]
  phase_lower := by decide +kernel
  phase_upper := by decide +kernel
  accepted := by decide +kernel

def leaf0703 : Leaf 80 where
  rectangle := ⟨(101/320),(253/800),(2159/3200),(541/800)⟩
  data := momentData0005
  roots := ![166072626719018150306,1148229401982179306,631068647523392072630,22382867491317952947,12091141544081937122]
  phase_lower := by decide +kernel
  phase_upper := by decide +kernel
  accepted := by decide +kernel

end Erdos513.Certificates.ArithmeticA8Data
