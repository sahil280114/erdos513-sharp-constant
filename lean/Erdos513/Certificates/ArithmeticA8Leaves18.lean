import Erdos513.Certificates.ArithmeticA8Moments00
import Erdos513.Certificates.ArithmeticA8Moments08

/- Original A8 rows, Howe--Huffman--Kohlmeyer--Kruer, Hexagon 2611.00583v1.
AI-assisted certificate generation. Every proof field is kernel checked;
the external arithmetic only proposes witnesses. -/
set_option maxHeartbeats 0
set_option maxRecDepth 300000
set_option Elab.async false

namespace Erdos513.Certificates.ArithmeticA8Data
open ArithmeticA6Certificate ArithmeticRows EndpointInterval
open ArithmeticGroupedMoments

def leaf1152 : Leaf 80 where
  rectangle := ⟨(251/800),(503/1600),(531/800),(2129/3200)⟩
  data := momentData0005
  roots := ![183847436172017499361,6214504948216094999,631064671675317834514,22383041957296080693,12091140387467117219]
  phase_lower := by decide +kernel
  phase_upper := by decide +kernel
  accepted := by decide +kernel

def leaf1153 : Leaf 80 where
  rectangle := ⟨(501/1600),(251/800),(2139/3200),(67/100)⟩
  data := momentData0005
  roots := ![162064105506017353266,9195671488754412412,630936154890741955312,22383099193431464418,12091140009520204326]
  phase_lower := by decide +kernel
  phase_upper := by decide +kernel
  accepted := by decide +kernel

def leaf1154 : Leaf 80 where
  rectangle := ⟨(501/1600),(251/800),(1067/1600),(2139/3200)⟩
  data := momentData0005
  roots := ![136541084501761124654,9210050353204461677,630960294348435522322,22383099193431464418,12091140009520204326]
  phase_lower := by decide +kernel
  phase_upper := by decide +kernel
  accepted := by decide +kernel

def leaf1155 : Leaf 80 where
  rectangle := ⟨(1001/3200),(501/1600),(4283/6400),(67/100)⟩
  data := momentData0065
  roots := ![117134396792143819570,719798874774232584,595592142668280434559,23041068045750516496,12215205731924043229]
  phase_lower := by decide +kernel
  phase_upper := by decide +kernel
  accepted := by decide +kernel

def leaf1156 : Leaf 80 where
  rectangle := ⟨(1001/3200),(501/1600),(2139/3200),(4283/6400)⟩
  data := momentData0065
  roots := ![130899925901770187435,674307706921110987,595597797264177733819,23041068045750516496,12215205731924043229]
  phase_lower := by decide +kernel
  phase_upper := by decide +kernel
  accepted := by decide +kernel

def leaf1157 : Leaf 80 where
  rectangle := ⟨(5/16),(1001/3200),(4283/6400),(67/100)⟩
  data := momentData0065
  roots := ![111491870829433910221,689602554007001763,595563680203441642807,23041095712338437461,12215205546841952204]
  phase_lower := by decide +kernel
  phase_upper := by decide +kernel
  accepted := by decide +kernel

def leaf1158 : Leaf 80 where
  rectangle := ⟨(5/16),(1001/3200),(2139/3200),(4283/6400)⟩
  data := momentData0065
  roots := ![125169810285468846481,649129838333732245,595569334281591341714,23041095712338437461,12215205546841952204]
  phase_lower := by decide +kernel
  phase_upper := by decide +kernel
  accepted := by decide +kernel

def leaf1159 : Leaf 80 where
  rectangle := ⟨(1001/3200),(501/1600),(4273/6400),(2139/3200)⟩
  data := momentData0005
  roots := ![103582416581588571122,10568318541855501393,627540061897619372930,22383119486620690429,12091139633853224794]
  phase_lower := by decide +kernel
  phase_upper := by decide +kernel
  accepted := by decide +kernel

def leaf1160 : Leaf 80 where
  rectangle := ⟨(1001/3200),(501/1600),(1067/1600),(4273/6400)⟩
  data := momentData0005
  roots := ![90767054468239623042,10577613267074960968,627546025121435997807,22383119486620690429,12091139633853224794]
  phase_lower := by decide +kernel
  phase_upper := by decide +kernel
  accepted := by decide +kernel

def leaf1161 : Leaf 80 where
  rectangle := ⟨(5/16),(1001/3200),(4273/6400),(2139/3200)⟩
  data := momentData0005
  roots := ![115600361651976344139,12062659194712170326,627511661631118736100,22383147852957719642,12091139448155223339]
  phase_lower := by decide +kernel
  phase_upper := by decide +kernel
  accepted := by decide +kernel

def leaf1162 : Leaf 80 where
  rectangle := ⟨(5/16),(1001/3200),(1067/1600),(4273/6400)⟩
  data := momentData0005
  roots := ![102700127364718269087,12073294371905716936,627517623986317987751,22383147852957719642,12091139448155223339]
  phase_lower := by decide +kernel
  phase_upper := by decide +kernel
  accepted := by decide +kernel

def leaf1163 : Leaf 80 where
  rectangle := ⟨(501/1600),(251/800),(2129/3200),(1067/1600)⟩
  data := momentData0005
  roots := ![145089500189479528148,9224064159973141795,630983902458171090846,22383099193431464418,12091140009520204326]
  phase_lower := by decide +kernel
  phase_upper := by decide +kernel
  accepted := by decide +kernel

def leaf1164 : Leaf 80 where
  rectangle := ⟨(1003/3200),(251/800),(531/800),(2129/3200)⟩
  data := momentData0005
  roots := ![153141249443935775861,7619329987779903599,631006908527113380088,22383062413050068375,12091140008039734776]
  phase_lower := by decide +kernel
  phase_upper := by decide +kernel
  accepted := by decide +kernel

def leaf1165 : Leaf 80 where
  rectangle := ⟨(501/1600),(1003/3200),(4253/6400),(2129/3200)⟩
  data := momentData0005
  roots := ![105946883359666903717,9102256700142046124,627591980593860731091,22383091006764725276,12091139820480128817]
  phase_lower := by decide +kernel
  phase_upper := by decide +kernel
  accepted := by decide +kernel

def leaf1166 : Leaf 80 where
  rectangle := ⟨(501/1600),(1003/3200),(531/800),(4253/6400)⟩
  data := momentData0005
  roots := ![119100357615060225855,9109848229572621920,627597655932164150282,22383091006764725276,12091139820480128817]
  phase_lower := by decide +kernel
  phase_upper := by decide +kernel
  accepted := by decide +kernel

def leaf1167 : Leaf 80 where
  rectangle := ⟨(1001/3200),(501/1600),(4263/6400),(1067/1600)⟩
  data := momentData0005
  roots := ![78476873539459478944,10586803642161780813,627551920082174230151,22383119486620690429,12091139633853224794]
  phase_lower := by decide +kernel
  phase_upper := by decide +kernel
  accepted := by decide +kernel

def leaf1168 : Leaf 80 where
  rectangle := ⟨(1001/3200),(501/1600),(2129/3200),(4263/6400)⟩
  data := momentData0005
  roots := ![86905264880144344357,10595889331696642977,627557742130435732906,22383119486620690429,12091139633853224794]
  phase_lower := by decide +kernel
  phase_upper := by decide +kernel
  accepted := by decide +kernel

def leaf1169 : Leaf 80 where
  rectangle := ⟨(5/16),(1001/3200),(4263/6400),(1067/1600)⟩
  data := momentData0005
  roots := ![89913477272931722378,12083810463456129973,627523518066708904436,22383147852957719642,12091139448155223339]
  phase_lower := by decide +kernel
  phase_upper := by decide +kernel
  accepted := by decide +kernel

def leaf1170 : Leaf 80 where
  rectangle := ⟨(5/16),(1001/3200),(2129/3200),(4263/6400)⟩
  data := momentData0005
  roots := ![81433159005936380785,12094207086246286943,627529339235251552635,22383147852957719642,12091139448155223339]
  phase_lower := by decide +kernel
  phase_upper := by decide +kernel
  accepted := by decide +kernel

def leaf1171 : Leaf 80 where
  rectangle := ⟨(1001/3200),(501/1600),(4253/6400),(2129/3200)⟩
  data := momentData0005
  roots := ![99837848544366697635,10604870000742308574,627563490677300757553,22383119486620690429,12091139633853224794]
  phase_lower := by decide +kernel
  phase_upper := by decide +kernel
  accepted := by decide +kernel

def leaf1172 : Leaf 80 where
  rectangle := ⟨(1001/3200),(501/1600),(531/800),(4253/6400)⟩
  data := momentData0005
  roots := ![112903172668482814010,10613745314852741185,627569165134686607680,22383119486620690429,12091139633853224794]
  phase_lower := by decide +kernel
  phase_upper := by decide +kernel
  accepted := by decide +kernel

def leaf1173 : Leaf 80 where
  rectangle := ⟨(5/16),(1001/3200),(4253/6400),(2129/3200)⟩
  data := momentData0005
  roots := ![93734889363821281102,12104483857708074926,627535086903073482311,22383147852957719642,12091139448155223339]
  phase_lower := by decide +kernel
  phase_upper := by decide +kernel
  accepted := by decide +kernel

def leaf1174 : Leaf 80 where
  rectangle := ⟨(5/16),(1001/3200),(531/800),(4253/6400)⟩
  data := momentData0005
  roots := ![106712151323245454041,12114640395832804106,627540760482139498767,22383147852957719642,12091139448155223339]
  phase_lower := by decide +kernel
  phase_upper := by decide +kernel
  accepted := by decide +kernel

def leaf1175 : Leaf 80 where
  rectangle := ⟨(503/1600),(63/200),(2119/3200),(531/800)⟩
  data := momentData0005
  roots := ![223869612878912712752,3182697153660285275,631145212107178822699,22382984263391065134,12091140769189580358]
  phase_lower := by decide +kernel
  phase_upper := by decide +kernel
  accepted := by decide +kernel

def leaf1176 : Leaf 80 where
  rectangle := ⟨(503/1600),(63/200),(1057/1600),(2119/3200)⟩
  data := momentData0005
  roots := ![251911978901442445101,3185603940807295170,631167067922300555817,22382984263391065134,12091140769189580358]
  phase_lower := by decide +kernel
  phase_upper := by decide +kernel
  accepted := by decide +kernel

def leaf1177 : Leaf 80 where
  rectangle := ⟨(251/800),(503/1600),(2119/3200),(531/800)⟩
  data := momentData0005
  roots := ![211001883682809559730,6222658926499277639,631087122028734230891,22383041957296080693,12091140387467117219]
  phase_lower := by decide +kernel
  phase_upper := by decide +kernel
  accepted := by decide +kernel

def leaf1178 : Leaf 80 where
  rectangle := ⟨(201/640),(503/1600),(1057/1600),(2119/3200)⟩
  data := momentData0005
  roots := ![220582713030647398308,4604261110453845664,631108907306308638812,22383004882681857962,12091140385971800027]
  phase_lower := by decide +kernel
  phase_upper := by decide +kernel
  accepted := by decide +kernel

def leaf1179 : Leaf 80 where
  rectangle := ⟨(251/800),(201/640),(1057/1600),(2119/3200)⟩
  data := momentData0005
  roots := ![213999279505599922935,6125675408823567272,631079990031886648452,22383033705136150284,12091140196535692057]
  phase_lower := by decide +kernel
  phase_upper := by decide +kernel
  accepted := by decide +kernel

def leaf1180 : Leaf 80 where
  rectangle := ⟨(503/1600),(63/200),(2109/3200),(1057/1600)⟩
  data := momentData0005
  roots := ![280489378009784416702,3188380569925538034,631188312794974431466,22382984263391065134,12091140769189580358]
  phase_lower := by decide +kernel
  phase_upper := by decide +kernel
  accepted := by decide +kernel

def leaf1181 : Leaf 80 where
  rectangle := ⟨(503/1600),(63/200),(263/400),(4213/6400)⟩
  data := momentData0005
  roots := ![281749630013871979179,3184748428064525198,627784214863069261808,22382984263391065134,12091140769189580358]
  phase_lower := by decide +kernel
  phase_upper := by decide +kernel
  accepted := by decide +kernel

def leaf1182 : Leaf 80 where
  rectangle := ⟨(503/1600),(63/200),(4213/6400),(2109/3200)⟩
  data := momentData0005
  roots := ![267120656926569989110,3183467773851518453,627779140905356613329,22382984263391065134,12091140769189580358]
  phase_lower := by decide +kernel
  phase_upper := by decide +kernel
  accepted := by decide +kernel

def leaf1183 : Leaf 80 where
  rectangle := ⟨(201/640),(503/1600),(2109/3200),(1057/1600)⟩
  data := momentData0005
  roots := ![248879373137359604683,4611284886059930178,631130128687327015008,22383004882681857962,12091140385971800027]
  phase_lower := by decide +kernel
  phase_upper := by decide +kernel
  accepted := by decide +kernel

def leaf1184 : Leaf 80 where
  rectangle := ⟨(251/800),(201/640),(4223/6400),(1057/1600)⟩
  data := momentData0005
  roots := ![200163295065689320207,6117202601867497660,627682150318258749613,22383033705136150284,12091140196535692057]
  phase_lower := by decide +kernel
  phase_upper := by decide +kernel
  accepted := by decide +kernel

def leaf1185 : Leaf 80 where
  rectangle := ⟨(251/800),(201/640),(2109/3200),(4223/6400)⟩
  data := momentData0005
  roots := ![214294719017816811577,6121851625162839896,627687370576126991468,22383033705136150284,12091140196535692057]
  phase_lower := by decide +kernel
  phase_upper := by decide +kernel
  accepted := by decide +kernel

def leaf1186 : Leaf 80 where
  rectangle := ⟨(201/640),(503/1600),(4213/6400),(2109/3200)⟩
  data := momentData0005
  roots := ![235395938948350321314,4604901255574020549,627721269154118559536,22383004882681857962,12091140385971800027]
  phase_lower := by decide +kernel
  phase_upper := by decide +kernel
  accepted := by decide +kernel

def leaf1187 : Leaf 80 where
  rectangle := ⟨(201/640),(503/1600),(263/400),(4213/6400)⟩
  data := momentData0005
  roots := ![249884797862254878900,4608256564578580626,627726333349346030360,22383004882681857962,12091140385971800027]
  phase_lower := by decide +kernel
  phase_upper := by decide +kernel
  accepted := by decide +kernel

def leaf1188 : Leaf 80 where
  rectangle := ⟨(251/800),(201/640),(4213/6400),(2109/3200)⟩
  data := momentData0005
  roots := ![228560420238630586456,6126438777544886448,627692512652038097262,22383033705136150284,12091140196535692057]
  phase_lower := by decide +kernel
  phase_upper := by decide +kernel
  accepted := by decide +kernel

def leaf1189 : Leaf 80 where
  rectangle := ⟨(251/800),(201/640),(263/400),(4213/6400)⟩
  data := momentData0005
  roots := ![242960600814771208241,6130963870303398189,627697575966121532792,22383033705136150284,12091140196535692057]
  phase_lower := by decide +kernel
  phase_upper := by decide +kernel
  accepted := by decide +kernel

def leaf1190 : Leaf 80 where
  rectangle := ⟨(1003/3200),(251/800),(2119/3200),(531/800)⟩
  data := momentData0005
  roots := ![180015153310448620647,7631848116106454694,631029334889464107608,22383062413050068375,12091140008039734776]
  phase_lower := by decide +kernel
  phase_upper := by decide +kernel
  accepted := by decide +kernel

def leaf1191 : Leaf 80 where
  rectangle := ⟨(501/1600),(1003/3200),(4243/6400),(531/800)⟩
  data := momentData0005
  roots := ![132386814581099023081,9117349025872599736,627603256593015473686,22383091006764725276,12091139820480128817]
  phase_lower := by decide +kernel
  phase_upper := by decide +kernel
  accepted := by decide +kernel

def leaf1192 : Leaf 80 where
  rectangle := ⟨(501/1600),(1003/3200),(2119/3200),(4243/6400)⟩
  data := momentData0005
  roots := ![145806460899100575944,9124758803123014985,627608781990095145912,22383091006764725276,12091139820480128817]
  phase_lower := by decide +kernel
  phase_upper := by decide +kernel
  accepted := by decide +kernel

def leaf1193 : Leaf 80 where
  rectangle := ⟨(1003/3200),(251/800),(4233/6400),(2119/3200)⟩
  data := momentData0005
  roots := ![165827771224800248073,7621406247535025027,627642811304899701453,22383062413050068375,12091140008039734776]
  phase_lower := by decide +kernel
  phase_upper := by decide +kernel
  accepted := by decide +kernel

def leaf1194 : Leaf 80 where
  rectangle := ⟨(1003/3200),(251/800),(1057/1600),(4233/6400)⟩
  data := momentData0005
  roots := ![179602787539274352273,7627407010745166203,627648185299552924284,22383062413050068375,12091140008039734776]
  phase_lower := by decide +kernel
  phase_upper := by decide +kernel
  accepted := by decide +kernel

def leaf1195 : Leaf 80 where
  rectangle := ⟨(501/1600),(1003/3200),(4233/6400),(2119/3200)⟩
  data := momentData0005
  roots := ![159359502622259734640,9132077275851426235,627614231538058072591,22383091006764725276,12091139820480128817]
  phase_lower := by decide +kernel
  phase_upper := by decide +kernel
  accepted := by decide +kernel

def leaf1196 : Leaf 80 where
  rectangle := ⟨(501/1600),(1003/3200),(1057/1600),(4233/6400)⟩
  data := momentData0005
  roots := ![173046145210361378277,9139304159039869552,627619604652580015312,22383091006764725276,12091139820480128817]
  phase_lower := by decide +kernel
  phase_upper := by decide +kernel
  accepted := by decide +kernel

def leaf1197 : Leaf 80 where
  rectangle := ⟨(1001/3200),(501/1600),(4243/6400),(531/800)⟩
  data := momentData0005
  roots := ![126101444936153996429,10622514940082266426,627574764915393243447,22383119486620690429,12091139633853224794]
  phase_lower := by decide +kernel
  phase_upper := by decide +kernel
  accepted := by decide +kernel

def leaf1198 : Leaf 80 where
  rectangle := ⟨(1001/3200),(501/1600),(2119/3200),(4243/6400)⟩
  data := momentData0005
  roots := ![139432872450039770657,10631178542994767622,627580289433149150861,22383119486620690429,12091139633853224794]
  phase_lower := by decide +kernel
  phase_upper := by decide +kernel
  accepted := by decide +kernel

def leaf1199 : Leaf 80 where
  rectangle := ⟨(5/16),(1001/3200),(4243/6400),(531/800)⟩
  data := momentData0005
  roots := ![119822326893726646890,12124676319181662631,627546359385297264794,22383147852957719642,12091139448155223339]
  phase_lower := by decide +kernel
  phase_upper := by decide +kernel
  accepted := by decide +kernel

def leaf1200 : Leaf 80 where
  rectangle := ⟨(5/16),(1001/3200),(2119/3200),(4243/6400)⟩
  data := momentData0005
  roots := ![133065623638806458523,12134591246896212695,627551883026323167622,22383147852957719642,12091139448155223339]
  phase_lower := by decide +kernel
  phase_upper := by decide +kernel
  accepted := by decide +kernel

def leaf1201 : Leaf 80 where
  rectangle := ⟨(1001/3200),(501/1600),(4233/6400),(2119/3200)⟩
  data := momentData0005
  roots := ![152897661726526703225,10639735790672917488,627585738102657473758,22383119486620690429,12091139633853224794]
  phase_lower := by decide +kernel
  phase_upper := by decide +kernel
  accepted := by decide +kernel

def leaf1202 : Leaf 80 where
  rectangle := ⟨(1001/3200),(501/1600),(1057/1600),(4233/6400)⟩
  data := momentData0005
  roots := ![166496018690442182847,10648186350727445744,627591110339642406359,22383119486620690429,12091139633853224794]
  phase_lower := by decide +kernel
  phase_upper := by decide +kernel
  accepted := by decide +kernel

def leaf1203 : Leaf 80 where
  rectangle := ⟨(5/16),(1001/3200),(4233/6400),(2119/3200)⟩
  data := momentData0005
  roots := ![146442248537601153830,12144384798708927772,627557330819968448527,22383147852957719642,12091139448155223339]
  phase_lower := by decide +kernel
  phase_upper := by decide +kernel
  accepted := by decide +kernel

def leaf1204 : Leaf 80 where
  rectangle := ⟨(5/16),(1001/3200),(1057/1600),(4233/6400)⟩
  data := momentData0005
  roots := ![159952407979516765982,12154056594953770881,627562702182005592972,22383147852957719642,12091139448155223339]
  phase_lower := by decide +kernel
  phase_upper := by decide +kernel
  accepted := by decide +kernel

def leaf1205 : Leaf 80 where
  rectangle := ⟨(1003/3200),(251/800),(4223/6400),(1057/1600)⟩
  data := momentData0005
  roots := ![193511642323123281194,7633331075503900607,627653482276539730708,22383062413050068375,12091140008039734776]
  phase_lower := by decide +kernel
  phase_upper := by decide +kernel
  accepted := by decide +kernel

def leaf1206 : Leaf 80 where
  rectangle := ⟨(1003/3200),(251/800),(2109/3200),(4223/6400)⟩
  data := momentData0005
  roots := ![207554539364174032401,7639178205040724067,627658701653668853564,22383062413050068375,12091140008039734776]
  phase_lower := by decide +kernel
  phase_upper := by decide +kernel
  accepted := by decide +kernel

def leaf1207 : Leaf 80 where
  rectangle := ⟨(501/1600),(1003/3200),(4223/6400),(1057/1600)⟩
  data := momentData0005
  roots := ![186866593524477911347,9146439168132843535,627624900750404244995,22383091006764725276,12091139820480128817]
  phase_lower := by decide +kernel
  phase_upper := by decide +kernel
  accepted := by decide +kernel

def leaf1208 : Leaf 80 where
  rectangle := ⟨(501/1600),(1003/3200),(2109/3200),(4223/6400)⟩
  data := momentData0005
  roots := ![200821051821651843658,9153482019045325050,627630119249388451381,22383091006764725276,12091139820480128817]
  phase_lower := by decide +kernel
  phase_upper := by decide +kernel
  accepted := by decide +kernel

def leaf1209 : Leaf 80 where
  rectangle := ⟨(1003/3200),(251/800),(4213/6400),(2109/3200)⟩
  data := momentData0005
  roots := ![221731681839034979629,7644948162985951920,627663842849910420317,22383062413050068375,12091140008039734776]
  phase_lower := by decide +kernel
  phase_upper := by decide +kernel
  accepted := by decide +kernel

def leaf1210 : Leaf 80 where
  rectangle := ⟨(1003/3200),(251/800),(263/400),(4213/6400)⟩
  data := momentData0005
  roots := ![236043272307747552998,7650640713377459461,627668905285443370492,22383062413050068375,12091140008039734776]
  phase_lower := by decide +kernel
  phase_upper := by decide +kernel
  accepted := by decide +kernel

def leaf1211 : Leaf 80 where
  rectangle := ⟨(501/1600),(1003/3200),(4213/6400),(2109/3200)⟩
  data := momentData0005
  roots := ![214909723749563500836,9160432428170815491,627635259568551906401,22383091006764725276,12091139820480128817]
  phase_lower := by decide +kernel
  phase_upper := by decide +kernel
  accepted := by decide +kernel

def leaf1212 : Leaf 80 where
  rectangle := ⟨(501/1600),(1003/3200),(263/400),(4213/6400)⟩
  data := momentData0005
  roots := ![229132812341183913171,9167290112389417560,627640321128122879054,22383091006764725276,12091139820480128817]
  phase_lower := by decide +kernel
  phase_upper := by decide +kernel
  accepted := by decide +kernel

def leaf1213 : Leaf 80 where
  rectangle := ⟨(1001/3200),(501/1600),(4223/6400),(1057/1600)⟩
  data := momentData0005
  roots := ![180228148669753210659,10656529891306442561,627596405560895844168,22383119486620690429,12091139633853224794]
  phase_lower := by decide +kernel
  phase_upper := by decide +kernel
  accepted := by decide +kernel

def leaf1214 : Leaf 80 where
  rectangle := ⟨(1001/3200),(501/1600),(2109/3200),(4223/6400)⟩
  data := momentData0005
  roots := ![194094256390250245349,10664766081104697761,627601623184324291007,22383119486620690429,12091139633853224794]
  phase_lower := by decide +kernel
  phase_upper := by decide +kernel
  accepted := by decide +kernel

def leaf1215 : Leaf 80 where
  rectangle := ⟨(5/16),(1001/3200),(4223/6400),(1057/1600)⟩
  data := momentData0005
  roots := ![173596307758949179131,12163606256576813801,627567996529274979087,22383147852957719642,12091139448155223339]
  phase_lower := by decide +kernel
  phase_upper := by decide +kernel
  accepted := by decide +kernel

end Erdos513.Certificates.ArithmeticA8Data
