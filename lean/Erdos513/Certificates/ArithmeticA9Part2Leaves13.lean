import Erdos513.Certificates.ArithmeticA9Part2Moments

/- Original A9 rows, Howe--Huffman--Kohlmeyer--Kruer, Hexagon 2611.00583v1.
AI-assisted certificate generation. Every proof field is kernel checked;
the external arithmetic only proposes witnesses. -/
set_option maxHeartbeats 0
set_option maxRecDepth 300000
set_option Elab.async false

namespace Erdos513.Certificates.ArithmeticA9Part2Data
open ArithmeticWindowCertificate ArithmeticRows EndpointInterval
open ArithmeticGroupedMoments

def leaf0416 : Leaf 80 window where
  rectangle := ⟨(821/3200),(2631/10240),(561/800),(281/400)⟩
  data := momentData0000
  roots := ![-23244675000499607988,201722433993507081636,43085900460949269,21038218592944482,1532778363912277,1758557879329521477,41244502962387272]
  phase_lower := by decide +kernel
  phase_upper := by decide +kernel
  accepted := by decide +kernel

def leaf0417 : Leaf 80 window where
  rectangle := ⟨(653/2560),(821/3200),(143/200),(18/25)⟩
  data := momentData0000
  roots := ![807209481451809418104,338675182225779107361,66677071916102869,21710835075379318,1532963306503778,1758557879330896383,41244502962387272]
  phase_lower := by decide +kernel
  phase_upper := by decide +kernel
  accepted := by decide +kernel

def leaf0418 : Leaf 80 window where
  rectangle := ⟨(653/2560),(821/3200),(71/100),(143/200)⟩
  data := momentData0000
  roots := ![651233764813961773545,250224590807271652666,66679688108464201,21710608895174450,1532963306503778,1758557879330896383,41244502962387272]
  phase_lower := by decide +kernel
  phase_upper := by decide +kernel
  accepted := by decide +kernel

def leaf0419 : Leaf 80 window where
  rectangle := ⟨(1623/6400),(653/2560),(143/200),(18/25)⟩
  data := momentData0000
  roots := ![762046410969645625621,346090209625506151156,91064883859517259,21716151855892187,1533143101364234,1758557879320240862,41244502962387272]
  phase_lower := by decide +kernel
  phase_upper := by decide +kernel
  accepted := by decide +kernel

def leaf0420 : Leaf 80 window where
  rectangle := ⟨(1623/6400),(653/2560),(71/100),(143/200)⟩
  data := momentData0000
  roots := ![602758383932216368526,257600729891699790919,90904098662199458,21715403541994418,1533143101364234,1758557879320240862,41244502962387272]
  phase_lower := by decide +kernel
  phase_upper := by decide +kernel
  accepted := by decide +kernel

def leaf0421 : Leaf 80 window where
  rectangle := ⟨(653/2560),(821/3200),(141/200),(71/100)⟩
  data := momentData0000
  roots := ![507424395888019335266,226269265509130253578,66678627979890470,21708804891485558,1532963306503778,1758557879330896383,41244502962387272]
  phase_lower := by decide +kernel
  phase_upper := by decide +kernel
  accepted := by decide +kernel

def leaf0422 : Leaf 80 window where
  rectangle := ⟨(6549/25600),(821/3200),(281/400),(141/200)⟩
  data := momentData0000
  roots := ![56939410185380233238,210013927878603037469,54046430467797113,21262174626763622,1532871429497930,1758557879327802845,41244502962387272]
  phase_lower := by decide +kernel
  phase_upper := by decide +kernel
  accepted := by decide +kernel

def leaf0423 : Leaf 80 window where
  rectangle := ⟨(6549/25600),(821/3200),(7/10),(561/800)⟩
  data := momentData0000
  roots := ![-2631632896125825958,227628220165968546670,53631166925334596,21071616916030492,1532871429497930,1758557879327802845,41244502962387272]
  phase_lower := by decide +kernel
  phase_upper := by decide +kernel
  accepted := by decide +kernel

def leaf0424 : Leaf 80 window where
  rectangle := ⟨(6549/25600),(821/3200),(561/800),(281/400)⟩
  data := momentData0000
  roots := ![-25367094346157235327,204073620226173156132,53632856447003361,21071927362022217,1532871429497930,1758557879327802845,41244502962387272]
  phase_lower := by decide +kernel
  phase_upper := by decide +kernel
  accepted := by decide +kernel

def leaf0425 : Leaf 80 window where
  rectangle := ⟨(653/2560),(6549/25600),(281/400),(141/200)⟩
  data := momentData0000
  roots := ![-1687562677909301844,211662607964875154558,65577804496203659,21266718530576274,1532963306503778,1758557879322646948,41244502962387272]
  phase_lower := by decide +kernel
  phase_upper := by decide +kernel
  accepted := by decide +kernel

def leaf0426 : Leaf 80 window where
  rectangle := ⟨(653/2560),(6549/25600),(7/10),(561/800)⟩
  data := momentData0000
  roots := ![-39717044089727580377,229237437908869639281,65078571347322350,21077365651632536,1532963306503778,1758557879322646948,41244502962387272]
  phase_lower := by decide +kernel
  phase_upper := by decide +kernel
  accepted := by decide +kernel

def leaf0427 : Leaf 80 window where
  rectangle := ⟨(653/2560),(6549/25600),(561/800),(281/400)⟩
  data := momentData0000
  roots := ![-62222182639728567296,205700620095325861263,65084367081497136,21077694333591408,1532963306503778,1758557879322646948,41244502962387272]
  phase_lower := by decide +kernel
  phase_upper := by decide +kernel
  accepted := by decide +kernel

def leaf0428 : Leaf 80 window where
  rectangle := ⟨(1623/6400),(653/2560),(141/200),(71/100)⟩
  data := momentData0000
  roots := ![455629439572320610302,230217752327539690388,90679949314683669,21713082686111617,1533143101364234,1758557879320240862,41244502962387272]
  phase_lower := by decide +kernel
  phase_upper := by decide +kernel
  accepted := by decide +kernel

def leaf0429 : Leaf 80 window where
  rectangle := ⟨(6511/25600),(653/2560),(281/400),(141/200)⟩
  data := momentData0000
  roots := ![-22293184590704158221,213301698117503328359,77373070020289516,21272192198080345,1533053995143520,1758557879317491050,41244502962387272]
  phase_lower := by decide +kernel
  phase_upper := by decide +kernel
  accepted := by decide +kernel

def leaf0430 : Leaf 80 window where
  rectangle := ⟨(6511/25600),(653/2560),(7/10),(281/400)⟩
  data := momentData0000
  roots := ![9585883203657828213,260086372912861500296,77291448648351169,21270896413872005,1533053995143520,1758557879317491050,41244502962387272]
  phase_lower := by decide +kernel
  phase_upper := by decide +kernel
  accepted := by decide +kernel

def leaf0431 : Leaf 80 window where
  rectangle := ⟨(1623/6400),(6511/25600),(281/400),(141/200)⟩
  data := momentData0000
  roots := ![-38605593758877142532,214931226308596745144,89066454146779396,21278561349181649,1533143101364234,1758557879311991427,41244502962387272]
  phase_lower := by decide +kernel
  phase_upper := by decide +kernel
  accepted := by decide +kernel

def leaf0432 : Leaf 80 window where
  rectangle := ⟨(1623/6400),(6511/25600),(7/10),(281/400)⟩
  data := momentData0000
  roots := ![-30957831088486066535,261680819542097817342,88906421458696019,21277203410605114,1533143101364234,1758557879311991427,41244502962387272]
  phase_lower := by decide +kernel
  phase_upper := by decide +kernel
  accepted := by decide +kernel

def leaf0433 : Leaf 80 window where
  rectangle := ⟨(3227/12800),(1623/6400),(143/200),(18/25)⟩
  data := momentData0000
  roots := ![717140518508859274412,353418867752946009818,115205779076496842,21725072521838987,1533317750304493,1758557879309585341,41244502962387272]
  phase_lower := by decide +kernel
  phase_upper := by decide +kernel
  accepted := by decide +kernel

def leaf0434 : Leaf 80 window where
  rectangle := ⟨(3227/12800),(1623/6400),(71/100),(143/200)⟩
  data := momentData0000
  roots := ![554559450965392832345,264890951379497048045,114784130200077809,21723819893179442,1533317750304493,1758557879309585341,41244502962387272]
  phase_lower := by decide +kernel
  phase_upper := by decide +kernel
  accepted := by decide +kernel

def leaf0435 : Leaf 80 window where
  rectangle := ⟨(401/1600),(3227/12800),(143/200),(18/25)⟩
  data := momentData0000
  roots := ![672491804069450364476,360661662566825010029,138923974284849991,21737337606919086,1533486860907339,1758557879299617273,41244502962387272]
  phase_lower := by decide +kernel
  phase_upper := by decide +kernel
  accepted := by decide +kernel

def leaf0436 : Leaf 80 window where
  rectangle := ⟨(401/1600),(3227/12800),(71/100),(143/200)⟩
  data := momentData0000
  roots := ![506636965913491165003,272095758590981445135,138246032481038420,21735598130998300,1533486860907339,1758557879299617273,41244502962387272]
  phase_lower := by decide +kernel
  phase_upper := by decide +kernel
  accepted := by decide +kernel

def leaf0437 : Leaf 80 window where
  rectangle := ⟨(3227/12800),(1623/6400),(141/200),(71/100)⟩
  data := momentData0000
  roots := ![404130244314086771195,234300666158511295032,114281397038094944,21721000348972566,1533317750304493,1758557879309585341,41244502962387272]
  phase_lower := by decide +kernel
  phase_upper := by decide +kernel
  accepted := by decide +kernel

def leaf0438 : Leaf 80 window where
  rectangle := ⟨(6473/25600),(1623/6400),(281/400),(141/200)⟩
  data := momentData0000
  roots := ![-54870835792277164507,216551220510264591187,100657616301803144,21285792411999293,1533231019683112,1758557879306835529,41244502962387272]
  phase_lower := by decide +kernel
  phase_upper := by decide +kernel
  accepted := by decide +kernel

def leaf0439 : Leaf 80 window where
  rectangle := ⟨(6473/25600),(1623/6400),(7/10),(281/400)⟩
  data := momentData0000
  roots := ![-67683828552824980859,263265936786271006034,100419857959964475,21284373505774762,1533231019683112,1758557879306835529,41244502962387272]
  phase_lower := by decide +kernel
  phase_upper := by decide +kernel
  accepted := by decide +kernel

def leaf0440 : Leaf 80 window where
  rectangle := ⟨(3227/12800),(6473/25600),(281/400),(141/200)⟩
  data := momentData0000
  roots := ![-71088910690904224146,218161708694616052761,112147153968835570,21293852521470775,1533317750304493,1758557879302023359,41244502962387272]
  phase_lower := by decide +kernel
  phase_upper := by decide +kernel
  accepted := by decide +kernel

def leaf0441 : Leaf 80 window where
  rectangle := ⟨(3227/12800),(6473/25600),(7/10),(281/400)⟩
  data := momentData0000
  roots := ![-104302773655290977293,264841752019090954038,111832351626784387,21292373819814506,1533317750304493,1758557879302023359,41244502962387272]
  phase_lower := by decide +kernel
  phase_upper := by decide +kernel
  accepted := by decide +kernel

def leaf0442 : Leaf 80 window where
  rectangle := ⟨(401/1600),(3227/12800),(141/200),(71/100)⟩
  data := momentData0000
  roots := ![352926810113317817947,238502920291893741054,137469596544659863,21732297679797794,1533486860907339,1758557879299617273,41244502962387272]
  phase_lower := by decide +kernel
  phase_upper := by decide +kernel
  accepted := by decide +kernel

def leaf0443 : Leaf 80 window where
  rectangle := ⟨(1287/5120),(3227/12800),(281/400),(141/200)⟩
  data := momentData0000
  roots := ![-87259818454758321449,219762718833760316138,123535662880093468,21302709517220032,1533403293429907,1758557879296867462,41244502962387272]
  phase_lower := by decide +kernel
  phase_upper := by decide +kernel
  accepted := by decide +kernel

def leaf0444 : Leaf 80 window where
  rectangle := ⟨(1287/5120),(3227/12800),(7/10),(281/400)⟩
  data := momentData0000
  roots := ![-129417481270163518664,266408292614267549021,123144494194279185,21301172177571419,1533403293429907,1758557879296867462,41244502962387272]
  phase_lower := by decide +kernel
  phase_upper := by decide +kernel
  accepted := by decide +kernel

def leaf0445 : Leaf 80 window where
  rectangle := ⟨(401/1600),(1287/5120),(281/400),(141/200)⟩
  data := momentData0000
  roots := ![-103383559083839456416,221354278899806567590,134823737016535593,21312331940727590,1533486860907339,1758557879292055291,41244502962387272]
  phase_lower := by decide +kernel
  phase_upper := by decide +kernel
  accepted := by decide +kernel

def leaf0446 : Leaf 80 window where
  rectangle := ⟨(401/1600),(1287/5120),(7/10),(281/400)⟩
  data := momentData0000
  roots := ![-146042981678489724291,267965585945510678648,134356875658067881,21310737105505028,1533486860907339,1758557879292055291,41244502962387272]
  phase_lower := by decide +kernel
  phase_upper := by decide +kernel
  accepted := by decide +kernel

def leaf0447 : Leaf 80 window where
  rectangle := ⟨(3189/12800),(401/1600),(143/200),(18/25)⟩
  data := momentData0000
  roots := ![628100267651418895817,367819100025869478479,162224432757224156,21752698439765810,1533652011537775,1758557879289649205,41244502962387272]
  phase_lower := by decide +kernel
  phase_upper := by decide +kernel
  accepted := by decide +kernel

end Erdos513.Certificates.ArithmeticA9Part2Data
