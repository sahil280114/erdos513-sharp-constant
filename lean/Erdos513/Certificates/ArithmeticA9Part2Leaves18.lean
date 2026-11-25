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

def leaf0576 : Leaf 80 window where
  rectangle := ⟨(1433/6400),(5751/25600),(7/10),(561/800)⟩
  data := momentData0000
  roots := ![-822888426634177890072,288708411420884256242,472462654208945326,21809017934040352,1535797747217753,1758557879163845314,41244502962387272]
  phase_lower := by decide +kernel
  phase_upper := by decide +kernel
  accepted := by decide +kernel

def leaf0577 : Leaf 80 window where
  rectangle := ⟨(1433/6400),(5751/25600),(561/800),(281/400)⟩
  data := momentData0000
  roots := ![-793258795291890324505,265829035453758904536,473883937134461612,21809837440076816,1535797747217753,1758557879163845314,41244502962387272]
  phase_lower := by decide +kernel
  phase_upper := by decide +kernel
  accepted := by decide +kernel

def leaf0578 : Leaf 80 window where
  rectangle := ⟨(2847/12800),(1433/6400),(143/200),(18/25)⟩
  data := momentData0000
  roots := ![-77820289617241824585,482633659559977398771,515682405182142808,22335205927177439,1535891810522477,1758557879162814134,41244502962387272]
  phase_lower := by decide +kernel
  phase_upper := by decide +kernel
  accepted := by decide +kernel

def leaf0579 : Leaf 80 window where
  rectangle := ⟨(2847/12800),(1433/6400),(71/100),(143/200)⟩
  data := momentData0000
  roots := ![-215352831564910428005,393427799132709628804,510933811858930078,22326990290222798,1535891810522477,1758557879162814134,41244502962387272]
  phase_lower := by decide +kernel
  phase_upper := by decide +kernel
  accepted := by decide +kernel

def leaf0580 : Leaf 80 window where
  rectangle := ⟨(707/3200),(2847/12800),(143/200),(18/25)⟩
  data := momentData0000
  roots := ![-102033125947091553766,488265439435167833691,531949903242041958,22375142339295257,1535981932720142,1758557879157658237,41244502962387272]
  phase_lower := by decide +kernel
  phase_upper := by decide +kernel
  accepted := by decide +kernel

def leaf0581 : Leaf 80 window where
  rectangle := ⟨(707/3200),(2847/12800),(71/100),(143/200)⟩
  data := momentData0000
  roots := ![-241335960865420799644,399030018084721253473,527025575998156072,22366702752512119,1535981932720142,1758557879157658237,41244502962387272]
  phase_lower := by decide +kernel
  phase_upper := by decide +kernel
  accepted := by decide +kernel

def leaf0582 : Leaf 80 window where
  rectangle := ⟨(2847/12800),(1433/6400),(141/200),(71/100)⟩
  data := momentData0000
  roots := ![-345520417318590826831,327322852932155045846,505810175007512094,22317353871333171,1535891810522477,1758557879162814134,41244502962387272]
  phase_lower := by decide +kernel
  phase_upper := by decide +kernel
  accepted := by decide +kernel

def leaf0583 : Leaf 80 window where
  rectangle := ⟨(5713/25600),(1433/6400),(281/400),(141/200)⟩
  data := momentData0000
  roots := ![-666803466614448927819,273854237061468836947,487145177880377882,21978456819819814,1535845369945587,1758557879161439228,41244502962387272]
  phase_lower := by decide +kernel
  phase_upper := by decide +kernel
  accepted := by decide +kernel

def leaf0584 : Leaf 80 window where
  rectangle := ⟨(5713/25600),(1433/6400),(7/10),(561/800)⟩
  data := momentData0000
  roots := ![-837769012541324287431,289939755709356881695,480316475046688626,21831420664097870,1535845369945587,1758557879161439228,41244502962387272]
  phase_lower := by decide +kernel
  phase_upper := by decide +kernel
  accepted := by decide +kernel

def leaf0585 : Leaf 80 window where
  rectangle := ⟨(5713/25600),(1433/6400),(561/800),(281/400)⟩
  data := momentData0000
  roots := ![-807916009156578971917,267073998909720000482,481765044807876533,21832246879148610,1535845369945587,1758557879161439228,41244502962387272]
  phase_lower := by decide +kernel
  phase_upper := by decide +kernel
  accepted := by decide +kernel

def leaf0586 : Leaf 80 window where
  rectangle := ⟨(2847/12800),(5713/25600),(281/400),(141/200)⟩
  data := momentData0000
  roots := ![-681134856122157494009,275107421682697663513,495039568034949840,22000119443726889,1535891810522477,1758557879159033143,41244502962387272]
  phase_lower := by decide +kernel
  phase_upper := by decide +kernel
  accepted := by decide +kernel

def leaf0587 : Leaf 80 window where
  rectangle := ⟨(2847/12800),(5713/25600),(7/10),(561/800)⟩
  data := momentData0000
  roots := ![-852600767664081457398,291162913004360517755,488092323529948689,21853833234668063,1535891810522477,1758557879159033143,41244502962387272]
  phase_lower := by decide +kernel
  phase_upper := by decide +kernel
  accepted := by decide +kernel

def leaf0588 : Leaf 80 window where
  rectangle := ⟨(2847/12800),(5713/25600),(561/800),(281/400)⟩
  data := momentData0000
  roots := ![-822525132588733809307,268310685154972177873,489567909135509998,21854665992667425,1535891810522477,1758557879159033143,41244502962387272]
  phase_lower := by decide +kernel
  phase_upper := by decide +kernel
  accepted := by decide +kernel

def leaf0589 : Leaf 80 window where
  rectangle := ⟨(707/3200),(2847/12800),(141/200),(71/100)⟩
  data := momentData0000
  roots := ![-373277709188847390877,332004061234705293331,521714264626974826,22356849956705960,1535981932720142,1758557879157658237,41244502962387272]
  phase_lower := by decide +kernel
  phase_upper := by decide +kernel
  accepted := by decide +kernel

def leaf0590 : Leaf 80 window where
  rectangle := ⟨(227/1024),(2847/12800),(281/400),(141/200)⟩
  data := momentData0000
  roots := ![-695419078495093097863,276352247143086742798,502855322690836196,22021792030420860,1535937069055652,1758557879156283331,41244502962387272]
  phase_lower := by decide +kernel
  phase_upper := by decide +kernel
  accepted := by decide +kernel

def leaf0591 : Leaf 80 window where
  rectangle := ⟨(227/1024),(2847/12800),(7/10),(561/800)⟩
  data := momentData0000
  roots := ![-867383692002449399969,292377910613226308100,495790717445075444,21877280187018466,1535937069055652,1758557879156283331,41244502962387272]
  phase_lower := by decide +kernel
  phase_upper := by decide +kernel
  accepted := by decide +kernel

def leaf0592 : Leaf 80 window where
  rectangle := ⟨(227/1024),(2847/12800),(561/800),(281/400)⟩
  data := momentData0000
  roots := ![-837086165588354836674,269539121796653605958,497293049703858030,21877084731268608,1535937069055652,1758557879156283331,41244502962387272]
  phase_lower := by decide +kernel
  phase_upper := by decide +kernel
  accepted := by decide +kernel

def leaf0593 : Leaf 80 window where
  rectangle := ⟨(707/3200),(227/1024),(281/400),(141/200)⟩
  data := momentData0000
  roots := ![-709656133733255739381,277588741414745261075,510592965778674610,22043464814386607,1535981932720142,1758557879154220972,41244502962387272]
  phase_lower := by decide +kernel
  phase_upper := by decide +kernel
  accepted := by decide +kernel

def leaf0594 : Leaf 80 window where
  rectangle := ⟨(707/3200),(227/1024),(7/10),(561/800)⟩
  data := momentData0000
  roots := ![-882117785556428115146,293584775843285396416,503412172853467254,21901000686251477,1535981932720142,1758557879154220972,41244502962387272]
  phase_lower := by decide +kernel
  phase_upper := by decide +kernel
  accepted := by decide +kernel

def leaf0595 : Leaf 80 window where
  rectangle := ⟨(707/3200),(227/1024),(561/800),(281/400)⟩
  data := momentData0000
  roots := ![-851599108155442054017,270759336441902453993,504940984368466107,21899493408671303,1535981932720142,1758557879154220972,41244502962387272]
  phase_lower := by decide +kernel
  phase_upper := by decide +kernel
  accepted := by decide +kernel

def leaf0596 : Leaf 80 window where
  rectangle := ⟨(2809/12800),(707/3200),(143/200),(18/25)⟩
  data := momentData0000
  roots := ![-126088337038032528619,493821981130050270534,547892774613875854,22415154772366591,1536069688555984,1758557879153189793,41244502962387272]
  phase_lower := by decide +kernel
  phase_upper := by decide +kernel
  accepted := by decide +kernel

def leaf0597 : Leaf 80 window where
  rectangle := ⟨(2809/12800),(707/3200),(71/100),(143/200)⟩
  data := momentData0000
  roots := ![-267149654347108090384,404557392487098460938,542796223036692152,22406500215442686,1536069688555984,1758557879153189793,41244502962387272]
  phase_lower := by decide +kernel
  phase_upper := by decide +kernel
  accepted := by decide +kernel

def leaf0598 : Leaf 80 window where
  rectangle := ⟨(279/1280),(2809/12800),(143/200),(18/25)⟩
  data := momentData0000
  roots := ![-149985922890064749142,499303790603351035981,563515367029788411,22455168998072148,1536153897962660,1758557879148721349,41244502962387272]
  phase_lower := by decide +kernel
  phase_upper := by decide +kernel
  accepted := by decide +kernel

def leaf0599 : Leaf 80 window where
  rectangle := ⟨(279/1280),(2809/12800),(71/100),(143/200)⟩
  data := momentData0000
  roots := ![-292793912009972300222,410010425660159272287,558250053666249039,22446308111611971,1536153897962660,1758557879148721349,41244502962387272]
  phase_lower := by decide +kernel
  phase_upper := by decide +kernel
  accepted := by decide +kernel

def leaf0600 : Leaf 80 window where
  rectangle := ⟨(2809/12800),(707/3200),(141/200),(71/100)⟩
  data := momentData0000
  roots := ![-400853728152915799075,336657358897531559471,537300985026467325,22396439957528248,1536069688555984,1758557879153189793,41244502962387272]
  phase_lower := by decide +kernel
  phase_upper := by decide +kernel
  accepted := by decide +kernel

def leaf0601 : Leaf 80 window where
  rectangle := ⟨(5637/25600),(707/3200),(281/400),(141/200)⟩
  data := momentData0000
  roots := ![-723846021836645418563,278816932469782404618,518253019477844713,22065128382454937,1536026008026720,1758557879152158613,41244502962387272]
  phase_lower := by decide +kernel
  phase_upper := by decide +kernel
  accepted := by decide +kernel

def leaf0602 : Leaf 80 window where
  rectangle := ⟨(5637/25600),(707/3200),(7/10),(561/800)⟩
  data := momentData0000
  roots := ![-896803048326017602928,294783536001868926384,510957204091570907,21924671557648492,1536026008026720,1758557879152158613,41244502962387272]
  phase_lower := by decide +kernel
  phase_upper := by decide +kernel
  accepted := by decide +kernel

def leaf0603 : Leaf 80 window where
  rectangle := ⟨(5637/25600),(707/3200),(561/800),(281/400)⟩
  data := momentData0000
  roots := ![-866063960289995461338,271971356697856891225,512512229253929174,21922458344501703,1536026008026720,1758557879152158613,41244502962387272]
  phase_lower := by decide +kernel
  phase_upper := by decide +kernel
  accepted := by decide +kernel

def leaf0604 : Leaf 80 window where
  rectangle := ⟨(2809/12800),(5637/25600),(281/400),(141/200)⟩
  data := momentData0000
  roots := ![-737988742805262135408,280036848280307359697,525836004216468110,22086773665226077,1536069688555984,1758557879149752528,41244502962387272]
  phase_lower := by decide +kernel
  phase_upper := by decide +kernel
  accepted := by decide +kernel

def leaf0605 : Leaf 80 window where
  rectangle := ⟨(2809/12800),(5637/25600),(7/10),(561/800)⟩
  data := momentData0000
  roots := ![-911439480311217863315,295974218396308041684,518426323770881618,21948284455115295,1536069688555984,1758557879149752528,41244502962387272]
  phase_lower := by decide +kernel
  phase_upper := by decide +kernel
  accepted := by decide +kernel

def leaf0606 : Leaf 80 window where
  rectangle := ⟨(2809/12800),(5637/25600),(561/800),(281/400)⟩
  data := momentData0000
  roots := ![-880480721992015058636,273175210171655086905,520007298753891633,21946084372316913,1536069688555984,1758557879149752528,41244502962387272]
  phase_lower := by decide +kernel
  phase_upper := by decide +kernel
  accepted := by decide +kernel

def leaf0607 : Leaf 80 window where
  rectangle := ⟨(279/1280),(2809/12800),(141/200),(71/100)⟩
  data := momentData0000
  roots := ![-428248474210796051423,341280399470030334768,552574586665635160,22436048959989617,1536153897962660,1758557879148721349,41244502962387272]
  phase_lower := by decide +kernel
  phase_upper := by decide +kernel
  accepted := by decide +kernel

end Erdos513.Certificates.ArithmeticA9Part2Data
