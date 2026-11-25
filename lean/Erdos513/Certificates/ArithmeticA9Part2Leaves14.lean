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

def leaf0448 : Leaf 80 window where
  rectangle := ⟨(3189/12800),(401/1600),(71/100),(143/200)⟩
  data := momentData0000
  roots := ![458990928776511366501,279215654846471003277,161294715072274070,21750489212414469,1533652011537775,1758557879289649205,41244502962387272]
  phase_lower := by decide +kernel
  phase_upper := by decide +kernel
  accepted := by decide +kernel

def leaf0449 : Leaf 80 window where
  rectangle := ⟨(317/1280),(3189/12800),(143/200),(18/25)⟩
  data := momentData0000
  roots := ![583965909254764868428,374891686088805741844,185112088454814245,21770917053473810,1533811627107712,1758557879280368591,41244502962387272]
  phase_lower := by decide +kernel
  phase_upper := by decide +kernel
  accepted := by decide +kernel

def leaf0450 : Leaf 80 window where
  rectangle := ⟨(317/1280),(3189/12800),(71/100),(143/200)⟩
  data := momentData0000
  roots := ![411621339554453436835,286251143466283743552,183935058546906962,21768254781853517,1533811627107712,1758557879280368591,41244502962387272]
  phase_lower := by decide +kernel
  phase_upper := by decide +kernel
  accepted := by decide +kernel

def leaf0451 : Leaf 80 window where
  rectangle := ⟨(3189/12800),(401/1600),(141/200),(71/100)⟩
  data := momentData0000
  roots := ![302019136970013750558,242810442367827194414,160249400052598466,21746725233974599,1533652011537775,1758557879289649205,41244502962387272]
  phase_lower := by decide +kernel
  phase_upper := by decide +kernel
  accepted := by decide +kernel

def leaf0452 : Leaf 80 window where
  rectangle := ⟨(6397/25600),(401/1600),(281/400),(141/200)⟩
  data := momentData0000
  roots := ![-119460132578147629046,222936416864863993393,146011968607862679,21322689031841722,1533570029676957,1758557879286899394,41244502962387272]
  phase_lower := by decide +kernel
  phase_upper := by decide +kernel
  accepted := by decide +kernel

def leaf0453 : Leaf 80 window where
  rectangle := ⟨(6397/25600),(401/1600),(7/10),(281/400)⟩
  data := momentData0000
  roots := ![-162619833576598975083,269513659386530230586,145470084274265066,21321037828226243,1533570029676957,1758557879286899394,41244502962387272]
  phase_lower := by decide +kernel
  phase_upper := by decide +kernel
  accepted := by decide +kernel

def leaf0454 : Leaf 80 window where
  rectangle := ⟨(3189/12800),(6397/25600),(281/400),(141/200)⟩
  data := momentData0000
  roots := ![-135489538937682839340,224509160701041779818,157100948132517430,21333750724668892,1533652011537775,1758557879282430949,41244502962387272]
  phase_lower := by decide +kernel
  phase_upper := by decide +kernel
  accepted := by decide +kernel

def leaf0455 : Leaf 80 window where
  rectangle := ⟨(3189/12800),(6397/25600),(7/10),(281/400)⟩
  data := momentData0000
  roots := ![-179148036964491271038,271052540311036092500,156484706559480909,21332044264414599,1533652011537775,1758557879282430949,41244502962387272]
  phase_lower := by decide +kernel
  phase_upper := by decide +kernel
  accepted := by decide +kernel

def leaf0456 : Leaf 80 window where
  rectangle := ⟨(317/1280),(3189/12800),(141/200),(71/100)⟩
  data := momentData0000
  roots := ![251407224884174569026,247210150516233392536,182625631124960574,21764044238594082,1533811627107712,1758557879280368591,41244502962387272]
  phase_lower := by decide +kernel
  phase_upper := by decide +kernel
  accepted := by decide +kernel

def leaf0457 : Leaf 80 window where
  rectangle := ⟨(6359/25600),(3189/12800),(281/400),(141/200)⟩
  data := momentData0000
  roots := ![-151471778162445087298,226072538380449113136,168091264317684522,21345487642881300,1533732412567807,1758557879277618779,41244502962387272]
  phase_lower := by decide +kernel
  phase_upper := by decide +kernel
  accepted := by decide +kernel

def leaf0458 : Leaf 80 window where
  rectangle := ⟨(6359/25600),(3189/12800),(7/10),(281/400)⟩
  data := momentData0000
  roots := ![-195627591842166612157,272582256092738152054,167401327290821160,21343727022151574,1533732412567807,1758557879277618779,41244502962387272]
  phase_lower := by decide +kernel
  phase_upper := by decide +kernel
  accepted := by decide +kernel

def leaf0459 : Leaf 80 window where
  rectangle := ⟨(317/1280),(6359/25600),(281/400),(141/200)⟩
  data := momentData0000
  roots := ![-167406850252434372920,227626577875195179623,178983504139290609,21357871094478562,1533811627107712,1758557879273150334,41244502962387272]
  phase_lower := by decide +kernel
  phase_upper := by decide +kernel
  accepted := by decide +kernel

def leaf0460 : Leaf 80 window where
  rectangle := ⟨(317/1280),(6359/25600),(7/10),(281/400)⟩
  data := momentData0000
  roots := ![-212058498209624998439,274102834105346296919,178220529505887152,21356057393707012,1533811627107712,1758557879273150334,41244502962387272]
  phase_lower := by decide +kernel
  phase_upper := by decide +kernel
  accepted := by decide +kernel

def leaf0461 : Leaf 80 window where
  rectangle := ⟨(3151/12800),(317/1280),(143/200),(18/25)⟩
  data := momentData0000
  roots := ![540088728879488282317,381879926714360126815,207591846027362610,21791766057986374,1533966497449640,1758557879271087976,41244502962387272]
  phase_lower := by decide +kernel
  phase_upper := by decide +kernel
  accepted := by decide +kernel

def leaf0462 : Leaf 80 window where
  rectangle := ⟨(3151/12800),(317/1280),(71/100),(143/200)⟩
  data := momentData0000
  roots := ![364528198247317376008,293202727770737687053,206171914483988728,21788667046641508,1533966497449640,1758557879271087976,41244502962387272]
  phase_lower := by decide +kernel
  phase_upper := by decide +kernel
  accepted := by decide +kernel

def leaf0463 : Leaf 80 window where
  rectangle := ⟨(783/3200),(3151/12800),(143/200),(18/25)⟩
  data := momentData0000
  roots := ![496468726525589137479,388784327861258960073,229668580813159057,21815028479657307,1534117018014274,1758557879262494814,41244502962387272]
  phase_lower := by decide +kernel
  phase_upper := by decide +kernel
  accepted := by decide +kernel

def leaf0464 : Leaf 80 window where
  rectangle := ⟨(783/3200),(3151/12800),(71/100),(143/200)⟩
  data := momentData0000
  roots := ![317711504855103184022,300070911080150854865,228010105468500426,21811508619418636,1534117018014274,1758557879262494814,41244502962387272]
  phase_lower := by decide +kernel
  phase_upper := by decide +kernel
  accepted := by decide +kernel

def leaf0465 : Leaf 80 window where
  rectangle := ⟨(3151/12800),(317/1280),(141/200),(71/100)⟩
  data := momentData0000
  roots := ![201091073855800273355,251689918349782465618,204603084669625799,21784026470966702,1533966497449640,1758557879271087976,41244502962387272]
  phase_lower := by decide +kernel
  phase_upper := by decide +kernel
  accepted := by decide +kernel

def leaf0466 : Leaf 80 window where
  rectangle := ⟨(6321/25600),(317/1280),(281/400),(141/200)⟩
  data := momentData0000
  roots := ![-183294755207650696205,229171307157389165551,189778252822004308,21370873066039804,1533889655341313,1758557879268681890,41244502962387272]
  phase_lower := by decide +kernel
  phase_upper := by decide +kernel
  accepted := by decide +kernel

def leaf0467 : Leaf 80 window where
  rectangle := ⟨(6321/25600),(317/1280),(7/10),(281/400)⟩
  data := momentData0000
  roots := ![-228440756066866429885,275614301722570414759,188942894502775791,21369007349814934,1533889655341313,1758557879268681890,41244502962387272]
  phase_lower := by decide +kernel
  phase_upper := by decide +kernel
  accepted := by decide +kernel

def leaf0468 : Leaf 80 window where
  rectangle := ⟨(3151/12800),(6321/25600),(281/400),(141/200)⟩
  data := momentData0000
  roots := ![-199135493028094057154,230706754199140257192,200476093839236217,21384466216501580,1533966497449640,1758557879264213446,41244502962387272]
  phase_lower := by decide +kernel
  phase_upper := by decide +kernel
  accepted := by decide +kernel

def leaf0469 : Leaf 80 window where
  rectangle := ⟨(3151/12800),(6321/25600),(7/10),(281/400)⟩
  data := momentData0000
  roots := ![-244774365413890906495,277116686318120393237,199569001840079573,21382549533474142,1533966497449640,1758557879264213446,41244502962387272]
  phase_lower := by decide +kernel
  phase_upper := by decide +kernel
  accepted := by decide +kernel

def leaf0470 : Leaf 80 window where
  rectangle := ⟨(783/3200),(3151/12800),(141/200),(71/100)⟩
  data := momentData0000
  roots := ![151070683884890863542,256238532139588099748,226186526939303540,21806454103902540,1534117018014274,1758557879262494814,41244502962387272]
  phase_lower := by decide +kernel
  phase_upper := by decide +kernel
  accepted := by decide +kernel

def leaf0471 : Leaf 80 window where
  rectangle := ⟨(6283/25600),(3151/12800),(281/400),(141/200)⟩
  data := momentData0000
  roots := ![-214929063713764455767,232232946972557640820,211077608913138905,21398623870496082,1534042153610937,1758557879260088728,41244502962387272]
  phase_lower := by decide +kernel
  phase_upper := by decide +kernel
  accepted := by decide +kernel

def leaf0472 : Leaf 80 window where
  rectangle := ⟨(6283/25600),(3151/12800),(7/10),(281/400)⟩
  data := momentData0000
  roots := ![-261059326250698428268,278610015265706120022,210099429336886563,21396657253308087,1534042153610937,1758557879260088728,41244502962387272]
  phase_lower := by decide +kernel
  phase_upper := by decide +kernel
  accepted := by decide +kernel

def leaf0473 : Leaf 80 window where
  rectangle := ⟨(783/3200),(6283/25600),(281/400),(141/200)⟩
  data := momentData0000
  roots := ![-230675467264661892044,233749913449750502707,221583378014606906,21413320011283128,1534117018014274,1758557879255620284,41244502962387272]
  phase_lower := by decide +kernel
  phase_upper := by decide +kernel
  accepted := by decide +kernel

def leaf0474 : Leaf 80 window where
  rectangle := ⟨(783/3200),(6283/25600),(7/10),(281/400)⟩
  data := momentData0000
  roots := ![-277295638577288995205,280094315939037482779,220534753072780409,21411304476517496,1534117018014274,1758557879255620284,41244502962387272]
  phase_lower := by decide +kernel
  phase_upper := by decide +kernel
  accepted := by decide +kernel

def leaf0475 : Leaf 80 window where
  rectangle := ⟨(3113/12800),(783/3200),(143/200),(18/25)⟩
  data := momentData0000
  roots := ![453105902193067433913,395605395488228568303,251347138839040842,21840497572137440,1534262796105760,1758557879253901652,41244502962387272]
  phase_lower := by decide +kernel
  phase_upper := by decide +kernel
  accepted := by decide +kernel

def leaf0476 : Leaf 80 window where
  rectangle := ⟨(3113/12800),(783/3200),(71/100),(143/200)⟩
  data := momentData0000
  roots := ![271171259377810860871,306856196714841268077,249454425091352539,21836572331672089,1534262796105760,1758557879253901652,41244502962387272]
  phase_lower := by decide +kernel
  phase_upper := by decide +kernel
  accepted := by decide +kernel

def leaf0477 : Leaf 80 window where
  rectangle := ⟨(1547/6400),(3113/12800),(143/200),(18/25)⟩
  data := momentData0000
  roots := ![410000255881923171623,402343635553995278189,272632336820392676,21867976602536330,1534404620955414,1758557879245652216,41244502962387272]
  phase_lower := by decide +kernel
  phase_upper := by decide +kernel
  accepted := by decide +kernel

def leaf0478 : Leaf 80 window where
  rectangle := ⟨(1547/6400),(3113/12800),(71/100),(143/200)⟩
  data := momentData0000
  roots := ![224907461815440406561,313559087995126947775,270509637949384975,21863661022336315,1534404620955414,1758557879245652216,41244502962387272]
  phase_lower := by decide +kernel
  phase_upper := by decide +kernel
  accepted := by decide +kernel

def leaf0479 : Leaf 80 window where
  rectangle := ⟨(3113/12800),(783/3200),(141/200),(71/100)⟩
  data := momentData0000
  roots := ![101346054971446339587,260845642912566246545,247380695531532982,21831119521895304,1534262796105760,1758557879253901652,41244502962387272]
  phase_lower := by decide +kernel
  phase_upper := by decide +kernel
  accepted := by decide +kernel

end Erdos513.Certificates.ArithmeticA9Part2Data
