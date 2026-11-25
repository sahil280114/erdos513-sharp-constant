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

def leaf0480 : Leaf 80 window where
  rectangle := ⟨(1249/5120),(783/3200),(281/400),(141/200)⟩
  data := momentData0000
  roots := ![-246374703680786365985,235257681602828029126,231993979363276737,21428529273308371,1534190696780969,1758557879251495566,41244502962387272]
  phase_lower := by decide +kernel
  phase_upper := by decide +kernel
  accepted := by decide +kernel

def leaf0481 : Leaf 80 window where
  rectangle := ⟨(1249/5120),(783/3200),(7/10),(281/400)⟩
  data := momentData0000
  roots := ![-293483302393662607306,281569615711824369174,230875547387840344,21426465821458204,1534190696780969,1758557879251495566,41244502962387272]
  phase_lower := by decide +kernel
  phase_upper := by decide +kernel
  accepted := by decide +kernel

def leaf0482 : Leaf 80 window where
  rectangle := ⟨(3113/12800),(1249/5120),(281/400),(141/200)⟩
  data := momentData0000
  roots := ![-262026772962137877590,236756279403899406351,242309989427526880,21444226934419086,1534262796105760,1758557879247370848,41244502962387272]
  phase_lower := by decide +kernel
  phase_upper := by decide +kernel
  accepted := by decide +kernel

def leaf0483 : Leaf 80 window where
  rectangle := ⟨(3113/12800),(1249/5120),(7/10),(281/400)⟩
  data := momentData0000
  roots := ![-309622317699819264570,283035941957776666872,241122384882641175,21442116549875582,1534262796105760,1758557879247370848,41244502962387272]
  phase_lower := by decide +kernel
  phase_upper := by decide +kernel
  accepted := by decide +kernel

def leaf0484 : Leaf 80 window where
  rectangle := ⟨(1547/6400),(3113/12800),(141/200),(71/100)⟩
  data := momentData0000
  roots := ![51917187115466701491,265501715667572619754,268190299388683101,21857825112157086,1534404620955414,1758557879245652216,41244502962387272]
  phase_lower := by decide +kernel
  phase_upper := by decide +kernel
  accepted := by decide +kernel

def leaf0485 : Leaf 80 window where
  rectangle := ⟨(6207/25600),(3113/12800),(281/400),(141/200)⟩
  data := momentData0000
  roots := ![-277631675108716426857,238245734825073820654,252531982924477793,21460388907767796,1534334498084898,1758557879243246131,41244502962387272]
  phase_lower := by decide +kernel
  phase_upper := by decide +kernel
  accepted := by decide +kernel

def leaf0486 : Leaf 80 window where
  rectangle := ⟨(6207/25600),(3113/12800),(7/10),(281/400)⟩
  data := momentData0000
  roots := ![-325712684495758966998,284493322050604263541,251275836418253295,21458232558825808,1534334498084898,1758557879243246131,41244502962387272]
  phase_lower := by decide +kernel
  phase_upper := by decide +kernel
  accepted := by decide +kernel

def leaf0487 : Leaf 80 window where
  rectangle := ⟨(1547/6400),(6207/25600),(281/400),(141/200)⟩
  data := momentData0000
  roots := ![-293189410120522013789,239726075838460458308,262660532819991907,21476991733432873,1534404620955414,1758557879239465139,41244502962387272]
  phase_lower := by decide +kernel
  phase_upper := by decide +kernel
  accepted := by decide +kernel

def leaf0488 : Leaf 80 window where
  rectangle := ⟨(1547/6400),(6207/25600),(7/10),(281/400)⟩
  data := momentData0000
  roots := ![-341754402781481714590,285941783364017046846,261336471116242667,21474790372313164,1534404620955414,1758557879239465139,41244502962387272]
  phase_lower := by decide +kernel
  phase_upper := by decide +kernel
  accepted := by decide +kernel

def leaf0489 : Leaf 80 window where
  rectangle := ⟨(123/512),(1547/6400),(143/200),(18/25)⟩
  data := momentData0000
  roots := ![367151787592156350607,408999554017285416417,293528962161146711,21897278616584220,1534541705850497,1758557879237746507,41244502962387272]
  phase_lower := by decide +kernel
  phase_upper := by decide +kernel
  accepted := by decide +kernel

def leaf0490 : Leaf 80 window where
  rectangle := ⟨(123/512),(1547/6400),(71/100),(143/200)⟩
  data := momentData0000
  roots := ![178920112167991821090,320180088241325915046,291180479645367069,21892587305186635,1534541705850497,1758557879237746507,41244502962387272]
  phase_lower := by decide +kernel
  phase_upper := by decide +kernel
  accepted := by decide +kernel

def leaf0491 : Leaf 80 window where
  rectangle := ⟨(191/800),(123/512),(143/200),(18/25)⟩
  data := momentData0000
  roots := ![324560497323766970864,415573656836825309668,314041772953782560,21928226186275853,1534675233672389,1758557879229840798,41244502962387272]
  phase_lower := by decide +kernel
  phase_upper := by decide +kernel
  accepted := by decide +kernel

def leaf0492 : Leaf 80 window where
  rectangle := ⟨(191/800),(123/512),(71/100),(143/200)⟩
  data := momentData0000
  roots := ![133209210435465104457,326719700773756190977,311471656787997584,21923173318511280,1534675233672389,1758557879229840798,41244502962387272]
  phase_lower := by decide +kernel
  phase_upper := by decide +kernel
  accepted := by decide +kernel

def leaf0493 : Leaf 80 window where
  rectangle := ⟨(123/512),(1547/6400),(141/200),(71/100)⟩
  data := momentData0000
  roots := ![2784080316951949253,270197977429230956077,288620018797952655,21886383034231695,1534541705850497,1758557879237746507,41244502962387272]
  phase_lower := by decide +kernel
  phase_upper := by decide +kernel
  accepted := by decide +kernel

def leaf0494 : Leaf 80 window where
  rectangle := ⟨(6169/25600),(1547/6400),(281/400),(141/200)⟩
  data := momentData0000
  roots := ![-308699977997554638385,241197330416168505585,272696210328673622,21494012569784053,1534473952777817,1758557879235684148,41244502962387272]
  phase_lower := by decide +kernel
  phase_upper := by decide +kernel
  accepted := by decide +kernel

def leaf0495 : Leaf 80 window where
  rectangle := ⟨(6169/25600),(1547/6400),(7/10),(281/400)⟩
  data := momentData0000
  roots := ![-357747472556987507344,287381353271724904455,271304856358670844,21491767132671295,1534473952777817,1758557879235684148,41244502962387272]
  phase_lower := by decide +kernel
  phase_upper := by decide +kernel
  accepted := by decide +kernel

def leaf0496 : Leaf 80 window where
  rectangle := ⟨(123/512),(6169/25600),(281/400),(141/200)⟩
  data := momentData0000
  roots := ![-324163378739814300644,242659526530307148759,282639584913869313,21511429184619728,1534541705850497,1758557879231559430,41244502962387272]
  phase_lower := by decide +kernel
  phase_upper := by decide +kernel
  accepted := by decide +kernel

def leaf0497 : Leaf 80 window where
  rectangle := ⟨(123/512),(6169/25600),(7/10),(281/400)⟩
  data := momentData0000
  roots := ![-373691893822276345263,288812059147437724029,281181557788094951,21509140591715326,1534541705850497,1758557879231559430,41244502962387272]
  phase_lower := by decide +kernel
  phase_upper := by decide +kernel
  accepted := by decide +kernel

def leaf0498 : Leaf 80 window where
  rectangle := ⟨(191/800),(123/512),(141/200),(71/100)⟩
  data := momentData0000
  roots := ![-28226194937350336302,274926365449117557568,308674505391370195,21916614971676233,1534675233672389,1758557879229840798,41244502962387272]
  phase_lower := by decide +kernel
  phase_upper := by decide +kernel
  accepted := by decide +kernel

def leaf0499 : Leaf 80 window where
  rectangle := ⟨(6131/25600),(123/512),(281/400),(141/200)⟩
  data := momentData0000
  roots := ![-339579612347301000568,244112692152985574103,292491224287667327,21529219946101631,1534609062044698,1758557879227778439,41244502962387272]
  phase_lower := by decide +kernel
  phase_upper := by decide +kernel
  accepted := by decide +kernel

def leaf0500 : Leaf 80 window where
  rectangle := ⟨(6131/25600),(123/512),(7/10),(281/400)⟩
  data := momentData0000
  roots := ![-389587666577348228346,290233928364865393237,290967139307567700,21526889101690483,1534609062044698,1758557879227778439,41244502962387272]
  phase_lower := by decide +kernel
  phase_upper := by decide +kernel
  accepted := by decide +kernel

def leaf0501 : Leaf 80 window where
  rectangle := ⟨(191/800),(6131/25600),(281/400),(141/200)⟩
  data := momentData0000
  roots := ![-354948678820014738155,245556855256312967890,302251694410897986,21547363813511457,1534675233672389,1758557879224341174,41244502962387272]
  phase_lower := by decide +kernel
  phase_upper := by decide +kernel
  accepted := by decide +kernel

def leaf0502 : Leaf 80 window where
  rectangle := ⟨(191/800),(6131/25600),(7/10),(281/400)⟩
  data := momentData0000
  roots := ![-405434790822203156592,291646988297717799745,300662163080637378,21544991606041766,1534675233672389,1758557879224341174,41244502962387272]
  phase_lower := by decide +kernel
  phase_upper := by decide +kernel
  accepted := by decide +kernel

def leaf0503 : Leaf 80 window where
  rectangle := ⟨(3037/12800),(191/800),(143/200),(18/25)⟩
  data := momentData0000
  roots := ![282226385076755032394,422066449971341284628,334175497979327281,21960651143223341,1534804023838358,1758557879222622542,41244502962387272]
  phase_lower := by decide +kernel
  phase_upper := by decide +kernel
  accepted := by decide +kernel

def leaf0504 : Leaf 80 window where
  rectangle := ⟨(3037/12800),(191/800),(71/100),(143/200)⟩
  data := momentData0000
  roots := ![87774756617860256661,333178428912735796658,331387846991904703,21955250460294745,1534804023838358,1758557879222622542,41244502962387272]
  phase_lower := by decide +kernel
  phase_upper := by decide +kernel
  accepted := by decide +kernel

def leaf0505 : Leaf 80 window where
  rectangle := ⟨(1509/6400),(3037/12800),(143/200),(18/25)⟩
  data := momentData0000
  roots := ![240149450851120535201,428478439379559667983,353934836707355383,21994394300686005,1534929258956599,1758557879215404286,41244502962387272]
  phase_lower := by decide +kernel
  phase_upper := by decide +kernel
  accepted := by decide +kernel

def leaf0506 : Leaf 80 window where
  rectangle := ⟨(1509/6400),(3037/12800),(71/100),(143/200)⟩
  data := momentData0000
  roots := ![42616750715177277705,339556775978582753172,350933698877646044,21988659111887791,1534929258956599,1758557879215404286,41244502962387272]
  phase_lower := by decide +kernel
  phase_upper := by decide +kernel
  accepted := by decide +kernel

def leaf0507 : Leaf 80 window where
  rectangle := ⟨(3037/12800),(191/800),(141/200),(71/100)⟩
  data := momentData0000
  roots := ![-57977488775676614686,279679476522559984004,328358382145794053,21948351869050506,1534804023838358,1758557879222622542,41244502962387272]
  phase_lower := by decide +kernel
  phase_upper := by decide +kernel
  accepted := by decide +kernel

def leaf0508 : Leaf 80 window where
  rectangle := ⟨(6093/25600),(191/800),(281/400),(141/200)⟩
  data := momentData0000
  roots := ![-370270578157955513406,246992043812398516393,311921559493133578,21565840327852709,1534739827033175,1758557879220903909,41244502962387272]
  phase_lower := by decide +kernel
  phase_upper := by decide +kernel
  accepted := by decide +kernel

def leaf0509 : Leaf 80 window where
  rectangle := ⟨(6093/25600),(191/800),(7/10),(281/400)⟩
  data := momentData0000
  roots := ![-421233266556841130002,293051266319704831221,310267189531347852,21563427630028013,1534739827033175,1758557879220903909,41244502962387272]
  phase_lower := by decide +kernel
  phase_upper := by decide +kernel
  accepted := by decide +kernel

def leaf0510 : Leaf 80 window where
  rectangle := ⟨(3037/12800),(6093/25600),(281/400),(141/200)⟩
  data := momentData0000
  roots := ![-385545310361123326321,248418285793351405883,321501381992688371,21584629602320031,1534804023838358,1758557879217122918,41244502962387272]
  phase_lower := by decide +kernel
  phase_upper := by decide +kernel
  accepted := by decide +kernel

def leaf0511 : Leaf 80 window where
  rectangle := ⟨(3037/12800),(6093/25600),(7/10),(281/400)⟩
  data := momentData0000
  roots := ![-436983093781262148576,294446789804536375327,319782777344238571,21582177271202627,1534804023838358,1758557879217122918,41244502962387272]
  phase_lower := by decide +kernel
  phase_upper := by decide +kernel
  accepted := by decide +kernel

end Erdos513.Certificates.ArithmeticA9Part2Data
