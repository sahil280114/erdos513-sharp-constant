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

def leaf0352 : Leaf 80 window where
  rectangle := ⟨(3379/12800),(2707/10240),(7/10),(561/800)⟩
  data := momentData0000
  roots := ![614230871111889054869,208542402026896142445,89597962838592144,21041973514324218,1531768475579578,1758557879389673611,41244502962387272]
  phase_lower := by decide +kernel
  phase_upper := by decide +kernel
  accepted := by decide +kernel

def leaf0353 : Leaf 80 window where
  rectangle := ⟨(21/80),(3379/12800),(141/200),(283/400)⟩
  data := momentData0000
  roots := ![640933390369986486014,150128801156128052087,88298940710126908,21343522690061917,1531981948864867,1758557879391735970,41244502962387272]
  phase_lower := by decide +kernel
  phase_upper := by decide +kernel
  accepted := by decide +kernel

def leaf0354 : Leaf 80 window where
  rectangle := ⟨(21/80),(3379/12800),(283/400),(71/100)⟩
  data := momentData0000
  roots := ![567094706128297715222,105115656463478528109,87518826186734430,21343265843619641,1531981948864867,1758557879391735970,41244502962387272]
  phase_lower := by decide +kernel
  phase_upper := by decide +kernel
  accepted := by decide +kernel

def leaf0355 : Leaf 80 window where
  rectangle := ⟨(6739/25600),(3379/12800),(281/400),(141/200)⟩
  data := momentData0000
  roots := ![663353924117712045651,192993526801444005690,86453769388328330,21275919238815243,1531876202415893,1758557879387954979,41244502962387272]
  phase_lower := by decide +kernel
  phase_upper := by decide +kernel
  accepted := by decide +kernel

def leaf0356 : Leaf 80 window where
  rectangle := ⟨(13497/51200),(3379/12800),(561/800),(281/400)⟩
  data := momentData0000
  roots := ![542086308558231309356,185657339597934426400,85135716265411088,21039008740711698,1531822537246620,1758557879386236346,41244502962387272]
  phase_lower := by decide +kernel
  phase_upper := by decide +kernel
  accepted := by decide +kernel

def leaf0357 : Leaf 80 window where
  rectangle := ⟨(13497/51200),(3379/12800),(7/10),(561/800)⟩
  data := momentData0000
  roots := ![583075682879493430124,209402735389276387748,85609492650416830,21038855751546891,1531822537246620,1758557879386236346,41244502962387272]
  phase_lower := by decide +kernel
  phase_upper := by decide +kernel
  accepted := by decide +kernel

def leaf0358 : Leaf 80 window where
  rectangle := ⟨(6739/25600),(13497/51200),(561/800),(281/400)⟩
  data := momentData0000
  roots := ![511168420690419990385,186524699675104679086,81204960338107455,21036238346939689,1531876202415893,1758557879382799082,41244502962387272]
  phase_lower := by decide +kernel
  phase_upper := by decide +kernel
  accepted := by decide +kernel

def leaf0359 : Leaf 80 window where
  rectangle := ⟨(6739/25600),(13497/51200),(7/10),(561/800)⟩
  data := momentData0000
  roots := ![551964205948901322428,210260646954672861872,81637799926418544,21036075598865847,1531876202415893,1758557879382799082,41244502962387272]
  phase_lower := by decide +kernel
  phase_upper := by decide +kernel
  accepted := by decide +kernel

def leaf0360 : Leaf 80 window where
  rectangle := ⟨(21/80),(6739/25600),(281/400),(141/200)⟩
  data := momentData0000
  roots := ![601936304976124037164,194739644690160800669,78645874517783114,21269124968376441,1531981948864867,1758557879381767902,41244502962387272]
  phase_lower := by decide +kernel
  phase_upper := by decide +kernel
  accepted := by decide +kernel

def leaf0361 : Leaf 80 window where
  rectangle := ⟨(13459/51200),(6739/25600),(561/800),(281/400)⟩
  data := momentData0000
  roots := ![480293971644602516726,187389614775752868051,77290762036494680,21033800145465325,1531929471129068,1758557879379705543,41244502962387272]
  phase_lower := by decide +kernel
  phase_upper := by decide +kernel
  accepted := by decide +kernel

def leaf0362 : Leaf 80 window where
  rectangle := ⟨(13459/51200),(6739/25600),(7/10),(561/800)⟩
  data := momentData0000
  roots := ![520896440320112731780,211116140136501957775,77682837551031235,21033627723775337,1531929471129068,1758557879379705543,41244502962387272]
  phase_lower := by decide +kernel
  phase_upper := by decide +kernel
  accepted := by decide +kernel

def leaf0363 : Leaf 80 window where
  rectangle := ⟨(21/80),(13459/51200),(561/800),(281/400)⟩
  data := momentData0000
  roots := ![449462961420778888382,188252088350771264452,73393074797782771,21031688846383715,1531981948864867,1758557879376612005,41244502962387272]
  phase_lower := by decide +kernel
  phase_upper := by decide +kernel
  accepted := by decide +kernel

def leaf0364 : Leaf 80 window where
  rectangle := ⟨(21/80),(13459/51200),(7/10),(561/800)⟩
  data := momentData0000
  roots := ![489872385993127658180,211969218348180068420,73744558474938371,21031506836094127,1531981948864867,1758557879376612005,41244502962387272]
  phase_lower := by decide +kernel
  phase_upper := by decide +kernel
  accepted := by decide +kernel

def leaf0365 : Leaf 80 window where
  rectangle := ⟨(3341/12800),(21/80),(143/200),(18/25)⟩
  data := momentData0000
  roots := ![990433543594239000775,308141260729472547158,71915953767009180,21731175368761908,1532189869289943,1758557879378674364,41244502962387272]
  phase_lower := by decide +kernel
  phase_upper := by decide +kernel
  accepted := by decide +kernel

def leaf0366 : Leaf 80 window where
  rectangle := ⟨(3341/12800),(21/80),(71/100),(143/200)⟩
  data := momentData0000
  roots := ![847899767490162082007,219850792096889866660,72902564925641453,21733222037642485,1532189869289943,1758557879378674364,41244502962387272]
  phase_lower := by decide +kernel
  phase_upper := by decide +kernel
  accepted := by decide +kernel

def leaf0367 : Leaf 80 window where
  rectangle := ⟨(1661/6400),(3341/12800),(143/200),(18/25)⟩
  data := momentData0000
  roots := ![944241761026565443197,315906824805611598331,58086204776064912,21719265333321748,1532391450200814,1758557879365956484,41244502962387272]
  phase_lower := by decide +kernel
  phase_upper := by decide +kernel
  accepted := by decide +kernel

def leaf0368 : Leaf 80 window where
  rectangle := ⟨(1661/6400),(3341/12800),(71/100),(143/200)⟩
  data := momentData0000
  roots := ![798318594948729201634,227575634771021740285,58414053351276330,21720715605766530,1532391450200814,1758557879365956484,41244502962387272]
  phase_lower := by decide +kernel
  phase_upper := by decide +kernel
  accepted := by decide +kernel

def leaf0369 : Leaf 80 window where
  rectangle := ⟨(3341/12800),(21/80),(141/200),(71/100)⟩
  data := momentData0000
  roots := ![787217459188896134619,211864348678728654627,73843701471362618,21733673867364666,1532189869289943,1758557879378674364,41244502962387272]
  phase_lower := by decide +kernel
  phase_upper := by decide +kernel
  accepted := by decide +kernel

def leaf0370 : Leaf 80 window where
  rectangle := ⟨(6701/25600),(21/80),(281/400),(141/200)⟩
  data := momentData0000
  roots := ![540691167556392656956,196475892924141789634,70903680123272306,21263641915700846,1532086504408283,1758557879375237099,41244502962387272]
  phase_lower := by decide +kernel
  phase_upper := by decide +kernel
  accepted := by decide +kernel

def leaf0371 : Leaf 80 window where
  rectangle := ⟨(13421/51200),(21/80),(561/800),(281/400)⟩
  data := momentData0000
  roots := ![418675390018949105351,189112123851052139444,69511852124745059,21029899202448583,1532034819352231,1758557879373518467,41244502962387272]
  phase_lower := by decide +kernel
  phase_upper := by decide +kernel
  accepted := by decide +kernel

def leaf0372 : Leaf 80 window where
  rectangle := ⟨(13421/51200),(21/80),(7/10),(561/800)⟩
  data := momentData0000
  roots := ![458892042967946101627,212819885003123586763,69822915715072944,21029707688288087,1532034819352231,1758557879373518467,41244502962387272]
  phase_lower := by decide +kernel
  phase_upper := by decide +kernel
  accepted := by decide +kernel

def leaf0373 : Leaf 80 window where
  rectangle := ⟨(6701/25600),(13421/51200),(561/800),(281/400)⟩
  data := momentData0000
  roots := ![387931257439113167634,189969724727487764185,65647047585718212,21028426009375392,1532086504408283,1758557879370424928,41244502962387272]
  phase_lower := by decide +kernel
  phase_upper := by decide +kernel
  accepted := by decide +kernel

def leaf0374 : Leaf 80 window where
  rectangle := ⟨(6701/25600),(13421/51200),(7/10),(561/800)⟩
  data := momentData0000
  roots := ![427955411244568062124,213668143514748905769,65917862354617472,21028225075773621,1532086504408283,1758557879370424928,41244502962387272]
  phase_lower := by decide +kernel
  phase_upper := by decide +kernel
  accepted := by decide +kernel

def leaf0375 : Leaf 80 window where
  rectangle := ⟨(3341/12800),(6701/25600),(281/400),(141/200)⟩
  data := momentData0000
  roots := ![479618511858517905023,198202299475496158853,63226816605144840,21259428831947291,1532189869289943,1758557879369050022,41244502962387272]
  phase_lower := by decide +kernel
  phase_upper := by decide +kernel
  accepted := by decide +kernel

def leaf0376 : Leaf 80 window where
  rectangle := ⟨(13383/51200),(6701/25600),(561/800),(281/400)⟩
  data := momentData0000
  roots := ![357230563681271075228,190824894430970409829,61798614814602219,21027264106125506,1532138187720795,1758557879367331390,41244502962387272]
  phase_lower := by decide +kernel
  phase_upper := by decide +kernel
  accepted := by decide +kernel

def leaf0377 : Leaf 80 window where
  rectangle := ⟨(13383/51200),(6701/25600),(7/10),(561/800)⟩
  data := momentData0000
  roots := ![397062490822993539667,214513997296472418395,62029351543003986,21027053837202134,1532138187720795,1758557879367331390,41244502962387272]
  phase_lower := by decide +kernel
  phase_upper := by decide +kernel
  accepted := by decide +kernel

def leaf0378 : Leaf 80 window where
  rectangle := ⟨(3341/12800),(13383/51200),(561/800),(281/400)⟩
  data := momentData0000
  roots := ![326573308745422828137,191677636412392347534,57966507510860407,21026408375171689,1532189869289943,1758557879364237852,41244502962387272]
  phase_lower := by decide +kernel
  phase_upper := by decide +kernel
  accepted := by decide +kernel

def leaf0379 : Leaf 80 window where
  rectangle := ⟨(3341/12800),(13383/51200),(7/10),(561/800)⟩
  data := momentData0000
  roots := ![366213281703222534259,215357449761710517602,58157336495914046,21026188854725846,1532189869289943,1758557879364237852,41244502962387272]
  phase_lower := by decide +kernel
  phase_upper := by decide +kernel
  accepted := by decide +kernel

def leaf0380 : Leaf 80 window where
  rectangle := ⟨(1661/6400),(3341/12800),(141/200),(71/100)⟩
  data := momentData0000
  roots := ![672099015207107871495,215360849475246179455,58703179758638344,21720574607792807,1532391450200814,1758557879365956484,41244502962387272]
  phase_lower := by decide +kernel
  phase_upper := by decide +kernel
  accepted := by decide +kernel

def leaf0381 : Leaf 80 window where
  rectangle := ⟨(6663/25600),(3341/12800),(281/400),(141/200)⟩
  data := momentData0000
  roots := ![418718337882499781367,199918892316333094600,55614915406277719,21256445141340929,1532291649267917,1758557879362862946,41244502962387272]
  phase_lower := by decide +kernel
  phase_upper := by decide +kernel
  accepted := by decide +kernel

def leaf0382 : Leaf 80 window where
  rectangle := ⟨(2669/10240),(3341/12800),(561/800),(281/400)⟩
  data := momentData0000
  roots := ![295959492631568426359,192527954122645848456,54150679439519427,21025853742745171,1532240760124029,1758557879361144313,41244502962387272]
  phase_lower := by decide +kernel
  phase_upper := by decide +kernel
  accepted := by decide +kernel

def leaf0383 : Leaf 80 window where
  rectangle := ⟨(2669/10240),(3341/12800),(7/10),(561/800)⟩
  data := momentData0000
  roots := ![335407783885255045898,216198504323879596351,54301770495278733,21025625054245148,1532240760124029,1758557879361144313,41244502962387272]
  phase_lower := by decide +kernel
  phase_upper := by decide +kernel
  accepted := by decide +kernel

end Erdos513.Certificates.ArithmeticA9Part2Data
