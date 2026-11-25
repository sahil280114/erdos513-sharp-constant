import Erdos513.Certificates.ArithmeticA9Part1Moments

/- Original A9 rows, Howe--Huffman--Kohlmeyer--Kruer, Hexagon 2611.00583v1.
AI-assisted certificate generation. Every proof field is kernel checked;
the external arithmetic only proposes witnesses. -/
set_option maxHeartbeats 0
set_option maxRecDepth 300000
set_option Elab.async false

namespace Erdos513.Certificates.ArithmeticA9Part1Data
open ArithmeticWindowCertificate ArithmeticRows EndpointInterval
open ArithmeticGroupedMoments

def leaf0224 : Leaf 80 window where
  rectangle := ⟨(363/1600),(2923/12800),(31/50),(623/1000)⟩
  data := momentData0001
  roots := ![-159095882940048087086,-9145222367087483617,752810343611572694,299112489875066625851,8313517959205428277,71333674448752954,204142329892053]
  phase_lower := by decide +kernel
  phase_upper := by decide +kernel
  accepted := by decide +kernel

def leaf0225 : Leaf 80 window where
  rectangle := ⟨(11597/51200),(363/1600),(101/160),(79/125)⟩
  data := momentData0001
  roots := ![-294503569014357380878,-10824870886680137678,761293270936045350,293632004318500028708,8313517973705308626,71333674440279215,204142329892053]
  phase_lower := by decide +kernel
  phase_upper := by decide +kernel
  accepted := by decide +kernel

def leaf0226 : Leaf 80 window where
  rectangle := ⟨(11597/51200),(363/1600),(1261/2000),(101/160)⟩
  data := momentData0001
  roots := ![-290854736398100600704,-10776911998863179848,760439312606134166,293627002231838012685,8313517973705308626,71333674440279215,204142329892053]
  phase_lower := by decide +kernel
  phase_upper := by decide +kernel
  accepted := by decide +kernel

def leaf0227 : Leaf 80 window where
  rectangle := ⟨(5789/25600),(11597/51200),(101/160),(79/125)⟩
  data := momentData0001
  roots := ![-301602009109363832337,-11062280374462523168,776480424080292577,293631992007363881669,8313517988086965028,71333674440279215,204142329892053]
  phase_lower := by decide +kernel
  phase_upper := by decide +kernel
  accepted := by decide +kernel

def leaf0228 : Leaf 80 window where
  rectangle := ⟨(5789/25600),(11597/51200),(1261/2000),(101/160)⟩
  data := momentData0001
  roots := ![-297933702945133852572,-11013270839327789593,775607776613804496,293626989920625341423,8313517988086965028,71333674440279215,204142329892053]
  phase_lower := by decide +kernel
  phase_upper := by decide +kernel
  accepted := by decide +kernel

def leaf0229 : Leaf 80 window where
  rectangle := ⟨(5789/25600),(363/1600),(629/1000),(1261/2000)⟩
  data := momentData0001
  roots := ![-267350486934872129365,-10661289926941129809,780431379870545874,295395922555690927854,8313517988086965028,71333674448752954,204142329892053]
  phase_lower := by decide +kernel
  phase_upper := by decide +kernel
  accepted := by decide +kernel

def leaf0230 : Leaf 80 window where
  rectangle := ⟨(11559/51200),(5789/25600),(101/160),(79/125)⟩
  data := momentData0001
  roots := ![-308688840764180025503,-11298913216576589033,791592979184766766,293631979776642922846,8313518002351051861,71333674448752954,204142329892053]
  phase_lower := by decide +kernel
  phase_upper := by decide +kernel
  accepted := by decide +kernel

def leaf0231 : Leaf 80 window where
  rectangle := ⟨(11559/51200),(5789/25600),(1261/2000),(101/160)⟩
  data := momentData0001
  roots := ![-305001092951018263353,-11248856471114834412,790701734083969782,293626977689828482461,8313518002351051861,71333674448752954,204142329892053]
  phase_lower := by decide +kernel
  phase_upper := by decide +kernel
  accepted := by decide +kernel

def leaf0232 : Leaf 80 window where
  rectangle := ⟨(577/2560),(11559/51200),(101/160),(79/125)⟩
  data := momentData0001
  roots := ![-315764063978805960377,-11534770685438302687,806631180929877785,293631967625942556607,8313518016498368918,71333674448752954,204142329892053]
  phase_lower := by decide +kernel
  phase_upper := by decide +kernel
  accepted := by decide +kernel

def leaf0233 : Leaf 80 window where
  rectangle := ⟨(577/2560),(11559/51200),(1261/2000),(101/160)⟩
  data := momentData0001
  roots := ![-312056906415753833047,-11483670161009339213,805721429397888417,293626965539052836490,8313518016498368918,71333674448752954,204142329892053]
  phase_lower := by decide +kernel
  phase_upper := by decide +kernel
  accepted := by decide +kernel

def leaf0234 : Leaf 80 window where
  rectangle := ⟨(577/2560),(5789/25600),(629/1000),(1261/2000)⟩
  data := momentData0001
  roots := ![-281448350843652323825,-11128204056083892923,810644713656669949,295395897756805775843,8313518016498368918,71333674448752954,204142329892053]
  phase_lower := by decide +kernel
  phase_upper := by decide +kernel
  accepted := by decide +kernel

def leaf0235 : Leaf 80 window where
  rectangle := ⟨(577/2560),(363/1600),(313/500),(629/1000)⟩
  data := momentData0001
  roots := ![-219814171635079568086,-10428378561390214011,820647042874446492,298917964710245494547,8313518016498368918,71333674457226692,204142329892053]
  phase_lower := by decide +kernel
  phase_upper := by decide +kernel
  accepted := by decide +kernel

def leaf0236 : Leaf 80 window where
  rectangle := ⟨(11521/51200),(577/2560),(101/160),(79/125)⟩
  data := momentData0001
  roots := ![-322827678753241636958,-11769854053463631545,821595273594102052,293631955554869480326,8313518030529715993,71333674448752954,204142329892053]
  phase_lower := by decide +kernel
  phase_upper := by decide +kernel
  accepted := by decide +kernel

def leaf0237 : Leaf 80 window where
  rectangle := ⟨(11521/51200),(577/2560),(1261/2000),(101/160)⟩
  data := momentData0001
  roots := ![-319101143339340561653,-11717713175796328907,820667106535375157,293626953467905097230,8313518030529715993,71333674448752954,204142329892053]
  phase_lower := by decide +kernel
  phase_upper := by decide +kernel
  accepted := by decide +kernel

def leaf0238 : Leaf 80 window where
  rectangle := ⟨(5751/25600),(11521/51200),(101/160),(79/125)⟩
  data := momentData0001
  roots := ![-329879685087487055247,-12004164593068543022,836485501053982525,293631943563031682247,8313518044445820170,71333674448752954,204142329892053]
  phase_lower := by decide +kernel
  phase_upper := by decide +kernel
  accepted := by decide +kernel

def leaf0239 : Leaf 80 window where
  rectangle := ⟨(5751/25600),(11521/51200),(1261/2000),(101/160)⟩
  data := momentData0001
  roots := ![-326133803721778449173,-11950986782260828403,835539009074801115,293626941475993249276,8313518044445820170,71333674448752954,204142329892053]
  phase_lower := by decide +kernel
  phase_upper := by decide +kernel
  accepted := by decide +kernel

def leaf0240 : Leaf 80 window where
  rectangle := ⟨(5751/25600),(577/2560),(629/1000),(1261/2000)⟩
  data := momentData0001
  roots := ![-295500114935914111298,-11592063341559672465,840560937591424264,295395873281353026493,8313518044445820170,71333674448752954,204142329892053]
  phase_lower := by decide +kernel
  phase_upper := by decide +kernel
  accepted := by decide +kernel

def leaf0241 : Leaf 80 window where
  rectangle := ⟨(11483/51200),(5751/25600),(101/160),(79/125)⟩
  data := momentData0001
  roots := ![-336920082981542215242,-12237703576669004533,851302106784128709,293631931650038439377,8313518058247553951,71333674457226692,204142329892053]
  phase_lower := by decide +kernel
  phase_upper := by decide +kernel
  accepted := by decide +kernel

def leaf0242 : Leaf 80 window where
  rectangle := ⟨(11483/51200),(5751/25600),(1261/2000),(101/160)⟩
  data := momentData0001
  roots := ![-333154887563067495605,-12183492247187862610,850337380193093755,293626929562926566001,8313518058247553951,71333674457226692,204142329892053]
  phase_lower := by decide +kernel
  phase_upper := by decide +kernel
  accepted := by decide +kernel

def leaf0243 : Leaf 80 window where
  rectangle := ⟨(1433/6400),(11483/51200),(101/160),(79/125)⟩
  data := momentData0001
  roots := ![-343948872435407116946,-12470472276680983494,866045333857216648,293631919815500315349,8313518071935499004,71333674457226692,204142329892053]
  phase_lower := by decide +kernel
  phase_upper := by decide +kernel
  accepted := by decide +kernel

def leaf0244 : Leaf 80 window where
  rectangle := ⟨(1433/6400),(11483/51200),(1261/2000),(101/160)⟩
  data := momentData0001
  roots := ![-340164394863207700951,-12415230837362456437,865062462665736900,293626917728315607424,8313518071935499004,71333674457226692,204142329892053]
  phase_lower := by decide +kernel
  phase_upper := by decide +kernel
  accepted := by decide +kernel

def leaf0245 : Leaf 80 window where
  rectangle := ⟨(1433/6400),(5751/25600),(629/1000),(1261/2000)⟩
  data := momentData0001
  roots := ![-309505779211657491783,-12052877809549862273,870182005885896158,295395849126158588946,8313518071935499004,71333674457226692,204142329892053]
  phase_lower := by decide +kernel
  phase_upper := by decide +kernel
  accepted := by decide +kernel

def leaf0246 : Leaf 80 window where
  rectangle := ⟨(1433/6400),(577/2560),(313/500),(629/1000)⟩
  data := momentData0001
  roots := ![-247768876569285447831,-11338946081361872573,880570379981396739,298917914412322382122,8313518071935499004,71333674457226692,204142329892053]
  phase_lower := by decide +kernel
  phase_upper := by decide +kernel
  accepted := by decide +kernel

def leaf0247 : Leaf 80 window where
  rectangle := ⟨(577/2560),(363/1600),(623/1000),(313/500)⟩
  data := momentData0001
  roots := ![-203578732144556551597,-10231731001327146915,817071048708415889,298909444706261702606,8313518016498368918,71333674457226692,204142329892053]
  phase_lower := by decide +kernel
  phase_upper := by decide +kernel
  accepted := by decide +kernel

def leaf0248 : Leaf 80 window where
  rectangle := ⟨(577/2560),(363/1600),(31/50),(623/1000)⟩
  data := momentData0001
  roots := ![-186595045804011432675,-10032816286205987653,813245548699048810,299112439741391570196,8313518016498368918,71333674457226692,204142329892053]
  phase_lower := by decide +kernel
  phase_upper := by decide +kernel
  accepted := by decide +kernel

def leaf0249 : Leaf 80 window where
  rectangle := ⟨(1433/6400),(577/2560),(623/1000),(313/500)⟩
  data := momentData0001
  roots := ![-231217841106830294420,-11125141336466124051,876667810817819641,298909395935971067721,8313518071935499004,71333674457226692,204142329892053]
  phase_lower := by decide +kernel
  phase_upper := by decide +kernel
  accepted := by decide +kernel

def leaf0250 : Leaf 80 window where
  rectangle := ⟨(1433/6400),(577/2560),(31/50),(623/1000)⟩
  data := momentData0001
  roots := ![-213915643256662039903,-10908871511789673693,872497370127097090,299112390902378273964,8313518071935499004,71333674457226692,204142329892053]
  phase_lower := by decide +kernel
  phase_upper := by decide +kernel
  accepted := by decide +kernel

def leaf0251 : Leaf 80 window where
  rectangle := ⟨(2289/10240),(1433/6400),(101/160),(79/125)⟩
  data := momentData0001
  roots := ![-350966053449081760357,-12702471965520447319,880715424943988939,293631908059029158313,8313518085510527831,71333674457226692,204142329892053]
  phase_lower := by decide +kernel
  phase_upper := by decide +kernel
  accepted := by decide +kernel

def leaf0252 : Leaf 80 window where
  rectangle := ⟨(2289/10240),(1433/6400),(1261/2000),(101/160)⟩
  data := momentData0001
  roots := ![-347162325622199065209,-12646203819569634794,879714498866770732,293626905971772218087,8313518085510527831,71333674457226692,204142329892053]
  phase_lower := by decide +kernel
  phase_upper := by decide +kernel
  accepted := by decide +kernel

def leaf0253 : Leaf 80 window where
  rectangle := ⟨(5713/25600),(2289/10240),(101/160),(79/125)⟩
  data := momentData0001
  roots := ![-357971626022566145474,-12933703915603363423,895312622313254717,293631896380238098804,8313518098973294809,71333674457226692,204142329892053]
  phase_lower := by decide +kernel
  phase_upper := by decide +kernel
  accepted := by decide +kernel

def leaf0254 : Leaf 80 window where
  rectangle := ⟨(5713/25600),(2289/10240),(1261/2000),(101/160)⟩
  data := momentData0001
  roots := ![-354148679840041588380,-12876412460594422591,894293730768791786,293626894292909524937,8313518098973294809,71333674457226692,204142329892053]
  phase_lower := by decide +kernel
  phase_upper := by decide +kernel
  accepted := by decide +kernel

def leaf0255 : Leaf 80 window where
  rectangle := ⟨(5713/25600),(1433/6400),(629/1000),(1261/2000)⟩
  data := momentData0001
  roots := ![-323465343670882465282,-12510657486235856186,899509866303130527,295395825288069207679,8313518098973294809,71333674457226692,204142329892053]
  phase_lower := by decide +kernel
  phase_upper := by decide +kernel
  accepted := by decide +kernel

end Erdos513.Certificates.ArithmeticA9Part1Data
