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

def leaf0224 : Leaf 80 window where
  rectangle := ⟨(14067/51200),(7043/25600),(7/10),(561/800)⟩
  data := momentData0003
  roots := ![132176877360943203192,48235032140059802443,148843134251475476,1191887142998053,155249328712420,1555916602847745901,28486759853921654]
  phase_lower := by decide +kernel
  phase_upper := by decide +kernel
  accepted := by decide +kernel

def leaf0225 : Leaf 80 window where
  rectangle := ⟨(439/1600),(14067/51200),(561/800),(281/400)⟩
  data := momentData0003
  roots := ![159455770506750141092,62864931292903204657,162918204089731153,1253607568776196,155253222161334,1555916602825601792,28486759853921654]
  phase_lower := by decide +kernel
  phase_upper := by decide +kernel
  accepted := by decide +kernel

def leaf0226 : Leaf 80 window where
  rectangle := ⟨(439/1600),(14067/51200),(7/10),(561/800)⟩
  data := momentData0003
  roots := ![127664193932576086209,49901757237341516876,162656539856468461,1254050526620317,155253222161334,1555916602825601792,28486759853921654]
  phase_lower := by decide +kernel
  phase_upper := by decide +kernel
  accepted := by decide +kernel

def leaf0227 : Leaf 80 window where
  rectangle := ⟨(3493/12800),(439/1600),(143/200),(18/25)⟩
  data := momentData0000
  roots := ![1455546744246314456218,242773881214271228329,191275553773142173,22037112959632224,1530354697257908,1758557879495197641,41244502962387272]
  phase_lower := by decide +kernel
  phase_upper := by decide +kernel
  accepted := by decide +kernel

def leaf0228 : Leaf 80 window where
  rectangle := ⟨(3493/12800),(439/1600),(71/100),(143/200)⟩
  data := momentData0000
  roots := ![1608817884407694041026,154826140661165590109,197950771635063172,22044626803467478,1530354697257908,1758557879495197641,41244502962387272]
  phase_lower := by decide +kernel
  phase_upper := by decide +kernel
  accepted := by decide +kernel

def leaf0229 : Leaf 80 window where
  rectangle := ⟨(1737/6400),(3493/12800),(143/200),(18/25)⟩
  data := momentData0000
  roots := ![1342416635994702435327,251264804662097975099,175482335724962937,21975108344218057,1530606675175650,1758557879479042496,41244502962387272]
  phase_lower := by decide +kernel
  phase_upper := by decide +kernel
  accepted := by decide +kernel

def leaf0230 : Leaf 80 window where
  rectangle := ⟨(1737/6400),(3493/12800),(71/100),(143/200)⟩
  data := momentData0000
  roots := ![1486124841574143380239,163272549889969946671,181404565380507133,21981871128096848,1530606675175650,1758557879479042496,41244502962387272]
  phase_lower := by decide +kernel
  phase_upper := by decide +kernel
  accepted := by decide +kernel

def leaf0231 : Leaf 80 window where
  rectangle := ⟨(1401/5120),(439/1600),(283/400),(71/100)⟩
  data := momentData0000
  roots := ![1367430166608713816673,75238745097047458539,196123922557508610,21531118473216043,1530225927633612,1758557879490729196,41244502962387272]
  phase_lower := by decide +kernel
  phase_upper := by decide +kernel
  accepted := by decide +kernel

def leaf0232 : Leaf 80 window where
  rectangle := ⟨(1401/5120),(439/1600),(141/200),(283/400)⟩
  data := momentData0000
  roots := ![1452664273045507619683,120820789044107156091,199511624859666391,21532324881400929,1530225927633612,1758557879490729196,41244502962387272]
  phase_lower := by decide +kernel
  phase_upper := by decide +kernel
  accepted := by decide +kernel

def leaf0233 : Leaf 80 window where
  rectangle := ⟨(3493/12800),(1401/5120),(283/400),(71/100)⟩
  data := momentData0000
  roots := ![1305210474900024545937,77206337981706794779,187728138152768786,21501481734597396,1530354697257908,1758557879482479761,41244502962387272]
  phase_lower := by decide +kernel
  phase_upper := by decide +kernel
  accepted := by decide +kernel

def leaf0234 : Leaf 80 window where
  rectangle := ⟨(3493/12800),(1401/5120),(141/200),(283/400)⟩
  data := momentData0000
  roots := ![1389637797965743142777,122748344721661215032,190929653365394974,21502591548485662,1530354697257908,1758557879482479761,41244502962387272]
  phase_lower := by decide +kernel
  phase_upper := by decide +kernel
  accepted := by decide +kernel

def leaf0235 : Leaf 80 window where
  rectangle := ⟨(1401/5120),(439/1600),(281/400),(141/200)⟩
  data := momentData0003
  roots := ![376951445641200151876,116229602076984956156,192586999087548626,1402644561009332,155268794980689,1555916602803846177,28486759853921654]
  phase_lower := by decide +kernel
  phase_upper := by decide +kernel
  accepted := by decide +kernel

def leaf0236 : Leaf 80 window where
  rectangle := ⟨(14029/51200),(439/1600),(561/800),(281/400)⟩
  data := momentData0003
  roots := ![155161370631697449070,64571512679414262377,176714877438248887,1317016646012421,155261008766257,1555916602803846177,28486759853921654]
  phase_lower := by decide +kernel
  phase_upper := by decide +kernel
  accepted := by decide +kernel

def leaf0237 : Leaf 80 window where
  rectangle := ⟨(14029/51200),(439/1600),(7/10),(561/800)⟩
  data := momentData0003
  roots := ![123157533897263707289,51566883551947403343,176414009388044351,1317442630786665,155261008766257,1555916602803846177,28486759853921654]
  phase_lower := by decide +kernel
  phase_upper := by decide +kernel
  accepted := by decide +kernel

def leaf0238 : Leaf 80 window where
  rectangle := ⟨(1401/5120),(14029/51200),(561/800),(281/400)⟩
  data := momentData0003
  roots := ![150872707070083194435,66273477445020319355,190455606902468559,1381416500571871,155264901922281,1555916602782479055,28486759853921654]
  phase_lower := by decide +kernel
  phase_upper := by decide +kernel
  accepted := by decide +kernel

def leaf0239 : Leaf 80 window where
  rectangle := ⟨(1401/5120),(14029/51200),(7/10),(561/800)⟩
  data := momentData0003
  roots := ![118656897255006066429,53230122586481439495,190115694055624634,1381826593814137,155264901922281,1555916602782479055,28486759853921654]
  phase_lower := by decide +kernel
  phase_upper := by decide +kernel
  accepted := by decide +kernel

def leaf0240 : Leaf 80 window where
  rectangle := ⟨(13991/51200),(1401/5120),(281/400),(141/200)⟩
  data := momentData0003
  roots := ![331657535864780465040,117840301795490996486,206128091480155984,1461563295892604,155272687941488,1555916602761111933,28486759853921654]
  phase_lower := by decide +kernel
  phase_upper := by decide +kernel
  accepted := by decide +kernel

def leaf0241 : Leaf 80 window where
  rectangle := ⟨(3493/12800),(13991/51200),(281/400),(563/800)⟩
  data := momentData0003
  roots := ![175621534591380158722,84039563785146643338,218177166240490319,1512046558196735,155276580804686,1555916602739744811,28486759853921654]
  phase_lower := by decide +kernel
  phase_upper := by decide +kernel
  accepted := by decide +kernel

def leaf0242 : Leaf 80 window where
  rectangle := ⟨(3493/12800),(13991/51200),(563/800),(141/200)⟩
  data := momentData0003
  roots := ![209597684265771051275,98559254596870405022,218574308418006211,1511648715427988,155276580804686,1555916602739744811,28486759853921654]
  phase_lower := by decide +kernel
  phase_upper := by decide +kernel
  accepted := by decide +kernel

def leaf0243 : Leaf 80 window where
  rectangle := ⟨(13991/51200),(1401/5120),(561/800),(281/400)⟩
  data := momentData0003
  roots := ![146589779821907377189,67970831842592448785,204140543917755324,1446610787985965,155272687941488,1555916602761111933,28486759853921654]
  phase_lower := by decide +kernel
  phase_upper := by decide +kernel
  accepted := by decide +kernel

def leaf0244 : Leaf 80 window where
  rectangle := ⟨(13991/51200),(1401/5120),(7/10),(561/800)⟩
  data := momentData0003
  roots := ![114162284005803163630,54891222575315111491,203761744863975283,1447006015614096,155272687941488,1555916602761111933,28486759853921654]
  phase_lower := by decide +kernel
  phase_upper := by decide +kernel
  accepted := by decide +kernel

def leaf0245 : Leaf 80 window where
  rectangle := ⟨(3493/12800),(13991/51200),(561/800),(281/400)⟩
  data := momentData0003
  roots := ![142312588887169997329,69663582125001723857,217769839714235037,1512436206150344,155276580804686,1555916602739744811,28486759853921654]
  phase_lower := by decide +kernel
  phase_upper := by decide +kernel
  accepted := by decide +kernel

def leaf0246 : Leaf 80 window where
  rectangle := ⟨(3493/12800),(13991/51200),(7/10),(561/800)⟩
  data := momentData0003
  roots := ![109673694149654998891,56549962988929828421,217352312613206761,1512817528403560,155276580804686,1555916602739744811,28486759853921654]
  phase_lower := by decide +kernel
  phase_upper := by decide +kernel
  accepted := by decide +kernel

def leaf0247 : Leaf 80 window where
  rectangle := ⟨(6967/25600),(3493/12800),(283/400),(71/100)⟩
  data := momentData0000
  roots := ![1243158892104700700430,79163233947281446346,179400322280267001,21473794335400810,1530481481301698,1758557879474574052,41244502962387272]
  phase_lower := by decide +kernel
  phase_upper := by decide +kernel
  accepted := by decide +kernel

def leaf0248 : Leaf 80 window where
  rectangle := ⟨(6967/25600),(3493/12800),(141/200),(283/400)⟩
  data := momentData0000
  roots := ![1326781619403877237575,124665420524438171269,182417162611951767,21474808863097106,1530481481301698,1758557879474574052,41244502962387272]
  phase_lower := by decide +kernel
  phase_upper := by decide +kernel
  accepted := by decide +kernel

def leaf0249 : Leaf 80 window where
  rectangle := ⟨(1737/6400),(6967/25600),(283/400),(71/100)⟩
  data := momentData0000
  roots := ![1181275418222742280154,81109462149959529034,171140107119113778,21448007121663343,1530606675175650,1758557879466668343,41244502962387272]
  phase_lower := by decide +kernel
  phase_upper := by decide +kernel
  accepted := by decide +kernel

def leaf0250 : Leaf 80 window where
  rectangle := ⟨(1737/6400),(6967/25600),(141/200),(283/400)⟩
  data := momentData0000
  roots := ![1264095737359909904076,126572045018719260644,173973776568095630,21448927677050948,1530606675175650,1758557879466668343,41244502962387272]
  phase_lower := by decide +kernel
  phase_upper := by decide +kernel
  accepted := by decide +kernel

def leaf0251 : Leaf 80 window where
  rectangle := ⟨(13953/51200),(3493/12800),(281/400),(563/800)⟩
  data := momentData0003
  roots := ![171560990959637960277,85727642467115778941,231788891495820898,1578379602251955,155280473570291,1555916602718766182,28486759853921654]
  phase_lower := by decide +kernel
  phase_upper := by decide +kernel
  accepted := by decide +kernel

def leaf0252 : Leaf 80 window where
  rectangle := ⟨(13953/51200),(3493/12800),(563/800),(141/200)⟩
  data := momentData0003
  roots := ![205747848386129456478,100247217013478176814,232223303121448408,1577994399490510,155280473570291,1555916602718766182,28486759853921654]
  phase_lower := by decide +kernel
  phase_upper := by decide +kernel
  accepted := by decide +kernel

def leaf0253 : Leaf 80 window where
  rectangle := ⟨(6967/25600),(13953/51200),(563/800),(141/200)⟩
  data := momentData0003
  roots := ![201903175485748611558,101930588339214865505,245816651804246633,1644719001338062,155288258808749,1555916602698564539,28486759853921654]
  phase_lower := by decide +kernel
  phase_upper := by decide +kernel
  accepted := by decide +kernel

def leaf0254 : Leaf 80 window where
  rectangle := ⟨(6967/25600),(13953/51200),(281/400),(563/800)⟩
  data := momentData0003
  roots := ![167505896835655980357,87411129741104615845,245345122728242274,1645092352482293,155288258808749,1555916602698564539,28486759853921654]
  phase_lower := by decide +kernel
  phase_upper := by decide +kernel
  accepted := by decide +kernel

def leaf0255 : Leaf 80 window where
  rectangle := ⟨(13953/51200),(3493/12800),(561/800),(281/400)⟩
  data := momentData0003
  roots := ![138041134265871054858,71351734545119217764,231343645316794260,1578756421874173,155280473570291,1555916602718766182,28486759853921654]
  phase_lower := by decide +kernel
  phase_upper := by decide +kernel
  accepted := by decide +kernel

end Erdos513.Certificates.ArithmeticA9Part2Data
