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

def leaf0288 : Leaf 80 window where
  rectangle := ⟨(691/2560),(13839/51200),(561/800),(281/400)⟩
  data := momentData0004
  roots := ![187096740416760995400,62338925823144958795,45533693260978459,595802531972097,502729373443422,1863853451177255353,36792891704426788]
  phase_lower := by decide +kernel
  phase_upper := by decide +kernel
  accepted := by decide +kernel

def leaf0289 : Leaf 80 window where
  rectangle := ⟨(691/2560),(13839/51200),(7/10),(561/800)⟩
  data := momentData0004
  roots := ![154754321009553405023,46235425391254335288,45533714355250172,580072663026308,502729373443422,1863853451177255353,36792891704426788]
  phase_lower := by decide +kernel
  phase_upper := by decide +kernel
  accepted := by decide +kernel

def leaf0290 : Leaf 80 window where
  rectangle := ⟨(6891/25600),(691/2560),(283/400),(71/100)⟩
  data := momentData0000
  roots := ![996633650057059570704,86884431742495521770,146761402664184271,21381561703405780,1530972324831909,1758557879443982395,41244502962387272]
  phase_lower := by decide +kernel
  phase_upper := by decide +kernel
  accepted := by decide +kernel

def leaf0291 : Leaf 80 window where
  rectangle := ⟨(6891/25600),(691/2560),(141/200),(283/400)⟩
  data := momentData0000
  roots := ![1077059870335399333807,132229496313399686041,149054501686211425,21382208266239956,1530972324831909,1758557879443982395,41244502962387272]
  phase_lower := by decide +kernel
  phase_upper := by decide +kernel
  accepted := by decide +kernel

def leaf0292 : Leaf 80 window where
  rectangle := ⟨(859/3200),(6891/25600),(283/400),(71/100)⟩
  data := momentData0000
  roots := ![935422611828562851349,88788280455468486888,138767932098641922,21362892730802632,1531090767115753,1758557879436076686,41244502962387272]
  phase_lower := by decide +kernel
  phase_upper := by decide +kernel
  accepted := by decide +kernel

def leaf0293 : Leaf 80 window where
  rectangle := ⟨(859/3200),(6891/25600),(141/200),(283/400)⟩
  data := momentData0000
  roots := ![1015055174363026287126,134094601236509666405,140883794574389775,21363450612522790,1531090767115753,1758557879436076686,41244502962387272]
  phase_lower := by decide +kernel
  phase_upper := by decide +kernel
  accepted := by decide +kernel

def leaf0294 : Leaf 80 window where
  rectangle := ⟨(6891/25600),(691/2560),(281/400),(141/200)⟩
  data := momentData0004
  roots := ![410985805949618249554,129479659896549868751,64739947133846353,794512393731384,502724563970706,1863853451163958718,36792891704426788]
  phase_lower := by decide +kernel
  phase_upper := by decide +kernel
  accepted := by decide +kernel

def leaf0295 : Leaf 80 window where
  rectangle := ⟨(13801/51200),(691/2560),(561/800),(281/400)⟩
  data := momentData0004
  roots := ![178364553224116057086,64195582661232109588,54447311733324866,673632240440179,502714944887239,1863853451163310101,36792891704426788]
  phase_lower := by decide +kernel
  phase_upper := by decide +kernel
  accepted := by decide +kernel

def leaf0296 : Leaf 80 window where
  rectangle := ⟨(13801/51200),(691/2560),(7/10),(561/800)⟩
  data := momentData0004
  roots := ![145808866067557011684,47940891086543416332,54446710672458310,657963287401267,502714944887239,1863853451163310101,36792891704426788]
  phase_lower := by decide +kernel
  phase_upper := by decide +kernel
  accepted := by decide +kernel

def leaf0297 : Leaf 80 window where
  rectangle := ⟨(6891/25600),(13801/51200),(561/800),(281/400)⟩
  data := momentData0004
  roots := ![169644293567449305858,66047133709932564977,64165166611096365,751034516299748,502701718346938,1863853451149364850,36792891704426788]
  phase_lower := by decide +kernel
  phase_upper := by decide +kernel
  accepted := by decide +kernel

def leaf0298 : Leaf 80 window where
  rectangle := ⟨(6891/25600),(13801/51200),(7/10),(561/800)⟩
  data := momentData0004
  roots := ![136875631859270405686,49653891417372038272,64164114712116671,735426143880236,502701718346938,1863853451149364850,36792891704426788]
  phase_lower := by decide +kernel
  phase_upper := by decide +kernel
  accepted := by decide +kernel

def leaf0299 : Leaf 80 window where
  rectangle := ⟨(859/3200),(6891/25600),(281/400),(141/200)⟩
  data := momentData0004
  roots := ![393962294312685447142,133161921628807757729,85126600327854704,948289392221702,502696908609637,1863853451136068215,36792891704426788]
  phase_lower := by decide +kernel
  phase_upper := by decide +kernel
  accepted := by decide +kernel

def leaf0300 : Leaf 80 window where
  rectangle := ⟨(13763/51200),(6891/25600),(561/800),(281/400)⟩
  data := momentData0004
  roots := ![160935961446760741718,67893585999352908056,74257978488374909,828011122534256,502687288996975,1863853451135743907,36792891704426788]
  phase_lower := by decide +kernel
  phase_upper := by decide +kernel
  accepted := by decide +kernel

def leaf0301 : Leaf 80 window where
  rectangle := ⟨(13763/51200),(6891/25600),(7/10),(561/800)⟩
  data := momentData0004
  roots := ![127954618384693587031,51373115872810155685,74230454268199520,812462996832658,502687288996975,1863853451135743907,36792891704426788]
  phase_lower := by decide +kernel
  phase_upper := by decide +kernel
  accepted := by decide +kernel

def leaf0302 : Leaf 80 window where
  rectangle := ⟨(859/3200),(13763/51200),(561/800),(281/400)⟩
  data := momentData0004
  roots := ![152239556862050364664,69734946559599721919,84330576627451685,904563817272760,502675264222274,1863853451121798655,36792891704426788]
  phase_lower := by decide +kernel
  phase_upper := by decide +kernel
  accepted := by decide +kernel

def leaf0303 : Leaf 80 window where
  rectangle := ⟨(859/3200),(13763/51200),(7/10),(561/800)⟩
  data := momentData0004
  roots := ![119045825643826555721,53097423642453165154,84267146619387994,889075605769753,502675264222274,1863853451121798655,36792891704426788]
  phase_lower := by decide +kernel
  phase_upper := by decide +kernel
  accepted := by decide +kernel

def leaf0304 : Leaf 80 window where
  rectangle := ⟨(3417/12800),(859/3200),(143/200),(18/25)⟩
  data := momentData0000
  roots := ![1177772454078707643831,276184954178464890078,129621577431935894,21832731648006326,1531323282150069,1758557879433326874,41244502962387272]
  phase_lower := by decide +kernel
  phase_upper := by decide +kernel
  accepted := by decide +kernel

def leaf0305 : Leaf 80 window where
  rectangle := ⟨(3417/12800),(859/3200),(71/100),(143/200)⟩
  data := momentData0000
  roots := ![1122018659613032619192,188062046214972295670,133357748932715027,21837356690638508,1531323282150069,1758557879433326874,41244502962387272]
  phase_lower := by decide +kernel
  phase_upper := by decide +kernel
  accepted := by decide +kernel

def leaf0306 : Leaf 80 window where
  rectangle := ⟨(1699/6400),(3417/12800),(143/200),(18/25)⟩
  data := momentData0000
  roots := ![1130551959425524321156,284309150270637175577,114831808708370047,21798588349836649,1531549052437981,1758557879418890362,41244502962387272]
  phase_lower := by decide +kernel
  phase_upper := by decide +kernel
  accepted := by decide +kernel

def leaf0307 : Leaf 80 window where
  rectangle := ⟨(1699/6400),(3417/12800),(71/100),(143/200)⟩
  data := momentData0000
  roots := ![1009833395363555757850,196143645603896242065,117863154198513187,21802539667424632,1531549052437981,1758557879418890362,41244502962387272]
  phase_lower := by decide +kernel
  phase_upper := by decide +kernel
  accepted := by decide +kernel

def leaf0308 : Leaf 80 window where
  rectangle := ⟨(6853/25600),(859/3200),(283/400),(71/100)⟩
  data := momentData0000
  roots := ![874379682513431557222,90681607186485462100,130840238109334287,21345885162760790,1531207621189795,1758557879429202156,41244502962387272]
  phase_lower := by decide +kernel
  phase_upper := by decide +kernel
  accepted := by decide +kernel

def leaf0309 : Leaf 80 window where
  rectangle := ⟨(6853/25600),(859/3200),(141/200),(283/400)⟩
  data := momentData0000
  roots := ![953220774908551812149,135949397682529959127,132780327320522715,21346355689758612,1531207621189795,1758557879429202156,41244502962387272]
  phase_lower := by decide +kernel
  phase_upper := by decide +kernel
  accepted := by decide +kernel

def leaf0310 : Leaf 80 window where
  rectangle := ⟨(3417/12800),(6853/25600),(141/200),(283/400)⟩
  data := momentData0000
  roots := ![891556671971975908876,137793914217741800048,124743730015198398,21330877299615210,1531323282150069,1758557879421983900,41244502962387272]
  phase_lower := by decide +kernel
  phase_upper := by decide +kernel
  accepted := by decide +kernel

def leaf0311 : Leaf 80 window where
  rectangle := ⟨(3417/12800),(6853/25600),(283/400),(71/100)⟩
  data := momentData0000
  roots := ![813504862111665688326,92564441091734563203,122977958863105297,21330492801545895,1531323282150069,1758557879421983900,41244502962387272]
  phase_lower := by decide +kernel
  phase_upper := by decide +kernel
  accepted := by decide +kernel

def leaf0312 : Leaf 80 window where
  rectangle := ⟨(6853/25600),(859/3200),(281/400),(141/200)⟩
  data := momentData0004
  roots := ![376985097757598669580,136823872580325709665,105383435530484693,1100374984653705,502669251727052,1863853451109150636,36792891704426788]
  phase_lower := by decide +kernel
  phase_upper := by decide +kernel
  accepted := by decide +kernel

def leaf0313 : Leaf 80 window where
  rectangle := ⟨(549/2048),(859/3200),(561/800),(281/400)⟩
  data := momentData0004
  roots := ![143555079813318174699,71571222420779589658,94361487064232139,980694353796610,502660834112921,1863853451108502020,36792891704426788]
  phase_lower := by decide +kernel
  phase_upper := by decide +kernel
  accepted := by decide +kernel

def leaf0314 : Leaf 80 window where
  rectangle := ⟨(549/2048),(859/3200),(7/10),(561/800)⟩
  data := momentData0004
  roots := ![110149253636669311753,54825818196546702324,94262299888700061,965265725351220,502660834112921,1863853451108502020,36792891704426788]
  phase_lower := by decide +kernel
  phase_upper := by decide +kernel
  accepted := by decide +kernel

def leaf0315 : Leaf 80 window where
  rectangle := ⟨(6853/25600),(549/2048),(561/800),(281/400)⟩
  data := momentData0004
  roots := ![134882530300564171822,73402420612999094366,104350824980299691,1056404480546139,502647606148763,1863853451095205385,36792891704426788]
  phase_lower := by decide +kernel
  phase_upper := by decide +kernel
  accepted := by decide +kernel

def leaf0316 : Leaf 80 window where
  rectangle := ⟨(6853/25600),(549/2048),(7/10),(561/800)⟩
  data := momentData0004
  roots := ![101264902363221855128,56557426106173192560,104216028847041429,1041035105391922,502647606148763,1863853451095205385,36792891704426788]
  phase_lower := by decide +kernel
  phase_upper := by decide +kernel
  accepted := by decide +kernel

def leaf0317 : Leaf 80 window where
  rectangle := ⟨(3417/12800),(6853/25600),(281/400),(141/200)⟩
  data := momentData0004
  roots := ![360054216284357916866,140465568921664545714,125472478848135330,1250783162488853,502641593322701,1863853451082233058,36792891704426788]
  phase_lower := by decide +kernel
  phase_upper := by decide +kernel
  accepted := by decide +kernel

def leaf0318 : Leaf 80 window where
  rectangle := ⟨(13687/51200),(6853/25600),(561/800),(281/400)⟩
  data := momentData0004
  roots := ![126221908323788356031,75228548166364819137,114298705397896275,1131695941127362,502633175245373,1863853451081584442,36792891704426788]
  phase_lower := by decide +kernel
  phase_upper := by decide +kernel
  accepted := by decide +kernel

def leaf0319 : Leaf 80 window where
  rectangle := ⟨(13687/51200),(6853/25600),(7/10),(561/800)⟩
  data := momentData0004
  roots := ![92392771823484185846,58291479342893716249,114128448106544512,1116385490868595,502633175245373,1863853451081584442,36792891704426788]
  phase_lower := by decide +kernel
  phase_upper := by decide +kernel
  accepted := by decide +kernel

end Erdos513.Certificates.ArithmeticA9Part2Data
