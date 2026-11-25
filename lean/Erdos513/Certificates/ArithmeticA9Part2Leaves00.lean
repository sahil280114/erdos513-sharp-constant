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

def leaf0000 : Leaf 80 window where
  rectangle := ⟨(3949/12800),(31/100),(143/200),(18/25)⟩
  data := momentData0000
  roots := ![4515956324246369214930,9943992677048323349,656557746151317869,26802295049343908,1521833325083977,1758557880085376007,41244502962387272]
  phase_lower := by decide +kernel
  phase_upper := by decide +kernel
  accepted := by decide +kernel

def leaf0001 : Leaf 80 window where
  rectangle := ⟨(7917/25600),(31/100),(57/80),(143/200)⟩
  data := momentData0000
  roots := ![4308642254305630471416,-28683256773780485459,658919960920340696,26218543659353288,1521595784594590,1758557880075751665,41244502962387272]
  phase_lower := by decide +kernel
  phase_upper := by decide +kernel
  accepted := by decide +kernel

def leaf0002 : Leaf 80 window where
  rectangle := ⟨(15853/51200),(31/100),(569/800),(57/80)⟩
  data := momentData0000
  roots := ![4206098798724832631926,-30634293660150999332,660071448553382007,25919678277980995,1521476205868603,1758557880070939494,41244502962387272]
  phase_lower := by decide +kernel
  phase_upper := by decide +kernel
  accepted := by decide +kernel

def leaf0003 : Leaf 80 window where
  rectangle := ⟨(15853/51200),(31/100),(71/100),(569/800)⟩
  data := momentData0000
  roots := ![4266470087471743655044,-25357920892433186919,667304591610467567,25921498285663693,1521476205868603,1758557880070939494,41244502962387272]
  phase_lower := by decide +kernel
  phase_upper := by decide +kernel
  accepted := by decide +kernel

def leaf0004 : Leaf 80 window where
  rectangle := ⟨(7917/25600),(15853/51200),(569/800),(57/80)⟩
  data := momentData0000
  roots := ![4171618202608712395981,-30335004660262011027,654234538194387907,25828770020821452,1521595784594590,1758557880062690059,41244502962387272]
  phase_lower := by decide +kernel
  phase_upper := by decide +kernel
  accepted := by decide +kernel

def leaf0005 : Leaf 80 window where
  rectangle := ⟨(7917/25600),(15853/51200),(71/100),(569/800)⟩
  data := momentData0000
  roots := ![4231761107076153037234,-25061548102310286260,661399769892824404,25830573578568518,1521595784594590,1758557880062690059,41244502962387272]
  phase_lower := by decide +kernel
  phase_upper := by decide +kernel
  accepted := by decide +kernel

def leaf0006 : Leaf 80 window where
  rectangle := ⟨(3949/12800),(7917/25600),(57/80),(143/200)⟩
  data := momentData0000
  roots := ![4240179703018647897517,-28080837955275879541,647317408047761350,26037519613747231,1521833325083977,1758557880059252794,41244502962387272]
  phase_lower := by decide +kernel
  phase_upper := by decide +kernel
  accepted := by decide +kernel

def leaf0007 : Leaf 80 window where
  rectangle := ⟨(3163/10240),(7917/25600),(569/800),(57/80)⟩
  data := momentData0000
  roots := ![4137178859878746072950,-30036433731418524259,648418566182609881,25738916638402822,1521714956699154,1758557880054440623,41244502962387272]
  phase_lower := by decide +kernel
  phase_upper := by decide +kernel
  accepted := by decide +kernel

def leaf0008 : Leaf 80 window where
  rectangle := ⟨(3163/10240),(7917/25600),(71/100),(569/800)⟩
  data := momentData0000
  roots := ![4197093653748209697884,-24765886395146803891,655516130496656107,25740703744351996,1521714956699154,1758557880054440623,41244502962387272]
  phase_lower := by decide +kernel
  phase_upper := by decide +kernel
  accepted := by decide +kernel

def leaf0009 : Leaf 80 window where
  rectangle := ⟨(3949/12800),(3163/10240),(569/800),(57/80)⟩
  data := momentData0000
  roots := ![4102780770534933662833,-29738580011168942470,642623482384319604,25650114128190072,1521833325083977,1758557880046191188,41244502962387272]
  phase_lower := by decide +kernel
  phase_upper := by decide +kernel
  accepted := by decide +kernel

def leaf0010 : Leaf 80 window where
  rectangle := ⟨(3949/12800),(3163/10240),(71/100),(569/800)⟩
  data := momentData0000
  roots := ![4162467727487913636994,-24470934916873935895,649653622703208475,25651884781288868,1521833325083977,1758557880046191188,41244502962387272]
  phase_lower := by decide +kernel
  phase_upper := by decide +kernel
  accepted := by decide +kernel

def leaf0011 : Leaf 80 window where
  rectangle := ⟨(393/1280),(3949/12800),(143/200),(18/25)⟩
  data := momentData0000
  roots := ![4381026558812120389829,20805282390847603670,633643890862017553,26443697492529630,1522299956373317,1758557880051347085,41244502962387272]
  phase_lower := by decide +kernel
  phase_upper := by decide +kernel
  accepted := by decide +kernel

def leaf0012 : Leaf 80 window where
  rectangle := ⟨(7879/25600),(3949/12800),(57/80),(143/200)⟩
  data := momentData0000
  roots := ![4171880878808927192099,-27481315927943084086,635798002648489914,25860671100029773,1522068048575867,1758557880042410197,41244502962387272]
  phase_lower := by decide +kernel
  phase_upper := by decide +kernel
  accepted := by decide +kernel

def leaf0013 : Leaf 80 window where
  rectangle := ⟨(15777/51200),(3949/12800),(569/800),(57/80)⟩
  data := momentData0000
  roots := ![4068423934577275165631,-29441442637061669106,636849236725879529,25562358435637084,1521950889936584,1758557880037598026,41244502962387272]
  phase_lower := by decide +kernel
  phase_upper := by decide +kernel
  accepted := by decide +kernel

def leaf0014 : Leaf 80 window where
  rectangle := ⟨(15777/51200),(3949/12800),(71/100),(569/800)⟩
  data := momentData0000
  roots := ![4127883328295264854565,-24176692813422878359,643812195854520335,25564112635658524,1521950889936584,1758557880037598026,41244502962387272]
  phase_lower := by decide +kernel
  phase_upper := by decide +kernel
  accepted := by decide +kernel

def leaf0015 : Leaf 80 window where
  rectangle := ⟨(7879/25600),(15777/51200),(569/800),(57/80)⟩
  data := momentData0000
  roots := ![4034108352005770581345,-29145020746645107610,631095779193742862,25475645453970774,1522068048575867,1758557880029692317,41244502962387272]
  phase_lower := by decide +kernel
  phase_upper := by decide +kernel
  accepted := by decide +kernel

def leaf0016 : Leaf 80 window where
  rectangle := ⟨(7879/25600),(15777/51200),(71/100),(569/800)⟩
  data := momentData0000
  roots := ![4093340456170263350596,-23883159230724827365,637991799353423534,25477383201528835,1522068048575867,1758557880029692317,41244502962387272]
  phase_lower := by decide +kernel
  phase_upper := by decide +kernel
  accepted := by decide +kernel

def leaf0017 : Leaf 80 window where
  rectangle := ⟨(393/1280),(7879/25600),(57/80),(143/200)⟩
  data := momentData0000
  roots := ![4103745781676468355162,-26884683710282024847,624361346531541135,25687965170419156,1522299956373317,1758557880025911326,41244502962387272]
  phase_lower := by decide +kernel
  phase_upper := by decide +kernel
  accepted := by decide +kernel

def leaf0018 : Leaf 80 window where
  rectangle := ⟨(15739/51200),(7879/25600),(569/800),(57/80)⟩
  data := momentData0000
  roots := ![3999834022820419909971,-28849313477467661428,625363059834453578,25389971024002369,1522184006891044,1758557880021442881,41244502962387272]
  phase_lower := by decide +kernel
  phase_upper := by decide +kernel
  accepted := by decide +kernel

def leaf0019 : Leaf 80 window where
  rectangle := ⟨(15739/51200),(7879/25600),(71/100),(569/800)⟩
  data := momentData0000
  roots := ![4058839111112909125086,-23590333314710979001,632192382663542942,25391692320567103,1522184006891044,1758557880021442881,41244502962387272]
  phase_lower := by decide +kernel
  phase_upper := by decide +kernel
  accepted := by decide +kernel

def leaf0020 : Leaf 80 window where
  rectangle := ⟨(393/1280),(15739/51200),(569/800),(57/80)⟩
  data := momentData0000
  roots := ![3965600947021223151514,-28554319967077734002,619651028754646417,25305330933966278,1522299956373317,1758557880013193446,41244502962387272]
  phase_lower := by decide +kernel
  phase_upper := by decide +kernel
  accepted := by decide +kernel

def leaf0021 : Leaf 80 window where
  rectangle := ⟨(393/1280),(15739/51200),(71/100),(569/800)⟩
  data := momentData0000
  roots := ![4024379293123202178037,-23298214211312529349,626413895309296453,25307035781878632,1522299956373317,1758557880013193446,41244502962387272]
  phase_lower := by decide +kernel
  phase_upper := by decide +kernel
  accepted := by decide +kernel

def leaf0022 : Leaf 80 window where
  rectangle := ⟨(393/1280),(31/100),(7/10),(71/100)⟩
  data := momentData0001
  roots := ![1333283465065864666916,29368589923732951057,99886993741674626,12443358349097817564,17222231400474191335,173024788184097909,2674546157705694]
  phase_lower := by decide +kernel
  phase_upper := by decide +kernel
  accepted := by decide +kernel

def leaf0023 : Leaf 80 window where
  rectangle := ⟨(973/3200),(393/1280),(71/100),(18/25)⟩
  data := momentData0001
  roots := ![1658258562589930194929,52661383745031874884,261611548633570914,12412790652054763170,17222230853524236918,173024788449604265,2674546157705694]
  phase_lower := by decide +kernel
  phase_upper := by decide +kernel
  accepted := by decide +kernel

def leaf0024 : Leaf 80 window where
  rectangle := ⟨(973/3200),(393/1280),(7/10),(71/100)⟩
  data := momentData0001
  roots := ![1427323103360584161182,45640549665559416214,259466992288058990,12443565205564261074,17222230853524236918,173024788449604265,2674546157705694]
  phase_lower := by decide +kernel
  phase_upper := by decide +kernel
  accepted := by decide +kernel

def leaf0025 : Leaf 80 window where
  rectangle := ⟨(1927/6400),(973/3200),(71/100),(18/25)⟩
  data := momentData0001
  roots := ![1767248131828792613178,67676458537788976602,418441276692084366,12412994623712913099,17222230332387525677,173024788701136603,2674546157705694]
  phase_lower := by decide +kernel
  phase_upper := by decide +kernel
  accepted := by decide +kernel

def leaf0026 : Leaf 80 window where
  rectangle := ⟨(3873/12800),(973/3200),(7/10),(141/200)⟩
  data := momentData0001
  roots := ![782715438792106455315,43463362833521307376,324019318549480593,11934439654253688003,17222230332387525677,173024788575370434,2674546157705694]
  phase_lower := by decide +kernel
  phase_upper := by decide +kernel
  accepted := by decide +kernel

def leaf0027 : Leaf 80 window where
  rectangle := ⟨(3873/12800),(973/3200),(141/200),(71/100)⟩
  data := momentData0001
  roots := ![899501510547884671499,44586001736303976063,324497838340985159,11927342421254618164,17222230332387525677,173024788575370434,2674546157705694]
  phase_lower := by decide +kernel
  phase_upper := by decide +kernel
  accepted := by decide +kernel

def leaf0028 : Leaf 80 window where
  rectangle := ⟨(1927/6400),(3873/12800),(141/200),(71/100)⟩
  data := momentData0001
  roots := ![950639269421020782176,52601751187137008542,400359980239392796,11927437921243346178,17222230081190565635,173024788701136603,2674546157705694]
  phase_lower := by decide +kernel
  phase_upper := by decide +kernel
  accepted := by decide +kernel

def leaf0029 : Leaf 80 window where
  rectangle := ⟨(1927/6400),(3873/12800),(7/10),(141/200)⟩
  data := momentData0001
  roots := ![829897248628894903060,51467648378054758030,399931418310167439,11934534485949977992,17222230081190565635,173024788701136603,2674546157705694]
  phase_lower := by decide +kernel
  phase_upper := by decide +kernel
  accepted := by decide +kernel

def leaf0030 : Leaf 80 window where
  rectangle := ⟨(477/1600),(1927/6400),(71/100),(18/25)⟩
  data := momentData0001
  roots := ![1875143200462667713951,82502947021985243480,570793801526153039,12413190637975432992,17222229836080127366,173024788935201416,2674546157705694]
  phase_lower := by decide +kernel
  phase_upper := by decide +kernel
  accepted := by decide +kernel

def leaf0031 : Leaf 80 window where
  rectangle := ⟨(767/2560),(1927/6400),(141/200),(71/100)⟩
  data := momentData0001
  roots := ![1001522345689764616311,60554449343154622682,475111020878918476,11927531553732484799,17222229836080127366,173024788816422257,2674546157705694]
  phase_lower := by decide +kernel
  phase_upper := by decide +kernel
  accepted := by decide +kernel

end Erdos513.Certificates.ArithmeticA9Part2Data
