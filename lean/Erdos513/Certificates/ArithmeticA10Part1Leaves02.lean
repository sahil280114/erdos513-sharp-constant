import Erdos513.Certificates.ArithmeticA10Part1Moments

/- Original A10 rows, Howe--Huffman--Kohlmeyer--Kruer, Hexagon 2611.00583v1.
AI-assisted certificate generation. Every proof field is kernel checked;
the external arithmetic only proposes witnesses. -/
set_option maxHeartbeats 0
set_option maxRecDepth 300000
set_option Elab.async false

namespace Erdos513.Certificates.ArithmeticA10Part1Data
open ArithmeticWindowCertificate ArithmeticRows EndpointInterval
open ArithmeticGroupedMoments

def leaf0064 : Leaf 80 window where
  rectangle := ⟨(66609/256000),(1333/5120),(79/125),(633/1000)⟩
  data := momentData0001
  roots := ![595199936710168380453,70575519052962143560,3527557456469060359,409696025325075,425591205498762,5721544274297144703,138224690959304141,110679922886471]
  phase_lower := by decide +kernel
  phase_upper := by decide +kernel
  accepted := by decide +kernel

def leaf0065 : Leaf 80 window where
  rectangle := ⟨(8321/32000),(66609/256000),(79/125),(633/1000)⟩
  data := momentData0001
  roots := ![587364281652030381964,69576365338468062013,3527632843121441267,398743939400007,425605247560188,5721544274303483512,138224690959304141,110679922886471]
  phase_lower := by decide +kernel
  phase_upper := by decide +kernel
  accepted := by decide +kernel

def leaf0066 : Leaf 80 window where
  rectangle := ⟨(33243/128000),(8321/32000),(79/125),(633/1000)⟩
  data := momentData0001
  roots := ![582111293635038963052,68606851927076876791,3533742509804314683,388050145768951,425635812160075,5721544274316689363,138224690959304141,110679922886471]
  phase_lower := by decide +kernel
  phase_upper := by decide +kernel
  accepted := by decide +kernel

def leaf0067 : Leaf 80 window where
  rectangle := ⟨(16601/64000),(33243/128000),(79/125),(633/1000)⟩
  data := momentData0001
  roots := ![566460908321673970055,66614617678561167882,3533870260933534860,366279295920067,425663579230574,5721544274329155687,138224690959304141,110679922886471]
  phase_lower := by decide +kernel
  phase_upper := by decide +kernel
  accepted := by decide +kernel

def leaf0068 : Leaf 80 window where
  rectangle := ⟨(33161/128000),(16601/64000),(79/125),(633/1000)⟩
  data := momentData0001
  roots := ![550829805560358568467,64627291415552825732,3533997485466612951,344615582398750,425691175545082,5721544274341410717,138224690959304141,110679922886471]
  phase_lower := by decide +kernel
  phase_upper := by decide +kernel
  accepted := by decide +kernel

def leaf0069 : Leaf 80 window where
  rectangle := ⟨(207/800),(33161/128000),(79/125),(633/1000)⟩
  data := momentData0001
  roots := ![535217985351092758292,62644867085038506739,3534124184837086563,323058609296948,425718601942962,5721544274353665748,138224690959304141,110679922886471]
  phase_lower := by decide +kernel
  phase_upper := by decide +kernel
  accepted := by decide +kernel

def leaf0070 : Leaf 80 window where
  rectangle := ⟨(33079/128000),(207/800),(79/125),(633/1000)⟩
  data := momentData0001
  roots := ![519625447693876539529,60667338634004867297,3534250360476556662,301607981683157,425745859260500,5721544274365709484,138224690959304141,110679922886471]
  phase_lower := by decide +kernel
  phase_upper := by decide +kernel
  accepted := by decide +kernel

def leaf0071 : Leaf 80 window where
  rectangle := ⟨(16519/64000),(33079/128000),(79/125),(633/1000)⟩
  data := momentData0001
  roots := ![504052192588709912176,58694700009438563798,3534376013814687583,280263305601228,425772948330916,5721544274377753221,138224690959304141,110679922886471]
  phase_lower := by decide +kernel
  phase_upper := by decide +kernel
  accepted := by decide +kernel

def leaf0072 : Leaf 80 window where
  rectangle := ⟨(8239/32000),(16519/64000),(79/125),(633/1000)⟩
  data := momentData0001
  roots := ![493611004615322938327,56782825412816036683,3546271173660704177,259507186976100,425831646071643,5721544274403108455,138224690959304141,110679922886471]
  phase_lower := by decide +kernel
  phase_upper := by decide +kernel
  accepted := by decide +kernel

def leaf0073 : Leaf 80 window where
  rectangle := ⟨(16437/64000),(8239/32000),(79/125),(633/1000)⟩
  data := momentData0001
  roots := ![462548193616633699538,52861665258624728212,3546432297113360461,217974637791071,425884597509385,5721544274426562047,138224690959304141,110679922886471]
  phase_lower := by decide +kernel
  phase_upper := by decide +kernel
  accepted := by decide +kernel

def leaf0074 : Leaf 80 window where
  rectangle := ⟨(4099/16000),(16437/64000),(79/125),(633/1000)⟩
  data := momentData0001
  roots := ![431562512826142826395,48959968253135175991,3546591789733822456,176853375655148,425936893058215,5721544274449487406,138224690959304141,110679922886471]
  phase_lower := by decide +kernel
  phase_upper := by decide +kernel
  accepted := by decide +kernel

def leaf0075 : Leaf 80 window where
  rectangle := ⟨(3271/12800),(4099/16000),(79/125),(633/1000)⟩
  data := momentData0001
  roots := ![400653962243850318897,45077685972240631183,3546749661788376401,136140338319093,425988539221089,5721544274472307117,138224690959304141,110679922886471]
  phase_lower := by decide +kernel
  phase_upper := by decide +kernel
  accepted := by decide +kernel

def leaf0076 : Leaf 80 window where
  rectangle := ⟨(8157/32000),(3271/12800),(79/125),(633/1000)⟩
  data := momentData0001
  roots := ![369822541869756177047,41214769991834344947,3546905923512322383,95832478771578,426039542452841,5721544274494704241,138224690959304141,110679922886471]
  phase_lower := by decide +kernel
  phase_upper := by decide +kernel
  accepted := by decide +kernel

def leaf0077 : Leaf 80 window where
  rectangle := ⟨(16273/64000),(8157/32000),(79/125),(633/1000)⟩
  data := momentData0001
  roots := ![339068251703860400843,37371171887809568447,3547060585109974325,55926765201165,426089909160405,5721544274516678778,138224690959304141,110679922886471]
  phase_lower := by decide +kernel
  phase_upper := by decide +kernel
  accepted := by decide +kernel

def leaf0078 : Leaf 80 window where
  rectangle := ⟨(2029/8000),(16273/64000),(79/125),(633/1000)⟩
  data := momentData0001
  roots := ![308391091746162990285,33546843236059552841,3547213656754659996,16420180958316,426139645703053,5721544274538336374,138224690959304141,110679922886471]
  phase_lower := by decide +kernel
  phase_upper := by decide +kernel
  accepted := by decide +kernel

def leaf0079 : Leaf 80 window where
  rectangle := ⟨(323/1280),(2029/8000),(79/125),(633/1000)⟩
  data := momentData0001
  roots := ![287819571152762981848,29849230130719685578,3569570346787894051,-562941317590,426246421147735,5721544274583658856,138224690959304141,110679922886471]
  phase_lower := by decide +kernel
  phase_upper := by decide +kernel
  accepted := by decide +kernel

def leaf0080 : Leaf 80 window where
  rectangle := ⟨(4017/16000),(323/1280),(79/125),(633/1000)⟩
  data := momentData0001
  roots := ![226800048083944224394,22295396835046599125,3569532536713899945,-2547221620293,426341353324929,5721544274624755466,138224690959304141,110679922886471]
  phase_lower := by decide +kernel
  phase_upper := by decide +kernel
  accepted := by decide +kernel

def leaf0081 : Leaf 80 window where
  rectangle := ⟨(7993/32000),(4017/16000),(79/125),(633/1000)⟩
  data := momentData0001
  roots := ![166089045847918929525,14817872091131856002,3569491936947178887,-4491612904557,426433893815857,5721544274664584314,138224690959304141,110679922886471]
  phase_lower := by decide +kernel
  phase_upper := by decide +kernel
  accepted := by decide +kernel

def leaf0082 : Leaf 80 window where
  rectangle := ⟨(497/2000),(7993/32000),(79/125),(633/1000)⟩
  data := momentData0001
  roots := ![105686564444687097241,7416268506121465499,3569448610137898184,-6396719617547,426524090988729,5721544274703145400,138224690959304141,110679922886471]
  phase_lower := by decide +kernel
  phase_upper := by decide +kernel
  accepted := by decide +kernel

def leaf0083 : Leaf 80 window where
  rectangle := ⟨(7911/32000),(497/2000),(79/125),(633/1000)⟩
  data := momentData0001
  roots := ![49120997749540079985,94944371862717801,3569402618440446612,-8263140069139,426611992478941,5721544274740650018,138224690959304141,110679922886471]
  phase_lower := by decide +kernel
  phase_upper := by decide +kernel
  accepted := by decide +kernel

def leaf0084 : Leaf 80 window where
  rectangle := ⟨(787/3200),(7911/32000),(79/125),(633/1000)⟩
  data := momentData0001
  roots := ![-1433064475908025842,-1822423539879189258,3585695506795456817,-10091466463232,426697645196278,5721544274776886875,138224690959304141,110679922886471]
  phase_lower := by decide +kernel
  phase_upper := by decide +kernel
  accepted := by decide +kernel

def leaf0085 : Leaf 80 window where
  rectangle := ⟨(7829/32000),(787/3200),(79/125),(633/1000)⟩
  data := momentData0001
  roots := ![-36750844002789151565,-3641638734390056642,3648685078781354960,-11882284929074,426781095332093,5721544274812067263,138224690959304141,110679922886471]
  phase_lower := by decide +kernel
  phase_upper := by decide +kernel
  accepted := by decide +kernel

def leaf0086 : Leaf 80 window where
  rectangle := ⟨(1947/8000),(7829/32000),(79/125),(633/1000)⟩
  data := momentData0001
  roots := ![-71885549818865579765,-5441999348577639708,3710692110089015830,-13636175552572,426862388366456,5721544274846191183,138224690959304141,110679922886471]
  phase_lower := by decide +kernel
  phase_upper := by decide +kernel
  accepted := by decide +kernel

def leaf0087 : Leaf 80 window where
  rectangle := ⟨(3853/16000),(1947/8000),(79/125),(633/1000)⟩
  data := momentData0001
  roots := ![-90814942044498698351,-7187951899728466831,3839595331310255462,-15318150304046,427033490429463,5721544274915601138,138224690959304141,110679922886471]
  phase_lower := by decide +kernel
  phase_upper := by decide +kernel
  accepted := by decide +kernel

def leaf0088 : Leaf 80 window where
  rectangle := ⟨(953/4000),(3853/16000),(79/125),(633/1000)⟩
  data := momentData0001
  roots := ![-160339026366416375692,-10696036878650494399,3956650891675373744,-18647914916380,427180916763735,5721544274976348055,138224690959304141,110679922886471]
  phase_lower := by decide +kernel
  phase_upper := by decide +kernel
  accepted := by decide +kernel

def leaf0089 : Leaf 80 window where
  rectangle := ⟨(3771/16000),(953/4000),(79/125),(633/1000)⟩
  data := momentData0001
  roots := ![-229130815845115262928,-14130266952212255198,4069984652466891154,-21838957368150,427320614130992,5721544275033291686,138224690959304141,110679922886471]
  phase_lower := by decide +kernel
  phase_upper := by decide +kernel
  accepted := by decide +kernel

def leaf0090 : Leaf 80 window where
  rectangle := ⟨(373/1600),(3771/16000),(79/125),(633/1000)⟩
  data := momentData0001
  roots := ![-297190310480595360061,-17491427843895518291,4179676351355716717,-24895658015951,427452909751077,5721544275086643326,138224690959304141,110679922886471]
  phase_lower := by decide +kernel
  phase_upper := by decide +kernel
  accepted := by decide +kernel

def leaf0091 : Leaf 80 window where
  rectangle := ⟨(3689/16000),(373/1600),(79/125),(633/1000)⟩
  data := momentData0001
  roots := ![-364517510272856667090,-20780305277182052736,4285804862566362655,-27822304019637,427578120387230,5721544275136614268,138224690959304141,110679922886471]
  phase_lower := by decide +kernel
  phase_upper := by decide +kernel
  accepted := by decide +kernel

def leaf0092 : Leaf 80 window where
  rectangle := ⟨(57/250),(3689/16000),(79/125),(633/1000)⟩
  data := momentData0001
  roots := ![-431112415221899184014,-23997684975553627596,4388448196876944405,-30623090344471,427696552566395,5721544275183310159,138224690959304141,110679922886471]
  phase_lower := by decide +kernel
  phase_upper := by decide +kernel
  accepted := by decide +kernel

end Erdos513.Certificates.ArithmeticA10Part1Data
