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

def leaf0000 : Leaf 80 window where
  rectangle := ⟨(393/1280),(31/100),(313/500),(79/125)⟩
  data := momentData0000
  roots := ![1929535684940961026104,334363022883404971408,2769471252973149605,300393857436574526672,8103245036874779576,69855207366706138,199793697693034]
  phase_lower := by decide +kernel
  phase_upper := by decide +kernel
  accepted := by decide +kernel

def leaf0001 : Leaf 80 window where
  rectangle := ⟨(393/1280),(31/100),(31/50),(313/500)⟩
  data := momentData0000
  roots := ![1867645250480082207543,331583971110485561577,2888007978395917751,300315568757724925800,8103245036874779576,69855207366706138,199793697693034]
  phase_lower := by decide +kernel
  phase_upper := by decide +kernel
  accepted := by decide +kernel

def leaf0002 : Leaf 80 window where
  rectangle := ⟨(973/3200),(393/1280),(313/500),(79/125)⟩
  data := momentData0000
  roots := ![1815953001845289966262,310231236739919943881,2558761831043096015,300393279853541606769,8103245189364230837,69855207141725979,199793697693034]
  phase_lower := by decide +kernel
  phase_upper := by decide +kernel
  accepted := by decide +kernel

def leaf0003 : Leaf 80 window where
  rectangle := ⟨(973/3200),(393/1280),(31/50),(313/500)⟩
  data := momentData0000
  roots := ![1756040730908129254368,307654130530208418230,2668072772566411909,300314991469081784598,8103245189364230837,69855207141725979,199793697693034]
  phase_lower := by decide +kernel
  phase_upper := by decide +kernel
  accepted := by decide +kernel

def leaf0004 : Leaf 80 window where
  rectangle := ⟨(1927/6400),(973/3200),(313/500),(79/125)⟩
  data := momentData0000
  roots := ![1703458230492910925840,286561362939356940899,2354053873711898724,300392724161771097320,8103245334588110315,69855206934051985,199793697693034]
  phase_lower := by decide +kernel
  phase_upper := by decide +kernel
  accepted := by decide +kernel

def leaf0005 : Leaf 80 window where
  rectangle := ⟨(1927/6400),(973/3200),(31/50),(313/500)⟩
  data := momentData0000
  roots := ![1645505018282606871613,284182332962740998828,2454403003245375417,300314436061810587692,8103245334588110315,69855206934051985,199793697693034]
  phase_lower := by decide +kernel
  phase_upper := by decide +kernel
  accepted := by decide +kernel

def leaf0006 : Leaf 80 window where
  rectangle := ⟨(477/1600),(1927/6400),(313/500),(79/125)⟩
  data := momentData0000
  roots := ![1592051370883823904844,263348937864255115217,2155232333768921182,300392189733004221016,8103245472825926476,69855206735031074,199793697693034]
  phase_lower := by decide +kernel
  phase_upper := by decide +kernel
  accepted := by decide +kernel

def leaf0007 : Leaf 80 window where
  rectangle := ⟨(477/1600),(1927/6400),(31/50),(313/500)⟩
  data := momentData0000
  roots := ![1536038112603515059274,261164152219179959735,2246878539256708079,300313901907899254346,8103245472825926476,69855206735031074,199793697693034]
  phase_lower := by decide +kernel
  phase_upper := by decide +kernel
  accepted := by decide +kernel

def leaf0008 : Leaf 80 window where
  rectangle := ⟨(1889/6400),(477/1600),(313/500),(79/125)⟩
  data := momentData0000
  roots := ![1481732423018028903270,240589497897153619589,1962183277377493099,300391675951119031930,8103245604349355251,69855206553316328,199793697693034]
  phase_lower := by decide +kernel
  phase_upper := by decide +kernel
  accepted := by decide +kernel

def leaf0009 : Leaf 80 window where
  rectangle := ⟨(1889/6400),(477/1600),(31/50),(313/500)⟩
  data := momentData0000
  roots := ![1427640013870853817353,238595162110621957316,2045380412233903368,300313388391468502703,8103245604349355251,69855206553316328,199793697693034]
  phase_lower := by decide +kernel
  phase_upper := by decide +kernel
  accepted := by decide +kernel

def leaf0010 : Leaf 80 window where
  rectangle := ⟨(187/640),(1889/6400),(313/500),(79/125)⟩
  data := momentData0000
  roots := ![1372501386895525921119,218278579420591606772,1774793884074910449,300391182212012036891,8103245729421717883,69855206371601582,199793697693034]
  phase_lower := by decide +kernel
  phase_upper := by decide +kernel
  accepted := by decide +kernel

def leaf0011 : Leaf 80 window where
  rectangle := ⟨(187/640),(1889/6400),(31/50),(313/500)⟩
  data := momentData0000
  roots := ![1320310722084623145850,216470936448163647937,1849790816620048430,300312894908653503175,8103245729421717883,69855206371601582,199793697693034]
  phase_lower := by decide +kernel
  phase_upper := by decide +kernel
  accepted := by decide +kernel

def leaf0012 : Leaf 80 window where
  rectangle := ⟨(1851/6400),(187/640),(313/500),(79/125)⟩
  data := momentData0000
  roots := ![1264358262516314958391,196411718817108229521,1592952446772435466,300390707923479816875,8103245848298726873,69855206207193002,199793697693034]
  phase_lower := by decide +kernel
  phase_upper := by decide +kernel
  accepted := by decide +kernel

def leaf0013 : Leaf 80 window where
  rectangle := ⟨(1851/6400),(187/640),(31/50),(313/500)⟩
  data := momentData0000
  roots := ![1214050237244823044764,194787049042901687964,1659993109667824079,300312420867485531868,8103245848298726873,69855206207193002,199793697693034]
  phase_lower := by decide +kernel
  phase_upper := by decide +kernel
  accepted := by decide +kernel

def leaf0014 : Leaf 80 window where
  rectangle := ⟨(229/800),(1851/6400),(313/500),(629/1000)⟩
  data := momentData0000
  roots := ![1055477615461212412948,172719394366371389924,1387350375519395156,291949825699205385176,8103245961228336799,69855206042784422,199793697693034]
  phase_lower := by decide +kernel
  phase_upper := by decide +kernel
  accepted := by decide +kernel

def leaf0015 : Leaf 80 window where
  rectangle := ⟨(229/800),(1851/6400),(629/1000),(79/125)⟩
  data := momentData0000
  roots := ![1081126670082364200418,173422139183515423113,1357619241533721073,291966695151529495809,8103245961228336799,69855206042784422,199793697693034]
  phase_lower := by decide +kernel
  phase_upper := by decide +kernel
  accepted := by decide +kernel

def leaf0016 : Leaf 80 window where
  rectangle := ⟨(229/800),(1851/6400),(31/50),(313/500)⟩
  data := momentData0000
  roots := ![1108858559351453514097,173539073705932733759,1475871811439504802,300311965687773623977,8103245961228336799,69855206042784422,199793697693034]
  phase_lower := by decide +kernel
  phase_upper := by decide +kernel
  accepted := by decide +kernel

def leaf0017 : Leaf 80 window where
  rectangle := ⟨(729/2560),(229/800),(313/500),(79/125)⟩
  data := momentData0000
  roots := ![1026186241954888286632,153350861493050315335,1212080369110514789,300389793799296020911,8103246015287074378,69855205878375841,199793697693034]
  phase_lower := by decide +kernel
  phase_upper := by decide +kernel
  accepted := by decide +kernel

def leaf0018 : Leaf 80 window where
  rectangle := ⟨(1813/6400),(729/2560),(313/500),(79/125)⟩
  data := momentData0000
  roots := ![973741995802936408110,143023260011301052001,1129027127341756872,300389582377034812076,8103246068206295985,69855205809151175,199793697693034]
  phase_lower := by decide +kernel
  phase_upper := by decide +kernel
  accepted := by decide +kernel

def leaf0019 : Leaf 80 window where
  rectangle := ⟨(1813/6400),(229/800),(31/50),(313/500)⟩
  data := momentData0000
  roots := ![1004735688404514553845,152722584248353441689,1297312604806958753,300311528800986227197,8103246068451042694,69855205904335090,199793697693034]
  phase_lower := by decide +kernel
  phase_upper := by decide +kernel
  accepted := by decide +kernel

def leaf0020 : Leaf 80 window where
  rectangle := ⟨(3607/12800),(1813/6400),(313/500),(629/1000)⟩
  data := momentData0000
  roots := ![820458039987988294945,131076158458433663023,1025081372701788639,291948973026895675344,8103246119756845320,69855205739926509,199793697693034]
  phase_lower := by decide +kernel
  phase_upper := by decide +kernel
  accepted := by decide +kernel

def leaf0021 : Leaf 80 window where
  rectangle := ⟨(3607/12800),(1813/6400),(629/1000),(79/125)⟩
  data := momentData0000
  roots := ![844464242719377230943,131611656260370997499,1002601556400598532,291965841674460177355,8103246119756845320,69855205739926509,199793697693034]
  phase_lower := by decide +kernel
  phase_upper := by decide +kernel
  accepted := by decide +kernel

def leaf0022 : Leaf 80 window where
  rectangle := ⟨(897/3200),(3607/12800),(629/1000),(79/125)⟩
  data := momentData0000
  roots := ![792347737753786762094,121589021417047597769,925647777107061177,291965644570470617697,8103246169967516140,69855205670701843,199793697693034]
  phase_lower := by decide +kernel
  phase_upper := by decide +kernel
  accepted := by decide +kernel

def leaf0023 : Leaf 80 window where
  rectangle := ⟨(897/3200),(3607/12800),(313/500),(629/1000)⟩
  data := momentData0000
  roots := ![768790461249675311650,121094734454368243994,946351420360369525,291948775948448225183,8103246169967516140,69855205670701843,199793697693034]
  phase_lower := by decide +kernel
  phase_upper := by decide +kernel
  accepted := by decide +kernel

def leaf0024 : Leaf 80 window where
  rectangle := ⟨(897/3200),(1813/6400),(31/50),(313/500)⟩
  data := momentData0000
  roots := ![901681624404006164013,132333154481260468121,1124202335451647756,300311109650132855132,8103246170199805455,69855205757232675,199793697693034]
  phase_lower := by decide +kernel
  phase_upper := by decide +kernel
  accepted := by decide +kernel

def leaf0025 : Leaf 80 window where
  rectangle := ⟨(3569/12800),(897/3200),(629/1000),(79/125)⟩
  data := momentData0000
  roots := ![740504345213255317806,111671386611656007668,849897806611468004,291965451573746386508,8103246218866132464,69855205610130260,199793697693034]
  phase_lower := by decide +kernel
  phase_upper := by decide +kernel
  accepted := by decide +kernel

def leaf0026 : Leaf 80 window where
  rectangle := ⟨(3569/12800),(897/3200),(313/500),(629/1000)⟩
  data := momentData0000
  roots := ![717393631617780298295,111217878504213450379,868853134969663085,291948582976803678163,8103246218866132464,69855205610130260,199793697693034]
  phase_lower := by decide +kernel
  phase_upper := by decide +kernel
  accepted := by decide +kernel

def leaf0027 : Leaf 80 window where
  rectangle := ⟨(71/256),(3569/12800),(629/1000),(79/125)⟩
  data := momentData0000
  roots := ![688934065097782898076,101858198938476914063,775339024839496237,291965262619760065723,8103246266480369117,69855205549558677,199793697693034]
  phase_lower := by decide +kernel
  phase_upper := by decide +kernel
  accepted := by decide +kernel

def leaf0028 : Leaf 80 window where
  rectangle := ⟨(71/256),(3569/12800),(313/500),(629/1000)⟩
  data := momentData0000
  roots := ![666267551092303254875,101445039978293932502,792573603628821400,291948394047440771408,8103246266480369117,69855205549558677,199793697693034]
  phase_lower := by decide +kernel
  phase_upper := by decide +kernel
  accepted := by decide +kernel

def leaf0029 : Leaf 80 window where
  rectangle := ⟨(71/256),(897/3200),(31/50),(313/500)⟩
  data := momentData0000
  roots := ![799696367349928344597,112366358215750469417,956429011864627310,300310707689645740703,8103246266700723204,69855205627436427,199793697693034]
  phase_lower := by decide +kernel
  phase_upper := by decide +kernel
  accepted := by decide +kernel

def leaf0030 : Leaf 80 window where
  rectangle := ⟨(3531/12800),(71/256),(629/1000),(79/125)⟩
  data := momentData0000
  roots := ![637636897407369502904,92148905491791003822,701958878215994777,291965077644663643397,8103246312837304163,69855205488987095,199793697693034]
  phase_lower := by decide +kernel
  phase_upper := by decide +kernel
  accepted := by decide +kernel

def leaf0031 : Leaf 80 window where
  rectangle := ⟨(3531/12800),(71/256),(313/500),(629/1000)⟩
  data := momentData0000
  roots := ![615412219673244181394,91775668246934340684,717499981483320031,291948209096517595161,8103246312837304163,69855205488987095,199793697693034]
  phase_lower := by decide +kernel
  phase_upper := by decide +kernel
  accepted := by decide +kernel

end Erdos513.Certificates.ArithmeticA9Part1Data
