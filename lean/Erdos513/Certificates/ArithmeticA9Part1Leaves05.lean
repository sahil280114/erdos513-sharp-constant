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

def leaf0160 : Leaf 80 window where
  rectangle := ⟨(123/512),(1547/6400),(31/50),(623/1000)⟩
  data := momentData0001
  roots := ![157336464036081722893,-625179525002376033,153024647890555037,299113003668550029495,8313517351579748929,71333674364015568,204142329892053]
  phase_lower := by decide +kernel
  phase_upper := by decide +kernel
  accepted := by decide +kernel

def leaf0161 : Leaf 80 window where
  rectangle := ⟨(191/800),(123/512),(623/1000),(313/500)⟩
  data := momentData0001
  roots := ![86968066308809090486,-1652272040565316761,225230774560828301,298909944958978971835,8313517427917361727,71333674372489306,204142329892053]
  phase_lower := by decide +kernel
  phase_upper := by decide +kernel
  accepted := by decide +kernel

def leaf0162 : Leaf 80 window where
  rectangle := ⟨(191/800),(123/512),(31/50),(623/1000)⟩
  data := momentData0001
  roots := ![109847316744549211509,-1620018875284722431,224827005185510631,299112940691620331652,8313517427917361727,71333674372489306,204142329892053]
  phase_lower := by decide +kernel
  phase_upper := by decide +kernel
  accepted := by decide +kernel

def leaf0163 : Leaf 80 window where
  rectangle := ⟨(6093/25600),(191/800),(1261/2000),(79/125)⟩
  data := momentData0001
  roots := ![-41679545795353980849,-2792099939013056495,255370617934025543,295416461679605931523,8313517465206250288,71333674364015568,204142329892053]
  phase_lower := by decide +kernel
  phase_upper := by decide +kernel
  accepted := by decide +kernel

def leaf0164 : Leaf 80 window where
  rectangle := ⟨(6093/25600),(191/800),(629/1000),(1261/2000)⟩
  data := momentData0001
  roots := ![-35515089347885667658,-2767023757929781973,254991470646483884,295396365996540017275,8313517465206250288,71333674364015568,204142329892053]
  phase_lower := by decide +kernel
  phase_upper := by decide +kernel
  accepted := by decide +kernel

def leaf0165 : Leaf 80 window where
  rectangle := ⟨(3037/12800),(6093/25600),(1261/2000),(79/125)⟩
  data := momentData0001
  roots := ![-56597086482670148837,-3313923629838381065,290696756791673165,295416431257624972279,8313517501918415314,71333674380963045,204142329892053]
  phase_lower := by decide +kernel
  phase_upper := by decide +kernel
  accepted := by decide +kernel

def leaf0166 : Leaf 80 window where
  rectangle := ⟨(3037/12800),(6093/25600),(629/1000),(1261/2000)⟩
  data := momentData0001
  roots := ![-50350550320960373922,-3284178946413844277,290229596365038195,295396335573792434473,8313517501918415314,71333674380963045,204142329892053]
  phase_lower := by decide +kernel
  phase_upper := by decide +kernel
  accepted := by decide +kernel

def leaf0167 : Leaf 80 window where
  rectangle := ⟨(3037/12800),(191/800),(313/500),(629/1000)⟩
  data := momentData0001
  roots := ![16971751777289610526,-2705490283701714858,296838944107071430,298918417361719061757,8313517501918415314,71333674380963045,204142329892053]
  phase_lower := by decide +kernel
  phase_upper := by decide +kernel
  accepted := by decide +kernel

def leaf0168 : Leaf 80 window where
  rectangle := ⟨(1211/5120),(3037/12800),(1261/2000),(79/125)⟩
  data := momentData0001
  roots := ![-71468271487794660165,-3832503033470100271,325692824120826997,295416401212739810422,8313517538060764117,71333674389436783,204142329892053]
  phase_lower := by decide +kernel
  phase_upper := by decide +kernel
  accepted := by decide +kernel

def leaf0169 : Leaf 80 window where
  rectangle := ⟨(1211/5120),(3037/12800),(629/1000),(1261/2000)⟩
  data := momentData0001
  roots := ![-65139911477516673199,-3798118872328621592,325138467921052658,295396305528152313071,8313517538060764117,71333674389436783,204142329892053]
  phase_lower := by decide +kernel
  phase_upper := by decide +kernel
  accepted := by decide +kernel

def leaf0170 : Leaf 80 window where
  rectangle := ⟨(1509/6400),(1211/5120),(1261/2000),(79/125)⟩
  data := momentData0001
  roots := ![-86293100810727514831,-4347848266595977960,360360882377420689,295416371541433785558,8313517573640494839,71333674389436783,204142329892053]
  phase_lower := by decide +kernel
  phase_upper := by decide +kernel
  accepted := by decide +kernel

def leaf0171 : Leaf 80 window where
  rectangle := ⟨(1509/6400),(1211/5120),(629/1000),(1261/2000)⟩
  data := momentData0001
  roots := ![-79883172817554565489,-4308853561855507757,359720142694293750,295396275856102863615,8313517573640494839,71333674389436783,204142329892053]
  phase_lower := by decide +kernel
  phase_upper := by decide +kernel
  accepted := by decide +kernel

def leaf0172 : Leaf 80 window where
  rectangle := ⟨(1509/6400),(3037/12800),(313/500),(629/1000)⟩
  data := momentData0001
  roots := ![-19014568760834190382,-3714200854875357725,366784321021397421,298918355637455404033,8313517573640494839,71333674397910522,204142329892053]
  phase_lower := by decide +kernel
  phase_upper := by decide +kernel
  accepted := by decide +kernel

def leaf0173 : Leaf 80 window where
  rectangle := ⟨(3037/12800),(191/800),(623/1000),(313/500)⟩
  data := momentData0001
  roots := ![39219808992738756713,-2654359427305469446,296114660737249879,298909883603977208214,8313517501918415314,71333674380963045,204142329892053]
  phase_lower := by decide +kernel
  phase_upper := by decide +kernel
  accepted := by decide +kernel

def leaf0174 : Leaf 80 window where
  rectangle := ⟨(3037/12800),(191/800),(31/50),(623/1000)⟩
  data := momentData0001
  roots := ![62649513018842746925,-2602640094162154753,295301404922131562,299112879251717718135,8313517501918415314,71333674380963045,204142329892053]
  phase_lower := by decide +kernel
  phase_upper := by decide +kernel
  accepted := by decide +kernel

def leaf0175 : Leaf 80 window where
  rectangle := ⟨(1509/6400),(3037/12800),(623/1000),(313/500)⟩
  data := momentData0001
  roots := ![-5046452158117739652,-3644063631856946504,365679525733946733,298909823755769547627,8313517573640494839,71333674397910522,204142329892053]
  phase_lower := by decide +kernel
  phase_upper := by decide +kernel
  accepted := by decide +kernel

def leaf0176 : Leaf 80 window where
  rectangle := ⟨(1509/6400),(3037/12800),(31/50),(623/1000)⟩
  data := momentData0001
  roots := ![15743052858962329145,-3573118674731350340,364464322215090044,299112819320534039732,8313517573640494839,71333674397910522,204142329892053]
  phase_lower := by decide +kernel
  phase_upper := by decide +kernel
  accepted := by decide +kernel

def leaf0177 : Leaf 80 window where
  rectangle := ⟨(6017/25600),(1509/6400),(1261/2000),(79/125)⟩
  data := momentData0001
  roots := ![-101071574451468712836,-4859969445903777982,394702987553534027,295416342240212169732,8313517608664587497,71333674397910522,204142329892053]
  phase_lower := by decide +kernel
  phase_upper := by decide +kernel
  accepted := by decide +kernel

def leaf0178 : Leaf 80 window where
  rectangle := ⟨(6017/25600),(1509/6400),(629/1000),(1261/2000)⟩
  data := momentData0001
  roots := ![-94580334341074050790,-4816393041175896612,393976671616485501,295396246554149230019,8313517608664587497,71333674397910522,204142329892053]
  phase_lower := by decide +kernel
  phase_upper := by decide +kernel
  accepted := by decide +kernel

def leaf0179 : Leaf 80 window where
  rectangle := ⟨(2999/12800),(6017/25600),(1261/2000),(79/125)⟩
  data := momentData0001
  roots := ![-115803692410018254179,-5368876688081264184,428721189177392919,295416313305602098800,8313517643140167527,71333674397910522,204142329892053]
  phase_lower := by decide +kernel
  phase_upper := by decide +kernel
  accepted := by decide +kernel

def leaf0180 : Leaf 80 window where
  rectangle := ⟨(2999/12800),(6017/25600),(629/1000),(1261/2000)⟩
  data := momentData0001
  roots := ![-109231396048075129104,-5320747336471181993,427910099171309493,295396217618818420941,8313517643140167527,71333674397910522,204142329892053]
  phase_lower := by decide +kernel
  phase_upper := by decide +kernel
  accepted := by decide +kernel

def leaf0181 : Leaf 80 window where
  rectangle := ⟨(2999/12800),(1509/6400),(313/500),(629/1000)⟩
  data := momentData0001
  roots := ![-48248440778741124999,-4710368910274277661,435420097657788328,298918295438584799176,8313517643140167527,71333674406384261,204142329892053]
  phase_lower := by decide +kernel
  phase_upper := by decide +kernel
  accepted := by decide +kernel

def leaf0182 : Leaf 80 window where
  rectangle := ⟨(5979/25600),(2999/12800),(1261/2000),(79/125)⟩
  data := momentData0001
  roots := ![-130489454686376138861,-5874580109816200414,462417530313369405,295416284734152503800,8313517677073924111,71333674397910522,204142329892053]
  phase_lower := by decide +kernel
  phase_upper := by decide +kernel
  accepted := by decide +kernel

def leaf0183 : Leaf 80 window where
  rectangle := ⟨(5979/25600),(2999/12800),(629/1000),(1261/2000)⟩
  data := momentData0001
  roots := ![-123836357938557800430,-5821926473922757741,461522463394404866,295396189046659241144,8313517677073924111,71333674397910522,204142329892053]
  phase_lower := by decide +kernel
  phase_upper := by decide +kernel
  accepted := by decide +kernel

def leaf0184 : Leaf 80 window where
  rectangle := ⟨(149/640),(5979/25600),(1261/2000),(79/125)⟩
  data := momentData0001
  roots := ![-145128861280542366881,-6377089827796350521,495794047561981662,295416256522434042334,8313517710472764558,71333674406384261,204142329892053]
  phase_lower := by decide +kernel
  phase_upper := by decide +kernel
  accepted := by decide +kernel

def leaf0185 : Leaf 80 window where
  rectangle := ⟨(149/640),(5979/25600),(629/1000),(1261/2000)⟩
  data := momentData0001
  roots := ![-138395220012522064768,-6319940479712017693,494815795873368310,295396160834242222877,8313517710472764558,71333674406384261,204142329892053]
  phase_lower := by decide +kernel
  phase_upper := by decide +kernel
  accepted := by decide +kernel

def leaf0186 : Leaf 80 window where
  rectangle := ⟨(149/640),(2999/12800),(313/500),(629/1000)⟩
  data := momentData0001
  roots := ![-77299574641833623205,-5694072916862610349,502762723455045023,298918236736657935482,8313517710472764558,71333674414857999,204142329892053]
  phase_lower := by decide +kernel
  phase_upper := by decide +kernel
  accepted := by decide +kernel

def leaf0187 : Leaf 80 window where
  rectangle := ⟨(2999/12800),(1509/6400),(623/1000),(313/500)⟩
  data := momentData0001
  roots := ![-33950190433022135520,-4621461642777995300,433941834924389745,298909765386430247769,8313517643140167527,71333674406384261,204142329892053]
  phase_lower := by decide +kernel
  phase_upper := by decide +kernel
  accepted := by decide +kernel

def leaf0188 : Leaf 80 window where
  rectangle := ⟨(2999/12800),(1509/6400),(31/50),(623/1000)⟩
  data := momentData0001
  roots := ![-18921587450540283705,-4531530110088986535,432332129342026538,299112760870110888210,8313517643140167527,71333674406384261,204142329892053]
  phase_lower := by decide +kernel
  phase_upper := by decide +kernel
  accepted := by decide +kernel

def leaf0189 : Leaf 80 window where
  rectangle := ⟨(149/640),(2999/12800),(623/1000),(313/500)⟩
  data := momentData0001
  roots := ![-62673267377550723810,-5586630448626863197,500917950266639710,298909708468380764534,8313517710472764558,71333674414857999,204142329892053]
  phase_lower := by decide +kernel
  phase_upper := by decide +kernel
  accepted := by decide +kernel

def leaf0190 : Leaf 80 window where
  rectangle := ⟨(149/640),(2999/12800),(31/50),(623/1000)⟩
  data := momentData0001
  roots := ![-47313577371067321106,-5477949893331740681,498921095743549757,299112703872837421792,8313517710472764558,71333674414857999,204142329892053]
  phase_lower := by decide +kernel
  phase_upper := by decide +kernel
  accepted := by decide +kernel

def leaf0191 : Leaf 80 window where
  rectangle := ⟨(5941/25600),(149/640),(1261/2000),(79/125)⟩
  data := momentData0001
  roots := ![-159721912192516938240,-6876415958709478352,528852771059893988,295416228667039029931,8313517743343450760,71333674414857999,204142329892053]
  phase_lower := by decide +kernel
  phase_upper := by decide +kernel
  accepted := by decide +kernel

end Erdos513.Certificates.ArithmeticA9Part1Data
