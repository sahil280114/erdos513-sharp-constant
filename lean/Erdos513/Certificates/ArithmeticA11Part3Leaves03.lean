import Erdos513.Certificates.ArithmeticA11Part3Moments

/- Original A11 rows, Howe--Huffman--Kohlmeyer--Kruer, Hexagon 2611.00583v1.
AI-assisted certificate generation. Every proof field is kernel checked;
the external arithmetic only proposes witnesses. -/
set_option maxHeartbeats 0
set_option maxRecDepth 300000
set_option Elab.async false

namespace Erdos513.Certificates.ArithmeticA11Part3Data
open ArithmeticWindowCertificate ArithmeticRows EndpointInterval
open ArithmeticGroupedMoments

def leaf0096 : Leaf 80 window where
  rectangle := ⟨(619/2000),(2477/8000),(16419/25600),(41079/64000)⟩
  data := momentData0000
  roots := ![229713048860625601640,71144633951449676232,12935967712282529560,914754015558259,849628922904756,2099066025860955323,75123362812628138,598328325512708]
  phase_lower := by decide +kernel
  phase_upper := by decide +kernel
  accepted := by decide +kernel

def leaf0097 : Leaf 80 window where
  rectangle := ⟨(619/2000),(2477/8000),(5127/8000),(16419/25600)⟩
  data := momentData0000
  roots := ![235335590052045273360,72792907029573303540,13233818125189225257,903804472573168,850981548473937,2099066025860955323,75123362812628138,598328325512708]
  phase_lower := by decide +kernel
  phase_upper := by decide +kernel
  accepted := by decide +kernel

def leaf0098 : Leaf 80 window where
  rectangle := ⟨(2479/8000),(31/100),(81969/128000),(5127/8000)⟩
  data := momentData0000
  roots := ![249363331316752602537,72955251606564176407,13561546077653356520,933835144620367,852292315085649,2099066025830430762,75123362812628138,598328325512708]
  phase_lower := by decide +kernel
  phase_upper := by decide +kernel
  accepted := by decide +kernel

def leaf0099 : Leaf 80 window where
  rectangle := ⟨(2479/8000),(31/100),(40953/64000),(81969/128000)⟩
  data := momentData0000
  roots := ![255157248212202051784,74622145599330747996,13861890040902250621,922958399183813,853615917339729,2099066025830430762,75123362812628138,598328325512708]
  phase_lower := by decide +kernel
  phase_upper := by decide +kernel
  accepted := by decide +kernel

def leaf0100 : Leaf 80 window where
  rectangle := ⟨(1239/4000),(2479/8000),(81969/128000),(5127/8000)⟩
  data := momentData0000
  roots := ![246578374780812782226,73454255645425775528,13551980040179226532,920147762419484,852301550027943,2099066025840797594,75123362812628138,598328325512708]
  phase_lower := by decide +kernel
  phase_upper := by decide +kernel
  accepted := by decide +kernel

def leaf0101 : Leaf 80 window where
  rectangle := ⟨(1239/4000),(2479/8000),(40953/64000),(81969/128000)⟩
  data := momentData0000
  roots := ![252350975092485724887,75121528641895185006,13852301922789016013,909236225151444,853625339368735,2099066025840797594,75123362812628138,598328325512708]
  phase_lower := by decide +kernel
  phase_upper := by decide +kernel
  accepted := by decide +kernel

def leaf0102 : Leaf 80 window where
  rectangle := ⟨(2479/8000),(31/100),(81843/128000),(40953/64000)⟩
  data := momentData0000
  roots := ![261004989872570082921,76298931744931958225,14163446193938812283,912065673405953,854925223611502,2099066025830430762,75123362812628138,598328325512708]
  phase_lower := by decide +kernel
  phase_upper := by decide +kernel
  accepted := by decide +kernel

def leaf0103 : Leaf 80 window where
  rectangle := ⟨(2479/8000),(31/100),(4089/6400),(81843/128000)⟩
  data := momentData0000
  roots := ![266906613892655732527,77985615036650429578,14466213644526123538,901157084757988,856220191077580,2099066025830430762,75123362812628138,598328325512708]
  phase_lower := by decide +kernel
  phase_upper := by decide +kernel
  accepted := by decide +kernel

def leaf0104 : Leaf 80 window where
  rectangle := ⟨(1239/4000),(2479/8000),(81843/128000),(40953/64000)⟩
  data := momentData0000
  roots := ![258177396133089988332,76798691765149798289,14153836060327873442,898308858992252,854934832649282,2099066025840797594,75123362812628138,598328325512708]
  phase_lower := by decide +kernel
  phase_upper := by decide +kernel
  accepted := by decide +kernel

def leaf0105 : Leaf 80 window where
  rectangle := ⟨(1239/4000),(2479/8000),(4089/6400),(163623/256000)⟩
  data := momentData0000
  roots := ![253910481215779360428,76614767697692150292,14295271084821389447,877872981047976,853220258384390,2099066025840797594,75123362812628138,598328325512708]
  phase_lower := by decide +kernel
  phase_upper := by decide +kernel
  accepted := by decide +kernel

def leaf0106 : Leaf 80 window where
  rectangle := ⟨(1239/4000),(2479/8000),(163623/256000),(81843/128000)⟩
  data := momentData0000
  roots := ![250962757496156359183,75769997281029711319,14143712539112673717,883353193355715,852579004795372,2099066025840797594,75123362812628138,598328325512708]
  phase_lower := by decide +kernel
  phase_upper := by decide +kernel
  accepted := by decide +kernel

def leaf0107 : Leaf 80 window where
  rectangle := ⟨(2477/8000),(1239/4000),(81969/128000),(5127/8000)⟩
  data := momentData0000
  roots := ![243794540394929300799,73952857078942956024,13542425572120680203,906482444946659,852310766340386,2099066025850588491,75123362812628138,598328325512708]
  phase_lower := by decide +kernel
  phase_upper := by decide +kernel
  accepted := by decide +kernel

def leaf0108 : Leaf 80 window where
  rectangle := ⟨(2477/8000),(1239/4000),(40953/64000),(81969/128000)⟩
  data := momentData0000
  roots := ![249545832721653778666,75620508773493550140,13842725400795188742,895536171946805,853634742390876,2099066025850588491,75123362812628138,598328325512708]
  phase_lower := by decide +kernel
  phase_upper := by decide +kernel
  accepted := by decide +kernel

def leaf0109 : Leaf 80 window where
  rectangle := ⟨(619/2000),(2477/8000),(81969/128000),(5127/8000)⟩
  data := momentData0000
  roots := ![241011828159102158256,74451056069595849477,13532882664145719205,892839165514072,852319964053058,2099066025860955323,75123362812628138,598328325512708]
  phase_lower := by decide +kernel
  phase_upper := by decide +kernel
  accepted := by decide +kernel

def leaf0110 : Leaf 80 window where
  rectangle := ⟨(619/2000),(2477/8000),(40953/64000),(81969/128000)⟩
  data := momentData0000
  roots := ![246741821099706213121,76119086156729248536,13833160465567231798,881858212814202,853644126436841,2099066025860955323,75123362812628138,598328325512708]
  phase_lower := by decide +kernel
  phase_upper := by decide +kernel
  accepted := by decide +kernel

def leaf0111 : Leaf 80 window where
  rectangle := ⟨(2477/8000),(1239/4000),(81843/128000),(40953/64000)⟩
  data := momentData0000
  roots := ![255350941742952847680,77298048570414638815,14144237549461381425,884574221261811,854944422303341,2099066025850588491,75123362812628138,598328325512708]
  phase_lower := by decide +kernel
  phase_upper := by decide +kernel
  accepted := by decide +kernel

def leaf0112 : Leaf 80 window where
  rectangle := ⟨(991/3200),(1239/4000),(4089/6400),(81843/128000)⟩
  data := momentData0002
  roots := ![23818098242421264021646,341704609587096089,1047493171773867435,3515427290885509,26275495721930343613,57627417315731,83481183679586791,1315803531703993]
  phase_lower := by decide +kernel
  phase_upper := by decide +kernel
  accepted := by decide +kernel

def leaf0113 : Leaf 80 window where
  rectangle := ⟨(2477/8000),(991/3200),(4089/6400),(81843/128000)⟩
  data := momentData0002
  roots := ![23818878000877777930132,367324550949363003,1040944432221296686,3514149440345486,26275495715520533583,57627417315731,83481183679586791,1315803531703993]
  phase_lower := by decide +kernel
  phase_upper := by decide +kernel
  accepted := by decide +kernel

def leaf0114 : Leaf 80 window where
  rectangle := ⟨(619/2000),(2477/8000),(4089/6400),(40953/64000)⟩
  data := momentData0002
  roots := ![23842872191970690930841,630770107039107563,2257942541475268629,3538393561250310,26423021324017900348,57627417315731,83481183679586791,1315803531703993]
  phase_lower := by decide +kernel
  phase_upper := by decide +kernel
  accepted := by decide +kernel

def leaf0115 : Leaf 80 window where
  rectangle := ⟨(619/2000),(31/100),(10191/16000),(4089/6400)⟩
  data := momentData0002
  roots := ![23888565910157304698225,1992182436405186956,5467518963291570516,3652652407878118,26718927243656702809,57627417315731,83481183679586791,1315803531703993]
  phase_lower := by decide +kernel
  phase_upper := by decide +kernel
  accepted := by decide +kernel

def leaf0116 : Leaf 80 window where
  rectangle := ⟨(619/2000),(31/100),(633/1000),(10191/16000)⟩
  data := momentData0002
  roots := ![23979246729684330287632,1992382807096765008,12747747507935657166,3734377576256304,27313298224909097209,57627417315731,83481183679586791,1315803531703993]
  phase_lower := by decide +kernel
  phase_upper := by decide +kernel
  accepted := by decide +kernel

end Erdos513.Certificates.ArithmeticA11Part3Data
