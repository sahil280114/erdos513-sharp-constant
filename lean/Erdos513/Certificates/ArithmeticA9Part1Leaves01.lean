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

def leaf0032 : Leaf 80 window where
  rectangle := ⟨(439/1600),(3531/12800),(629/1000),(79/125)⟩
  data := momentData0000
  roots := ![586612842142015132294,82542953365878963811,629744879664984193,291964896585284918012,8103246357963568093,69855205428415512,199793697693034]
  phase_lower := by decide +kernel
  phase_upper := by decide +kernel
  accepted := by decide +kernel

def leaf0033 : Leaf 80 window where
  rectangle := ⟨(439/1600),(3531/12800),(313/500),(629/1000)⟩
  data := momentData0000
  roots := ![564827637360603077853,82209212680459325243,643619491724957999,291948028060867997331,8103246357963568093,69855205428415512,199793697693034]
  phase_lower := by decide +kernel
  phase_upper := by decide +kernel
  accepted := by decide +kernel

def leaf0034 : Leaf 80 window where
  rectangle := ⟨(439/1600),(71/256),(31/50),(313/500)⟩
  data := momentData0000
  roots := ![698779917242281095601,92817769262920101944,793881805346546580,300310322385261489550,8103246358172509120,69855205506293261,199793697693034]
  phase_lower := by decide +kernel
  phase_upper := by decide +kernel
  accepted := by decide +kernel

def leaf0035 : Leaf 80 window where
  rectangle := ⟨(3493/12800),(439/1600),(629/1000),(79/125)⟩
  data := momentData0000
  roots := ![535861899301719786242,73039789655021480899,558684608609656725,291964719379123902804,8103246401885493018,69855205367843929,199793697693034]
  phase_lower := by decide +kernel
  phase_upper := by decide +kernel
  accepted := by decide +kernel

def leaf0036 : Leaf 80 window where
  rectangle := ⟨(3493/12800),(439/1600),(313/500),(629/1000)⟩
  data := momentData0000
  roots := ![514513804154379944249,72745122649193536504,570919425591857795,291947850877997988031,8103246401885493018,69855205367843929,199793697693034]
  phase_lower := by decide +kernel
  phase_upper := by decide +kernel
  accepted := by decide +kernel

def leaf0037 : Leaf 80 window where
  rectangle := ⟨(1737/6400),(3493/12800),(629/1000),(79/125)⟩
  data := momentData0000
  roots := ![485384068886483464750,63638861453499241948,488765710972376289,291964545964349230063,8103246444628963475,69855205315925429,199793697693034]
  phase_lower := by decide +kernel
  phase_upper := by decide +kernel
  accepted := by decide +kernel

def leaf0038 : Leaf 80 window where
  rectangle := ⟨(1737/6400),(3493/12800),(313/500),(629/1000)⟩
  data := momentData0000
  roots := ![464470720054574780583,63382847523461624784,499387142368465387,291947677486082144091,8103246444628963475,69855205315925429,199793697693034]
  phase_lower := by decide +kernel
  phase_upper := by decide +kernel
  accepted := by decide +kernel

def leaf0039 : Leaf 80 window where
  rectangle := ⟨(1737/6400),(439/1600),(31/50),(313/500)⟩
  data := momentData0000
  roots := ![598932274081064417022,73682961433866022066,636451050007648401,300309953213902733438,8103246444826939012,69855205385150095,199793697693034]
  phase_lower := by decide +kernel
  phase_upper := by decide +kernel
  accepted := by decide +kernel

def leaf0040 : Leaf 80 window where
  rectangle := ⟨(691/2560),(1737/6400),(629/1000),(79/125)⟩
  data := momentData0000
  roots := ![435179350896306167817,54339615855592933829,419975899174678469,291964376279794555462,8103246486219416430,69855205264006929,199793697693034]
  phase_lower := by decide +kernel
  phase_upper := by decide +kernel
  accepted := by decide +kernel

def leaf0041 : Leaf 80 window where
  rectangle := ⟨(691/2560),(1737/6400),(313/500),(629/1000)⟩
  data := momentData0000
  roots := ![414698385061187586855,54121836673588240408,429010069385550203,291947507823960013607,8103246486219416430,69855205264006929,199793697693034]
  phase_lower := by decide +kernel
  phase_upper := by decide +kernel
  accepted := by decide +kernel

def leaf0042 : Leaf 80 window where
  rectangle := ⟨(859/3200),(691/2560),(629/1000),(79/125)⟩
  data := momentData0000
  roots := ![385247745331187895443,45141499955583243408,352302952137270521,291964210264954962361,8103246526681841276,69855205212088429,199793697693034]
  phase_lower := by decide +kernel
  phase_upper := by decide +kernel
  accepted := by decide +kernel

def leaf0043 : Leaf 80 window where
  rectangle := ⟨(859/3200),(691/2560),(313/500),(629/1000)⟩
  data := momentData0000
  roots := ![365196799174218363064,44961539469898033692,359775702020205143,291947341831132520465,8103246526681841276,69855205212088429,199793697693034]
  phase_lower := by decide +kernel
  phase_upper := by decide +kernel
  accepted := by decide +kernel

def leaf0044 : Leaf 80 window where
  rectangle := ⟨(859/3200),(1737/6400),(31/50),(313/500)⟩
  data := momentData0000
  roots := ![500153437866278308862,54957508539684886151,484028242767769283,300309599663559783683,8103246526869298894,69855205281313096,199793697693034]
  phase_lower := by decide +kernel
  phase_upper := by decide +kernel
  accepted := by decide +kernel

def leaf0045 : Leaf 80 window where
  rectangle := ⟨(3417/12800),(859/3200),(629/1000),(79/125)⟩
  data := momentData0000
  roots := ![335589252191128647629,36043960847750857550,285734715280031375,291964047859983366133,8103246566040779836,69855205168823013,199793697693034]
  phase_lower := by decide +kernel
  phase_upper := by decide +kernel
  accepted := by decide +kernel

def leaf0046 : Leaf 80 window where
  rectangle := ⟨(3417/12800),(859/3200),(313/500),(629/1000)⟩
  data := momentData0000
  roots := ![315965962393667109213,35901405282715654960,291671603695846576,291947179447758368877,8103246566040779836,69855205168823013,199793697693034]
  phase_lower := by decide +kernel
  phase_upper := by decide +kernel
  accepted := by decide +kernel

def leaf0047 : Leaf 80 window where
  rectangle := ⟨(1699/6400),(3417/12800),(629/1000),(79/125)⟩
  data := momentData0000
  roots := ![286203871476128424374,27046445626376463122,220259100522011630,291963889005686918467,8103246604320550145,69855205125557596,199793697693034]
  phase_lower := by decide +kernel
  phase_upper := by decide +kernel
  accepted := by decide +kernel

def leaf0048 : Leaf 80 window where
  rectangle := ⟨(1699/6400),(3417/12800),(313/500),(629/1000)⟩
  data := momentData0000
  roots := ![267005874719533825299,26940883482365754533,224685405882214341,291947020614650447911,8103246604320550145,69855205125557596,199793697693034]
  phase_lower := by decide +kernel
  phase_upper := by decide +kernel
  accepted := by decide +kernel

def leaf0049 : Leaf 80 window where
  rectangle := ⟨(1699/6400),(859/3200),(31/50),(313/500)⟩
  data := momentData0000
  roots := ![402443408597922771117,36636984391473350560,336506043356339400,300309261233172284533,8103246604497937416,69855205186129180,199793697693034]
  phase_lower := by decide +kernel
  phase_upper := by decide +kernel
  accepted := by decide +kernel

def leaf0050 : Leaf 80 window where
  rectangle := ⟨(3379/12800),(1699/6400),(629/1000),(79/125)⟩
  data := momentData0000
  roots := ![237091603186187225679,18148401385740746991,155864086281433559,291963733643523411697,8103246641544948071,69855205073639096,199793697693034]
  phase_lower := by decide +kernel
  phase_upper := by decide +kernel
  accepted := by decide +kernel

def leaf0051 : Leaf 80 window where
  rectangle := ⟨(3379/12800),(1699/6400),(313/500),(629/1000)⟩
  data := momentData0000
  roots := ![218316536151818511325,18079423439172982729,158804808095371748,291946865273272236024,8103246641544948071,69855205073639096,199793697693034]
  phase_lower := by decide +kernel
  phase_upper := by decide +kernel
  accepted := by decide +kernel

def leaf0052 : Leaf 80 window where
  rectangle := ⟨(21/80),(3379/12800),(629/1000),(79/125)⟩
  data := momentData0000
  roots := ![188252447321305051543,9349882688436062134,92537717475691100,291963581715597683105,8103246677737321912,69855205030373680,199793697693034]
  phase_lower := by decide +kernel
  phase_upper := by decide +kernel
  accepted := by decide +kernel

def leaf0053 : Leaf 80 window where
  rectangle := ⟨(21/80),(3379/12800),(313/500),(629/1000)⟩
  data := momentData0000
  roots := ![169897946690521167288,9317084559804983813,94017577897705568,291946713365734205598,8103246677737321912,69855205030373680,199793697693034]
  phase_lower := by decide +kernel
  phase_upper := by decide +kernel
  accepted := by decide +kernel

def leaf0054 : Leaf 80 window where
  rectangle := ⟨(21/80),(1699/6400),(31/50),(313/500)⟩
  data := momentData0000
  roots := ![321228913482569016924,18718190569229619757,193778274312382601,300308937432510866593,8103246677905086407,69855205090945263,199793697693034]
  phase_lower := by decide +kernel
  phase_upper := by decide +kernel
  accepted := by decide +kernel

def leaf0055 : Leaf 80 window where
  rectangle := ⟨(3341/12800),(21/80),(629/1000),(79/125)⟩
  data := momentData0000
  roots := ![139686403881481901966,1593773028313372046,92210715263880332,291963433164658019242,8103246712920721583,69855204987108263,199793697693034]
  phase_lower := by decide +kernel
  phase_upper := by decide +kernel
  accepted := by decide +kernel

def leaf0056 : Leaf 80 window where
  rectangle := ⟨(3341/12800),(21/80),(313/500),(629/1000)⟩
  data := momentData0000
  roots := ![121750106335641793189,1598063212655184699,92407912945248964,291946564834790227463,8103246712920721583,69855204987108263,199793697693034]
  phase_lower := by decide +kernel
  phase_upper := by decide +kernel
  accepted := by decide +kernel

def leaf0057 : Leaf 80 window where
  rectangle := ⟨(1661/6400),(3341/12800),(629/1000),(79/125)⟩
  data := momentData0000
  roots := ![91393472866717776949,-475435591472355457,179230640536470573,291963287934092560244,8103246747117749428,69855204943842847,199793697693034]
  phase_lower := by decide +kernel
  phase_upper := by decide +kernel
  accepted := by decide +kernel

def leaf0058 : Leaf 80 window where
  rectangle := ⟨(1661/6400),(3341/12800),(313/500),(629/1000)⟩
  data := momentData0000
  roots := ![76615208709528599762,-450163461228391606,178539735267966213,291946419623833975443,8103246747117749428,69855204943842847,199793697693034]
  phase_lower := by decide +kernel
  phase_upper := by decide +kernel
  accepted := by decide +kernel

def leaf0059 : Leaf 80 window where
  rectangle := ⟨(1661/6400),(21/80),(31/50),(313/500)⟩
  data := momentData0000
  roots := ![256135837534951023159,3068037762692261880,195102258725635483,300308627782058800228,8103246747276338718,69855204995761347,199793697693034]
  phase_lower := by decide +kernel
  phase_upper := by decide +kernel
  accepted := by decide +kernel

def leaf0060 : Leaf 80 window where
  rectangle := ⟨(3303/12800),(1661/6400),(629/1000),(79/125)⟩
  data := momentData0000
  roots := ![43373654277012676491,-1307954002440044726,264881959140638386,291963145967925704144,8103246780350634813,69855204909230513,199793697693034]
  phase_lower := by decide +kernel
  phase_upper := by decide +kernel
  accepted := by decide +kernel

def leaf0061 : Leaf 80 window where
  rectangle := ⟨(3303/12800),(1661/6400),(313/500),(629/1000)⟩
  data := momentData0000
  roots := ![43947901438960000042,-1258669714475067614,263318714804048396,291946277676895330873,8103246780350634813,69855204909230513,199793697693034]
  phase_lower := by decide +kernel
  phase_upper := by decide +kernel
  accepted := by decide +kernel

def leaf0062 : Leaf 80 window where
  rectangle := ⟨(6587/25600),(3303/12800),(629/1000),(79/125)⟩
  data := momentData0000
  roots := ![-9666782964444118841,-2291475211711647268,301238703885703016,291962999928057133797,8103246796538155343,69855204857312013,199793697693034]
  phase_lower := by decide +kernel
  phase_upper := by decide +kernel
  accepted := by decide +kernel

def leaf0063 : Leaf 80 window where
  rectangle := ⟨(821/3200),(6587/25600),(629/1000),(79/125)⟩
  data := momentData0000
  roots := ![-23706319346842651981,-2698558943658458690,343199650349061249,291962931819559698741,8103246812568056288,69855204840005846,199793697693034]
  phase_lower := by decide +kernel
  phase_upper := by decide +kernel
  accepted := by decide +kernel

end Erdos513.Certificates.ArithmeticA9Part1Data
