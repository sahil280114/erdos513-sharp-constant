import Erdos513.Certificates.ArithmeticA9Part0Moments

/- Original A9 rows, Howe--Huffman--Kohlmeyer--Kruer, Hexagon 2611.00583v1.
AI-assisted certificate generation. Every proof field is kernel checked;
the external arithmetic only proposes witnesses. -/
set_option maxHeartbeats 0
set_option maxRecDepth 300000
set_option Elab.async false

namespace Erdos513.Certificates.ArithmeticA9Part0Data
open ArithmeticWindowCertificate ArithmeticRows EndpointInterval
open ArithmeticGroupedMoments

def leaf0128 : Leaf 80 window where
  rectangle := ⟨(19/100),(81/400),(253/400),(2029/3200)⟩
  data := momentData0002
  roots := ![-161595994371379943482,-6943998002637308312,698666431690574690,3046432217399207,21715436829135725021,700449933019374163,6346110422635942]
  phase_lower := by decide +kernel
  phase_upper := by decide +kernel
  accepted := by decide +kernel

def leaf0129 : Leaf 80 window where
  rectangle := ⟨(81/400),(167/800),(253/400),(2029/3200)⟩
  data := momentData0002
  roots := ![-12315984837396170068,-2313553731451088517,375627563636103996,3135850221641044,21715436576414600373,700449932922722221,6346110422635942]
  phase_lower := by decide +kernel
  phase_upper := by decide +kernel
  accepted := by decide +kernel

def leaf0130 : Leaf 80 window where
  rectangle := ⟨(167/800),(339/1600),(253/400),(2029/3200)⟩
  data := momentData0002
  roots := ![102789618314084924855,348072929371404747,189690752271084751,3183716468354638,21715436417247809379,700449932858862903,6346110422635942]
  phase_lower := by decide +kernel
  phase_upper := by decide +kernel
  accepted := by decide +kernel

def leaf0131 : Leaf 80 window where
  rectangle := ⟨(339/1600),(43/200),(253/400),(2029/3200)⟩
  data := momentData0002
  roots := ![262839178539380817074,12377040127557871808,92728020310943754,3249309911803195,21715436328285210921,700449932821755461,6346110422635942]
  phase_lower := by decide +kernel
  phase_upper := by decide +kernel
  accepted := by decide +kernel

def leaf0132 : Leaf 80 window where
  rectangle := ⟨(19/100),(81/400),(1007/1600),(253/400)⟩
  data := momentData0002
  roots := ![-210554190776076449653,-4491094530165425878,705643057719495805,3083698070782267,21715436829135725021,700449933019374163,6346110422635942]
  phase_lower := by decide +kernel
  phase_upper := by decide +kernel
  accepted := by decide +kernel

def leaf0133 : Leaf 80 window where
  rectangle := ⟨(81/400),(167/800),(1007/1600),(253/400)⟩
  data := momentData0002
  roots := ![-62220692825155924618,803988632203619927,379367106447420410,3174167493765795,21715436576414600373,700449932922722221,6346110422635942]
  phase_lower := by decide +kernel
  phase_upper := by decide +kernel
  accepted := by decide +kernel

def leaf0134 : Leaf 80 window where
  rectangle := ⟨(167/800),(43/200),(1007/1600),(2019/3200)⟩
  data := momentData0002
  roots := ![-6970563913526676711,15986331671083846060,195233405274648798,3265302807325188,21715436417378553345,700449932858862903,6346110422635942]
  phase_lower := by decide +kernel
  phase_upper := by decide +kernel
  accepted := by decide +kernel

def leaf0135 : Leaf 80 window where
  rectangle := ⟨(167/800),(43/200),(2019/3200),(253/400)⟩
  data := momentData0002
  roots := ![143604366875781504763,12346162598854453165,194842500287229422,3264830355212560,21715436417378553345,700449932858862903,6346110422635942]
  phase_lower := by decide +kernel
  phase_upper := by decide +kernel
  accepted := by decide +kernel

def leaf0136 : Leaf 80 window where
  rectangle := ⟨(19/100),(81/400),(501/800),(1007/1600)⟩
  data := momentData0002
  roots := ![-397906424838107326923,-2609585865616022159,706958576076096584,3085060510355950,21715436829135725021,700449933019374163,6346110422635942]
  phase_lower := by decide +kernel
  phase_upper := by decide +kernel
  accepted := by decide +kernel

def leaf0137 : Leaf 80 window where
  rectangle := ⟨(81/400),(167/800),(501/800),(1007/1600)⟩
  data := momentData0002
  roots := ![-250638607112395135283,8870818353053689351,380121956407797163,3175410328279920,21715436576414600373,700449932922722221,6346110422635942]
  phase_lower := by decide +kernel
  phase_upper := by decide +kernel
  accepted := by decide +kernel

def leaf0138 : Leaf 80 window where
  rectangle := ⟨(167/800),(43/200),(501/800),(1007/1600)⟩
  data := momentData0002
  roots := ![-56890461801848982753,31208022370553436967,197352863506390422,3306272476666376,21715436417378553345,700449932858862903,6346110422635942]
  phase_lower := by decide +kernel
  phase_upper := by decide +kernel
  accepted := by decide +kernel

def leaf0139 : Leaf 80 window where
  rectangle := ⟨(19/100),(81/400),(31/50),(501/800)⟩
  data := momentData0002
  roots := ![-490959669963305485512,20910056691845999875,721345658954616263,3162103225091362,21715436829135725021,700449933019374163,6346110422635942]
  phase_lower := by decide +kernel
  phase_upper := by decide +kernel
  accepted := by decide +kernel

def leaf0140 : Leaf 80 window where
  rectangle := ⟨(81/400),(43/200),(31/50),(997/1600)⟩
  data := momentData0002
  roots := ![-390018549941747849306,48612393414044281777,393287490291180393,3337303726960727,21715436576666791203,700449932922722221,6346110422635942]
  phase_lower := by decide +kernel
  phase_upper := by decide +kernel
  accepted := by decide +kernel

def leaf0141 : Leaf 80 window where
  rectangle := ⟨(81/400),(167/800),(997/1600),(501/800)⟩
  data := momentData0002
  roots := ![-438633165487694751599,17194590682606590185,380858112358337194,3176555181280626,21715436576414600373,700449932922722221,6346110422635942]
  phase_lower := by decide +kernel
  phase_upper := by decide +kernel
  accepted := by decide +kernel

def leaf0142 : Leaf 80 window where
  rectangle := ⟨(167/800),(43/200),(997/1600),(501/800)⟩
  data := momentData0002
  roots := ![-245699259588996863809,39364907996222712107,198128364355863707,3307562676906677,21715436417378553345,700449932858862903,6346110422635942]
  phase_lower := by decide +kernel
  phase_upper := by decide +kernel
  accepted := by decide +kernel

end Erdos513.Certificates.ArithmeticA9Part0Data
