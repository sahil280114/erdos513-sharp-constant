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

def leaf0064 : Leaf 80 window where
  rectangle := ⟨(19/100),(81/400),(4203/6400),(8411/12800)⟩
  data := momentData0001
  roots := ![-506413478095769973679,321022517627041038129,-23786557355819657835,-698304964580562998,99777407978750700092,3878188985624568507,37829714280630810]
  phase_lower := by decide +kernel
  phase_upper := by decide +kernel
  accepted := by decide +kernel

def leaf0065 : Leaf 80 window where
  rectangle := ⟨(81/400),(167/800),(4203/6400),(8411/12800)⟩
  data := momentData0001
  roots := ![-143938066036942761237,318395364023972763791,-23789042621636260169,-698306212500685030,99777408048550168964,3878188985624724370,37829714280630810]
  phase_lower := by decide +kernel
  phase_upper := by decide +kernel
  accepted := by decide +kernel

def leaf0066 : Leaf 80 window where
  rectangle := ⟨(167/800),(43/200),(4203/6400),(8411/12800)⟩
  data := momentData0001
  roots := ![488760617729196904484,322988812208772959752,-23790421552023712064,-698306387188259652,99777408191793861782,3878188985626594715,37829714280630810]
  phase_lower := by decide +kernel
  phase_upper := by decide +kernel
  accepted := by decide +kernel

def leaf0067 : Leaf 80 window where
  rectangle := ⟨(19/100),(81/400),(8411/12800),(263/400)⟩
  data := momentData0001
  roots := ![-498696218504811316631,331249547438425709191,-24594739970761399572,-721915640285185791,99777407978750700092,3878188985624568507,37829714280630810]
  phase_lower := by decide +kernel
  phase_upper := by decide +kernel
  accepted := by decide +kernel

def leaf0068 : Leaf 80 window where
  rectangle := ⟨(81/400),(167/800),(8411/12800),(263/400)⟩
  data := momentData0001
  roots := ![-136493355016016000639,328552372087366053443,-24597220202413482211,-721916874494616522,99777408048550168964,3878188985624724370,37829714280630810]
  phase_lower := by decide +kernel
  phase_upper := by decide +kernel
  accepted := by decide +kernel

def leaf0069 : Leaf 80 window where
  rectangle := ⟨(167/800),(43/200),(8411/12800),(263/400)⟩
  data := momentData0001
  roots := ![500581526568938022239,333104914022075986248,-24598596233062048468,-721917040308865100,99777408191793861782,3878188985626594715,37829714280630810]
  phase_lower := by decide +kernel
  phase_upper := by decide +kernel
  accepted := by decide +kernel

def leaf0070 : Leaf 80 window where
  rectangle := ⟨(19/100),(81/400),(2099/3200),(8401/12800)⟩
  data := momentData0001
  roots := ![-521718321883370840287,300656303079562840971,-22168975124414873196,-651042289901516963,99777407978750700092,3878188985624568507,37829714280630810]
  phase_lower := by decide +kernel
  phase_upper := by decide +kernel
  accepted := by decide +kernel

def leaf0071 : Leaf 80 window where
  rectangle := ⟨(81/400),(43/200),(2099/3200),(8401/12800)⟩
  data := momentData0001
  roots := ![583194057065718319425,310671295418235474423,-22171366575546884020,-651042332194218433,99777408265435531772,3878188985628465061,37829714280630810]
  phase_lower := by decide +kernel
  phase_upper := by decide +kernel
  accepted := by decide +kernel

def leaf0072 : Leaf 80 window where
  rectangle := ⟨(19/100),(81/400),(8401/12800),(4203/6400)⟩
  data := momentData0001
  roots := ![-514087531973781131117,310824748730440436723,-22977967842197850147,-674680458063379232,99777407978750700092,3878188985624568507,37829714280630810]
  phase_lower := by decide +kernel
  phase_upper := by decide +kernel
  accepted := by decide +kernel

def leaf0073 : Leaf 80 window where
  rectangle := ⟨(81/400),(43/200),(8401/12800),(4203/6400)⟩
  data := momentData0001
  roots := ![595013870205370152739,320764584470263736366,-22980354264141402463,-674680485296155819,99777408265435531772,3878188985628465061,37829714280630810]
  phase_lower := by decide +kernel
  phase_upper := by decide +kernel
  accepted := by decide +kernel

def leaf0074 : Leaf 80 window where
  rectangle := ⟨(19/100),(81/400),(4193/6400),(8391/12800)⟩
  data := momentData0001
  roots := ![-536849876816059062145,280407630791349188561,-20549794899033205785,-603725647408310888,99777407978750700092,3878188985624568507,37829714280630810]
  phase_lower := by decide +kernel
  phase_upper := by decide +kernel
  accepted := by decide +kernel

def leaf0075 : Leaf 80 window where
  rectangle := ⟨(81/400),(43/200),(4193/6400),(8391/12800)⟩
  data := momentData0001
  roots := ![559762113445091133655,290572935896000184960,-20552196379748544525,-603725719836291718,99777408265435531772,3878188985628465061,37829714280630810]
  phase_lower := by decide +kernel
  phase_upper := by decide +kernel
  accepted := by decide +kernel

def leaf0076 : Leaf 80 window where
  rectangle := ⟨(19/100),(81/400),(8391/12800),(2099/3200)⟩
  data := momentData0001
  roots := ![-529305789577155245281,290517242995940120907,-21359582905909472788,-627390629681613090,99777407978750700092,3878188985624568507,37829714280630810]
  phase_lower := by decide +kernel
  phase_upper := by decide +kernel
  accepted := by decide +kernel

def leaf0077 : Leaf 80 window where
  rectangle := ⟨(81/400),(43/200),(8391/12800),(2099/3200)⟩
  data := momentData0001
  roots := ![571443440660013601353,300607391865454879658,-21361979376644077836,-627390687039419961,99777408265435531772,3878188985628465061,37829714280630810]
  phase_lower := by decide +kernel
  phase_upper := by decide +kernel
  accepted := by decide +kernel

def leaf0078 : Leaf 80 window where
  rectangle := ⟨(19/100),(81/400),(1047/1600),(8381/12800)⟩
  data := momentData0001
  roots := ![-551807677015781019861,260276999215502119199,-18929046414095412696,-556356398805577183,99777407978750700092,3878188985624568507,37829714280630810]
  phase_lower := by decide +kernel
  phase_upper := by decide +kernel
  accepted := by decide +kernel

def leaf0079 : Leaf 80 window where
  rectangle := ⟨(81/400),(43/200),(1047/1600),(8381/12800)⟩
  data := momentData0001
  roots := ![536607696341837049015,270592614990564890090,-18931457885762631266,-556356501388662565,99777408265435531772,3878188985628465061,37829714280630810]
  phase_lower := by decide +kernel
  phase_upper := by decide +kernel
  accepted := by decide +kernel

def leaf0080 : Leaf 80 window where
  rectangle := ⟨(19/100),(81/400),(8381/12800),(4193/6400)⟩
  data := momentData0001
  roots := ![-544350525369534556524,270327528767463238214,-19739614825043300126,-580047513503504671,99777407978750700092,3878188985624568507,37829714280630810]
  phase_lower := by decide +kernel
  phase_upper := by decide +kernel
  accepted := by decide +kernel

def leaf0081 : Leaf 80 window where
  rectangle := ⟨(81/400),(43/200),(8381/12800),(4193/6400)⟩
  data := momentData0001
  roots := ![548150167863236867072,280567989583456175846,-19742021306081511533,-580047601006615819,99777408265435531772,3878188985628465061,37829714280630810]
  phase_lower := by decide +kernel
  phase_upper := by decide +kernel
  accepted := by decide +kernel

def leaf0082 : Leaf 80 window where
  rectangle := ⟨(19/100),(81/400),(4183/6400),(8371/12800)⟩
  data := momentData0001
  roots := ![-566591256744439495213,240264906637863214756,-17306759546396294787,-508935912461704711,99777407978750700092,3878188985624568507,37829714280630810]
  phase_lower := by decide +kernel
  phase_upper := by decide +kernel
  accepted := by decide +kernel

def leaf0083 : Leaf 80 window where
  rectangle := ⟨(81/400),(43/200),(4183/6400),(8371/12800)⟩
  data := momentData0001
  roots := ![513731545113338574903,250730829158393053412,-17309180970095894898,-508936045218819336,99777408265435531772,3878188985628465061,37829714280630810]
  phase_lower := by decide +kernel
  phase_upper := by decide +kernel
  accepted := by decide +kernel

def leaf0084 : Leaf 80 window where
  rectangle := ⟨(19/100),(81/400),(8371/12800),(1047/1600)⟩
  data := momentData0001
  roots := ![-559221273541964744132,250256104415881841551,-18118093405236284769,-532652474568629682,99777407978750700092,3878188985624568507,37829714280630810]
  phase_lower := by decide +kernel
  phase_upper := by decide +kernel
  accepted := by decide +kernel

def leaf0085 : Leaf 80 window where
  rectangle := ⟨(81/400),(43/200),(8371/12800),(1047/1600)⟩
  data := momentData0001
  roots := ![525134791293026912786,260646874168875453683,-18120509857802636795,-532652592236420531,99777408265435531772,3878188985628465061,37829714280630810]
  phase_lower := by decide +kernel
  phase_upper := by decide +kernel
  accepted := by decide +kernel

def leaf0086 : Leaf 80 window where
  rectangle := ⟨(19/100),(81/400),(2089/3200),(8361/12800)⟩
  data := momentData0001
  roots := ![-581200150410940841462,220371851165783915403,-15682964314868024165,-461465563384084304,99777407978750700092,3878188985624568507,37829714280630810]
  phase_lower := by decide +kernel
  phase_upper := by decide +kernel
  accepted := by decide +kernel

def leaf0087 : Leaf 80 window where
  rectangle := ⟨(81/400),(43/200),(2089/3200),(8361/12800)⟩
  data := momentData0001
  roots := ![491134398867322016768,230988074671238206564,-15685395651392401949,-461465726333248519,99777408265435531772,3878188985628465061,37829714280630810]
  phase_lower := by decide +kernel
  phase_upper := by decide +kernel
  accepted := by decide +kernel

def leaf0088 : Leaf 80 window where
  rectangle := ⟨(19/100),(81/400),(8361/12800),(4183/6400)⟩
  data := momentData0001
  roots := ![-573917568428967484874,230303468139199619877,-16495048594381908206,-485206884568001546,99777407978750700092,3878188985624568507,37829714280630810]
  phase_lower := by decide +kernel
  phase_upper := by decide +kernel
  accepted := by decide +kernel

def leaf0089 : Leaf 80 window where
  rectangle := ⟨(81/400),(43/200),(8361/12800),(4183/6400)⟩
  data := momentData0001
  roots := ![502398050183348140508,240844541987227046352,-16497474979412856169,-485207032418945094,99777408265435531772,3878188985628465061,37829714280630810]
  phase_lower := by decide +kernel
  phase_upper := by decide +kernel
  accepted := by decide +kernel

def leaf0090 : Leaf 80 window where
  rectangle := ⟨(19/100),(43/200),(4173/6400),(8351/12800)⟩
  data := momentData0001
  roots := ![691161673169401861718,224970753837479637814,-14057492437078964292,-413944432905067346,99777408382373185115,3878188985631426442,37829714280630810]
  phase_lower := by decide +kernel
  phase_upper := by decide +kernel
  accepted := by decide +kernel

def leaf0091 : Leaf 80 window where
  rectangle := ⟨(19/100),(43/200),(8351/12800),(2089/3200)⟩
  data := momentData0001
  roots := ![702551254560897507619,234833315490245879383,-14870312000606024607,-437709818784588447,99777408382373185115,3878188985631426442,37829714280630810]
  phase_lower := by decide +kernel
  phase_upper := by decide +kernel
  accepted := by decide +kernel

def leaf0092 : Leaf 80 window where
  rectangle := ⟨(19/100),(43/200),(521/800),(8341/12800)⟩
  data := momentData0001
  roots := ![668591877901843274681,205335529180373915612,-12430771181975809152,-366378515357782533,99777408382373185115,3878188985631426442,37829714280630810]
  phase_lower := by decide +kernel
  phase_upper := by decide +kernel
  accepted := by decide +kernel

def leaf0093 : Leaf 80 window where
  rectangle := ⟨(19/100),(43/200),(8341/12800),(4173/6400)⟩
  data := momentData0001
  roots := ![679841850177046461121,215138137700945366733,-13244310897178604438,-390167273715480331,99777408382373185115,3878188985631426442,37829714280630810]
  phase_lower := by decide +kernel
  phase_upper := by decide +kernel
  accepted := by decide +kernel

def leaf0094 : Leaf 80 window where
  rectangle := ⟨(19/100),(43/200),(4163/6400),(8331/12800)⟩
  data := momentData0001
  roots := ![646301854688687688789,185820583317929509697,-10802632474081120682,-318766899751511891,99777408382373185115,3878188985631426442,37829714280630810]
  phase_lower := by decide +kernel
  phase_upper := by decide +kernel
  accepted := by decide +kernel

def leaf0095 : Leaf 80 window where
  rectangle := ⟨(19/100),(43/200),(8331/12800),(521/800)⟩
  data := momentData0001
  roots := ![657411848644624852704,195562990361944979238,-11616877101370048486,-342578332383223685,99777408382373185115,3878188985631426442,37829714280630810]
  phase_lower := by decide +kernel
  phase_upper := by decide +kernel
  accepted := by decide +kernel

end Erdos513.Certificates.ArithmeticA9Part0Data
