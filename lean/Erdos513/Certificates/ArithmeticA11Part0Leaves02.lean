import Erdos513.Certificates.ArithmeticA11Part0Moments

/- Original A11 rows, Howe--Huffman--Kohlmeyer--Kruer, Hexagon 2611.00583v1.
AI-assisted certificate generation. Every proof field is kernel checked;
the external arithmetic only proposes witnesses. -/
set_option maxHeartbeats 0
set_option maxRecDepth 300000
set_option Elab.async false

namespace Erdos513.Certificates.ArithmeticA11Part0Data
open ArithmeticWindowCertificate ArithmeticRows EndpointInterval
open ArithmeticGroupedMoments

def leaf0064 : Leaf 80 window where
  rectangle := ⟨(77/250),(1233/4000),(42339/64000),(21201/32000)⟩
  data := momentData0000
  roots := ![72625856303948707790,16657124752325831637,2064433433055533108,-19777437921030,151045932438019,2063177007439515822,75202249177579158,567973056124520]
  phase_lower := by decide +kernel
  phase_upper := by decide +kernel
  accepted := by decide +kernel

def leaf0065 : Leaf 80 window where
  rectangle := ⟨(77/250),(1233/4000),(10569/16000),(42339/64000)⟩
  data := momentData0000
  roots := ![79553949427482693373,19315083688121533164,2549241674720824173,-19321697709443,151043946144547,2063177007439515822,75202249177579158,567973056124520]
  phase_lower := by decide +kernel
  phase_upper := by decide +kernel
  accepted := by decide +kernel

def leaf0066 : Leaf 80 window where
  rectangle := ⟨(1233/4000),(617/2000),(42213/64000),(10569/16000)⟩
  data := momentData0000
  roots := ![90540972162011298025,21075597195128633165,3055369982213204803,-18015715661915,151117730964868,2063177007417835542,75202249177579158,567973056124520]
  phase_lower := by decide +kernel
  phase_upper := by decide +kernel
  accepted := by decide +kernel

def leaf0067 : Leaf 80 window where
  rectangle := ⟨(1233/4000),(617/2000),(843/1280),(42213/64000)⟩
  data := momentData0000
  roots := ![97958285298462592630,23813520142183403517,3549943495764401300,-17566093434719,151115345901108,2063177007417835542,75202249177579158,567973056124520]
  phase_lower := by decide +kernel
  phase_upper := by decide +kernel
  accepted := by decide +kernel

def leaf0068 : Leaf 80 window where
  rectangle := ⟨(77/250),(1233/4000),(42213/64000),(10569/16000)⟩
  data := momentData0000
  roots := ![86684642628202336369,22013878426996220193,3038887189920732131,-18864615648825,151041759543600,2063177007439515822,75202249177579158,567973056124520]
  phase_lower := by decide +kernel
  phase_upper := by decide +kernel
  accepted := by decide +kernel

def leaf0069 : Leaf 80 window where
  rectangle := ⟨(77/250),(1233/4000),(843/1280),(42213/64000)⟩
  data := momentData0000
  roots := ![94018417535189735125,24753568485524586750,3533367343095847382,-18406210551401,151039371364485,2063177007439515822,75202249177579158,567973056124520]
  phase_lower := by decide +kernel
  phase_upper := by decide +kernel
  accepted := by decide +kernel

def leaf0070 : Leaf 80 window where
  rectangle := ⟨(1233/4000),(617/2000),(42087/64000),(843/1280)⟩
  data := momentData0000
  roots := ![105579206274050638887,26592411557831562067,4049348395355495720,-17115215244171,151112757928569,2063177007417835542,75202249177579158,567973056124520]
  phase_lower := by decide +kernel
  phase_upper := by decide +kernel
  accepted := by decide +kernel

def leaf0071 : Leaf 80 window where
  rectangle := ⟨(1233/4000),(617/2000),(5253/8000),(42087/64000)⟩
  data := momentData0000
  roots := ![113404213839240088342,29412329485578354069,4553581644095424807,-16663099912811,151109965823402,2063177007417835542,75202249177579158,567973056124520]
  phase_lower := by decide +kernel
  phase_upper := by decide +kernel
  accepted := by decide +kernel

def leaf0072 : Leaf 80 window where
  rectangle := ⟨(77/250),(1233/4000),(42087/64000),(843/1280)⟩
  data := momentData0000
  roots := ![101555754690727088892,27534212610537095587,4032679300610655116,-17946501387021,151036780360203,2063177007439515822,75202249177579158,567973056124520]
  phase_lower := by decide +kernel
  phase_upper := by decide +kernel
  accepted := by decide +kernel

def leaf0073 : Leaf 80 window where
  rectangle := ⟨(77/250),(1233/4000),(5253/8000),(42087/64000)⟩
  data := momentData0000
  roots := ![109297133534052558831,30355868772818535963,4536820029722052935,-17485507282879,151033985307915,2063177007439515822,75202249177579158,567973056124520]
  phase_lower := by decide +kernel
  phase_upper := by decide +kernel
  accepted := by decide +kernel

def leaf0074 : Leaf 80 window where
  rectangle := ⟨(1233/4000),(617/2000),(41961/64000),(5253/8000)⟩
  data := momentData0000
  roots := ![121433785621596866539,32273331186522845268,5062640004956299160,-16209766416187,151106968386377,2063177007417835542,75202249177579158,567973056124520]
  phase_lower := by decide +kernel
  phase_upper := by decide +kernel
  accepted := by decide +kernel

def leaf0075 : Leaf 80 window where
  rectangle := ⟨(1233/4000),(617/2000),(20949/32000),(41961/64000)⟩
  data := momentData0000
  roots := ![129668398109404999285,35175473133034878987,5576520039750664565,-15755233882544,151103764443356,2063177007417835542,75202249177579158,567973056124520]
  phase_lower := by decide +kernel
  phase_upper := by decide +kernel
  accepted := by decide +kernel

def leaf0076 : Leaf 80 window where
  rectangle := ⟨(77/250),(1233/4000),(41961/64000),(5253/8000)⟩
  data := momentData0000
  roots := ![117243032385048191918,33218594160796999592,5045786297552093396,-17023247523207,151030985009399,2063177007439515822,75202249177579158,567973056124520]
  phase_lower := by decide +kernel
  phase_upper := by decide +kernel
  accepted := by decide +kernel

def leaf0077 : Leaf 80 window where
  rectangle := ⟨(77/250),(1233/4000),(20949/32000),(41961/64000)⟩
  data := momentData0000
  roots := ![125393928427860065714,36122445174223538067,5559574670065059105,-16559741548963,151027778291511,2063177007439515822,75202249177579158,567973056124520]
  phase_lower := by decide +kernel
  phase_upper := by decide +kernel
  accepted := by decide +kernel

def leaf0078 : Leaf 80 window where
  rectangle := ⟨(1233/4000),(617/2000),(8367/12800),(20949/32000)⟩
  data := momentData0000
  roots := ![138108526635215908641,38118811002422964875,6095218108113205620,-15299521592486,151100352845747,2063177007417835542,75202249177579158,567973056124520]
  phase_lower := by decide +kernel
  phase_upper := by decide +kernel
  accepted := by decide +kernel

def leaf0079 : Leaf 80 window where
  rectangle := ⟨(1233/4000),(617/2000),(10443/16000),(8367/12800)⟩
  data := momentData0000
  roots := ![146754645359330346832,41103399670593368537,6618730366487000601,-14842648978633,151096732470961,2063177007417835542,75202249177579158,567973056124520]
  phase_lower := by decide +kernel
  phase_upper := by decide +kernel
  accepted := by decide +kernel

def leaf0080 : Leaf 80 window where
  rectangle := ⟨(77/250),(1233/4000),(8367/12800),(20949/32000)⟩
  data := momentData0000
  roots := ![133750297694450816746,39067477417842767999,6078181511048978669,-16095008957501,151024364006649,2063177007439515822,75202249177579158,567973056124520]
  phase_lower := by decide +kernel
  phase_upper := by decide +kernel
  accepted := by decide +kernel

def leaf0081 : Leaf 80 window where
  rectangle := ⟨(77/250),(1233/4000),(10443/16000),(8367/12800)⟩
  data := momentData0000
  roots := ![142312615048084719901,42053745695054693103,6601602981101692448,-15629069502227,151020741033206,2063177007439515822,75202249177579158,567973056124520]
  phase_lower := by decide +kernel
  phase_upper := by decide +kernel
  accepted := by decide +kernel

def leaf0082 : Leaf 80 window where
  rectangle := ⟨(1233/4000),(617/2000),(41709/64000),(10443/16000)⟩
  data := momentData0000
  roots := ![155607227253213141014,44129293205700674231,7147052767114437126,-14384635625255,151092902222874,2063177007417835542,75202249177579158,567973056124520]
  phase_lower := by decide +kernel
  phase_upper := by decide +kernel
  accepted := by decide +kernel

def leaf0083 : Leaf 80 window where
  rectangle := ⟨(1233/4000),(617/2000),(20823/32000),(41709/64000)⟩
  data := momentData0000
  roots := ![164666744082840926633,47196544861790095765,7680181057032898855,-13925501267897,151088861032290,2063177007417835542,75202249177579158,567973056124520]
  phase_lower := by decide +kernel
  phase_upper := by decide +kernel
  accepted := by decide +kernel

def leaf0084 : Leaf 80 window where
  rectangle := ⟨(77/250),(1233/4000),(41709/64000),(10443/16000)⟩
  data := momentData0000
  roots := ![151081354166745491050,45081304001568015372,7129835036621577670,-15161943092241,151016908276037,2063177007439515822,75202249177579158,567973056124520]
  phase_lower := by decide +kernel
  phase_upper := by decide +kernel
  accepted := by decide +kernel

def leaf0085 : Leaf 80 window where
  rectangle := ⟨(77/250),(1233/4000),(20823/32000),(41709/64000)⟩
  data := momentData0000
  roots := ![160056987526486989898,48150205519045210435,7662873428803043156,-14693649791963,151012864666908,2063177007439515822,75202249177579158,567973056124520]
  phase_lower := by decide +kernel
  phase_upper := by decide +kernel
  accepted := by decide +kernel

def leaf0086 : Leaf 80 window where
  rectangle := ⟨(1233/4000),(617/2000),(41583/64000),(20823/32000)⟩
  data := momentData0000
  roots := ![173933666391983051980,50305207072431813695,8218110777075334059,-13465265792990,151084607857382,2063177007417835542,75202249177579158,567973056124520]
  phase_lower := by decide +kernel
  phase_upper := by decide +kernel
  accepted := by decide +kernel

def leaf0087 : Leaf 80 window where
  rectangle := ⟨(1233/4000),(617/2000),(519/800),(41583/64000)⟩
  data := momentData0000
  roots := ![183408463485415841320,53455331444347619912,8760837260875817523,-13003949237446,151080141684165,2063177007417835542,75202249177579158,567973056124520]
  phase_lower := by decide +kernel
  phase_upper := by decide +kernel
  accepted := by decide +kernel

def leaf0088 : Leaf 80 window where
  rectangle := ⟨(77/250),(1233/4000),(41583/64000),(20823/32000)⟩
  data := momentData0000
  roots := ![169239986384717004845,51260502608739645215,8200713702636904471,-14224209820747,151008609164958,2063177007439515822,75202249177579158,567973056124520]
  phase_lower := by decide +kernel
  phase_upper := by decide +kernel
  accepted := by decide +kernel

def leaf0089 : Leaf 80 window where
  rectangle := ⟨(77/250),(1233/4000),(519/800),(41583/64000)⟩
  data := momentData0000
  roots := ![178630820763414306610,54412246805125018925,8743351195915750990,-13753643552476,151004140757146,2063177007439515822,75202249177579158,567973056124520]
  phase_lower := by decide +kernel
  phase_upper := by decide +kernel
  accepted := by decide +kernel

def leaf0090 : Leaf 80 window where
  rectangle := ⟨(1233/4000),(617/2000),(41457/64000),(519/800)⟩
  data := momentData0000
  roots := ![193091603412070408973,56646968751030153688,9308355633880217887,-12541571788235,151075461526936,2063177007417835542,75202249177579158,567973056124520]
  phase_lower := by decide +kernel
  phase_upper := by decide +kernel
  accepted := by decide +kernel

def leaf0091 : Leaf 80 window where
  rectangle := ⟨(2467/8000),(617/2000),(20697/32000),(82851/128000)⟩
  data := momentData0000
  roots := ![176426858442918287966,55364225266863812970,9543277068685833125,-12540053194815,150215504093017,2063177007406995402,75202249177579158,567973056124520]
  phase_lower := by decide +kernel
  phase_upper := by decide +kernel
  accepted := by decide +kernel

def leaf0092 : Leaf 80 window where
  rectangle := ⟨(2467/8000),(617/2000),(82851/128000),(41457/64000)⟩
  data := momentData0000
  roots := ![171441877932410541478,53742465971777663403,9266396966894630942,-12769898578436,150216777047007,2063177007406995402,75202249177579158,567973056124520]
  phase_lower := by decide +kernel
  phase_upper := by decide +kernel
  accepted := by decide +kernel

def leaf0093 : Leaf 80 window where
  rectangle := ⟨(1233/4000),(2467/8000),(82851/128000),(41457/64000)⟩
  data := momentData0000
  roots := ![168968316747958226447,54224007413811166768,9257538324717172546,-13140136068150,150178995295647,2063177007417835542,75202249177579158,567973056124520]
  phase_lower := by decide +kernel
  phase_upper := by decide +kernel
  accepted := by decide +kernel

def leaf0094 : Leaf 80 window where
  rectangle := ⟨(1233/4000),(2467/8000),(20697/32000),(82851/128000)⟩
  data := momentData0000
  roots := ![173932262191089208418,55846163368902247400,9534396421985869821,-12907951138074,150177722093438,2063177007417835542,75202249177579158,567973056124520]
  phase_lower := by decide +kernel
  phase_upper := by decide +kernel
  accepted := by decide +kernel

def leaf0095 : Leaf 80 window where
  rectangle := ⟨(493/1600),(1233/4000),(41457/64000),(82977/128000)⟩
  data := momentData0000
  roots := ![161605136876967384736,53093007721593861370,8973050683655281378,-13744024059495,150142538352240,2063177007428675682,75202249177579158,567973056124520]
  phase_lower := by decide +kernel
  phase_upper := by decide +kernel
  accepted := by decide +kernel

end Erdos513.Certificates.ArithmeticA11Part0Data
