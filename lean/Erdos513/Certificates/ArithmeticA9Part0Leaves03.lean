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

def leaf0096 : Leaf 80 window where
  rectangle := ⟨(19/100),(43/200),(2079/3200),(8321/12800)⟩
  data := momentData0001
  roots := ![624292341724017452945,166426412770527499618,-9173106898384196189,-271110987392684307,99777408382373185115,3878188985631426442,37829714280630810]
  phase_lower := by decide +kernel
  phase_upper := by decide +kernel
  accepted := by decide +kernel

def leaf0097 : Leaf 80 window where
  rectangle := ⟨(19/100),(43/200),(8321/12800),(4163/6400)⟩
  data := momentData0001
  roots := ![635261988299434789655,176108370106331265703,-9988041127640769473,-294944392829969965,99777408382373185115,3878188985631426442,37829714280630810]
  phase_lower := by decide +kernel
  phase_upper := by decide +kernel
  accepted := by decide +kernel

def leaf0098 : Leaf 80 window where
  rectangle := ⟨(19/100),(43/200),(4153/6400),(8311/12800)⟩
  data := momentData0001
  roots := ![602564076909881234621,147153513824517968134,-7542225180728810888,-223412186095886408,99777408382373185115,3878188985631426442,37829714280630810]
  phase_lower := by decide +kernel
  phase_upper := by decide +kernel
  accepted := by decide +kernel

def leaf0099 : Leaf 80 window where
  rectangle := ⟨(19/100),(43/200),(8311/12800),(2079/3200)⟩
  data := momentData0001
  roots := ![613393007190976252998,156774773338908782584,-8357833631441466403,-247266859619646332,99777408382373185115,3878188985631426442,37829714280630810]
  phase_lower := by decide +kernel
  phase_upper := by decide +kernel
  accepted := by decide +kernel

def leaf0100 : Leaf 80 window where
  rectangle := ⟨(19/100),(43/200),(1037/1600),(8301/12800)⟩
  data := momentData0001
  roots := ![581117797844792892824,128002382520680627524,-5910018187536535579,-175671910156268210,99777408382373185115,3878188985631426442,37829714280630810]
  phase_lower := by decide +kernel
  phase_upper := by decide +kernel
  accepted := by decide +kernel

def leaf0101 : Leaf 80 window where
  rectangle := ⟨(19/100),(43/200),(8301/12800),(4153/6400)⟩
  data := momentData0001
  roots := ![591805643070971314864,137562696224688294715,-6726285408939820619,-199547143810600319,99777408382373185115,3878188985631426442,37829714280630810]
  phase_lower := by decide +kernel
  phase_upper := by decide +kernel
  accepted := by decide +kernel

def leaf0102 : Leaf 80 window where
  rectangle := ⟨(19/100),(43/200),(2069/3200),(4143/6400)⟩
  data := momentData0001
  roots := ![590180938091942912819,116371573207247578640,-2019348535464355050,-64523689248835016,99777408382373185115,3878188985631426442,37829714280630810]
  phase_lower := by decide +kernel
  phase_upper := by decide +kernel
  accepted := by decide +kernel

def leaf0103 : Leaf 80 window where
  rectangle := ⟨(19/100),(43/200),(4143/6400),(1037/1600)⟩
  data := momentData0001
  roots := ![611065842326283248578,135273638308584703098,-3655524206682245201,-112395519653469331,99777408382373185115,3878188985631426442,37829714280630810]
  phase_lower := by decide +kernel
  phase_upper := by decide +kernel
  accepted := by decide +kernel

def leaf0104 : Leaf 80 window where
  rectangle := ⟨(19/100),(43/200),(129/200),(4133/6400)⟩
  data := momentData0001
  roots := ![549263889614152053708,78937257757697403517,23706816338462923604,4188448451478467474,99777408382373185115,3878188985631426442,37829714280630810]
  phase_lower := by decide +kernel
  phase_upper := by decide +kernel
  accepted := by decide +kernel

def leaf0105 : Leaf 80 window where
  rectangle := ⟨(19/100),(43/200),(4133/6400),(2069/3200)⟩
  data := momentData0001
  roots := ![569580041907450152386,97592614844325250642,-381936681732626376,-16614417761674494,99777408382373185115,3878188985631426442,37829714280630810]
  phase_lower := by decide +kernel
  phase_upper := by decide +kernel
  accepted := by decide +kernel

def leaf0106 : Leaf 80 window where
  rectangle := ⟨(19/100),(43/200),(2059/3200),(4123/6400)⟩
  data := momentData0001
  roots := ![509488758250634934817,81078422122026334306,85596443304399963162,17021188544500043729,99777408382373185115,3878188985631426442,37829714280630810]
  phase_lower := by decide +kernel
  phase_upper := by decide +kernel
  accepted := by decide +kernel

def leaf0107 : Leaf 80 window where
  rectangle := ⟨(19/100),(43/200),(4123/6400),(129/200)⟩
  data := momentData0001
  roots := ![529233216692575545279,67268070328270977666,54640863014431528725,10602605852924145675,99777408382373185115,3878188985631426442,37829714280630810]
  phase_lower := by decide +kernel
  phase_upper := by decide +kernel
  accepted := by decide +kernel

def leaf0108 : Leaf 80 window where
  rectangle := ⟨(19/100),(43/200),(4113/6400),(8231/12800)⟩
  data := momentData0001
  roots := ![441062454702184773154,82662614987166860797,104697181825901258979,21329511187177186611,99777408382373185115,3878188985631426442,37829714280630810]
  phase_lower := by decide +kernel
  phase_upper := by decide +kernel
  accepted := by decide +kernel

def leaf0109 : Leaf 80 window where
  rectangle := ⟨(19/100),(43/200),(8231/12800),(2059/3200)⟩
  data := momentData0001
  roots := ![448641273170285788648,73354025966731371158,89219872976242883119,18121209398599989247,99777408382373185115,3878188985631426442,37829714280630810]
  phase_lower := by decide +kernel
  phase_upper := by decide +kernel
  accepted := by decide +kernel

def leaf0110 : Leaf 80 window where
  rectangle := ⟨(19/100),(43/200),(1027/1600),(8221/12800)⟩
  data := momentData0001
  roots := ![453358402010579142639,101393040534781146016,135666909822274357165,27749091170082573288,99777408382373185115,3878188985631426442,37829714280630810]
  phase_lower := by decide +kernel
  phase_upper := by decide +kernel
  accepted := by decide +kernel

def leaf0111 : Leaf 80 window where
  rectangle := ⟨(19/100),(43/200),(8221/12800),(4113/6400)⟩
  data := momentData0001
  roots := ![443769414042602180910,92008949400511068585,120179552659860652403,24538813297798137225,99777408382373185115,3878188985631426442,37829714280630810]
  phase_lower := by decide +kernel
  phase_upper := by decide +kernel
  accepted := by decide +kernel

def leaf0112 : Leaf 80 window where
  rectangle := ⟨(19/100),(43/200),(4103/6400),(8211/12800)⟩
  data := momentData0001
  roots := ![472956883188453165773,120274537610498903494,166656279698058729711,34172475699479682968,99777408382373185115,3878188985631426442,37829714280630810]
  phase_lower := by decide +kernel
  phase_upper := by decide +kernel
  accepted := by decide +kernel

def leaf0113 : Leaf 80 window where
  rectangle := ⟨(19/100),(43/200),(8211/12800),(1027/1600)⟩
  data := momentData0001
  roots := ![463118139683686111664,110814899584531607189,151159177495050846124,30960320191894772889,99777408382373185115,3878188985631426442,37829714280630810]
  phase_lower := by decide +kernel
  phase_upper := by decide +kernel
  accepted := by decide +kernel

def leaf0114 : Leaf 80 window where
  rectangle := ⟨(19/100),(81/400),(2049/3200),(8201/12800)⟩
  data := momentData0001
  roots := ![-744022692964865365670,89180941993917467358,197660969776057207541,40599171893820821250,99777407978750700092,3878188985624568507,37829714280630810]
  phase_lower := by decide +kernel
  phase_upper := by decide +kernel
  accepted := by decide +kernel

def leaf0115 : Leaf 80 window where
  rectangle := ⟨(81/400),(43/200),(2049/3200),(8201/12800)⟩
  data := momentData0001
  roots := ![330763371114549022411,134736849876748123504,197612216481085206076,40599085303698132138,99777408265435531772,3878188985628465061,37829714280630810]
  phase_lower := by decide +kernel
  phase_upper := by decide +kernel
  accepted := by decide +kernel

def leaf0116 : Leaf 80 window where
  rectangle := ⟨(19/100),(43/200),(8201/12800),(4103/6400)⟩
  data := momentData0001
  roots := ![482874701271653084225,129771965539245967698,182158140289333805049,37385532977600076478,99777408382373185115,3878188985631426442,37829714280630810]
  phase_lower := by decide +kernel
  phase_upper := by decide +kernel
  accepted := by decide +kernel

def leaf0117 : Leaf 80 window where
  rectangle := ⟨(19/100),(81/400),(4093/6400),(8191/12800)⟩
  data := momentData0001
  roots := ![-731502105323763209092,108340393146226136320,228687797980318206669,47029573035344695617,99777407978750700092,3878188985624568507,37829714280630810]
  phase_lower := by decide +kernel
  phase_upper := by decide +kernel
  accepted := by decide +kernel

def leaf0118 : Leaf 80 window where
  rectangle := ⟨(81/400),(43/200),(4093/6400),(8191/12800)⟩
  data := momentData0001
  roots := ![351414707191081942390,153974135532000749392,228638871089079769944,47029482387042972013,99777408265435531772,3878188985628465061,37829714280630810]
  phase_lower := by decide +kernel
  phase_upper := by decide +kernel
  accepted := by decide +kernel

def leaf0119 : Leaf 80 window where
  rectangle := ⟨(19/100),(81/400),(8191/12800),(2049/3200)⟩
  data := momentData0001
  roots := ![-737787348254326272651,98741689442559012366,213172119372084059421,43813958804710449662,99777407978750700092,3878188985624568507,37829714280630810]
  phase_lower := by decide +kernel
  phase_upper := by decide +kernel
  accepted := by decide +kernel

def leaf0120 : Leaf 80 window where
  rectangle := ⟨(81/400),(43/200),(8191/12800),(2049/3200)⟩
  data := momentData0001
  roots := ![341049262354290031025,144336570764210144059,213123279174635343622,43813870185524867439,99777408265435531772,3878188985628465061,37829714280630810]
  phase_lower := by decide +kernel
  phase_upper := by decide +kernel
  accepted := by decide +kernel

def leaf0121 : Leaf 80 window where
  rectangle := ⟨(19/100),(43/200),(511/800),(4093/6400)⟩
  data := momentData0003
  roots := ![195322520556535268181,43488867868920216777,58454356417307459988,6955295641692687382,38889585180440153366,1937383336248066891,16895302536173820]
  phase_lower := by decide +kernel
  phase_upper := by decide +kernel
  accepted := by decide +kernel

def leaf0122 : Leaf 80 window where
  rectangle := ⟨(19/100),(43/200),(2039/3200),(511/800)⟩
  data := momentData0003
  roots := ![178759531541934303907,61884499187075815987,185832594436447019595,22748144503021122078,38889585180440153366,1937383336248066891,16895302536173820]
  phase_lower := by decide +kernel
  phase_upper := by decide +kernel
  accepted := by decide +kernel

def leaf0123 : Leaf 80 window where
  rectangle := ⟨(19/100),(43/200),(1017/1600),(2039/3200)⟩
  data := momentData0003
  roots := ![-11170180208916544751,76937153053684421404,278191068985494465487,34530091696921348831,38889585180440153366,1937383336248066891,16895302536173820]
  phase_lower := by decide +kernel
  phase_upper := by decide +kernel
  accepted := by decide +kernel

def leaf0124 : Leaf 80 window where
  rectangle := ⟨(19/100),(81/400),(2029/3200),(1017/1600)⟩
  data := momentData0002
  roots := ![-67329199205082675670,-6009106496296022152,698024189537077288,3045882735333572,21715436829135725021,700449933019374163,6346110422635942]
  phase_lower := by decide +kernel
  phase_upper := by decide +kernel
  accepted := by decide +kernel

def leaf0125 : Leaf 80 window where
  rectangle := ⟨(81/400),(167/800),(2029/3200),(1017/1600)⟩
  data := momentData0002
  roots := ![134559667766754688007,-1404971273165910542,375257905532704551,3135398488347528,21715436576414600373,700449932922722221,6346110422635942]
  phase_lower := by decide +kernel
  phase_upper := by decide +kernel
  accepted := by decide +kernel

def leaf0126 : Leaf 80 window where
  rectangle := ⟨(167/800),(339/1600),(2029/3200),(1017/1600)⟩
  data := momentData0002
  roots := ![257884856518556040395,4231390367125120422,189491483716182804,3183337848561330,21715436417247809379,700449932858862903,6346110422635942]
  phase_lower := by decide +kernel
  phase_upper := by decide +kernel
  accepted := by decide +kernel

def leaf0127 : Leaf 80 window where
  rectangle := ⟨(339/1600),(43/200),(2029/3200),(1017/1600)⟩
  data := momentData0002
  roots := ![418252142222699117703,16230119678207653790,92519832073429485,3248908830690072,21715436328285210921,700449932821755461,6346110422635942]
  phase_lower := by decide +kernel
  phase_upper := by decide +kernel
  accepted := by decide +kernel

end Erdos513.Certificates.ArithmeticA9Part0Data
