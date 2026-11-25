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

def leaf0032 : Leaf 80 window where
  rectangle := ⟨(767/2560),(1927/6400),(7/10),(141/200)⟩
  data := momentData0001
  roots := ![876843784160005905420,59411974359360450295,474730613396209387,11934627462407881386,17222229836080127366,173024788816422257,2674546157705694]
  phase_lower := by decide +kernel
  phase_upper := by decide +kernel
  accepted := by decide +kernel

def leaf0033 : Leaf 80 window where
  rectangle := ⟨(477/1600),(767/2560),(141/200),(71/100)⟩
  data := momentData0001
  roots := ![1052150739354116173907,68438687090782006303,548760581133273614,11927623345839152128,17222229596937720851,173024788935201416,2674546157705694]
  phase_lower := by decide +kernel
  phase_upper := by decide +kernel
  accepted := by decide +kernel

def leaf0034 : Leaf 80 window where
  rectangle := ⟨(477/1600),(767/2560),(7/10),(141/200)⟩
  data := momentData0001
  roots := ![923555045385439462395,67289723687025315189,548427021140238015,11934718610575886802,17222229596937720851,173024788935201416,2674546157705694]
  phase_lower := by decide +kernel
  phase_upper := by decide +kernel
  accepted := by decide +kernel

def leaf0035 : Leaf 80 window where
  rectangle := ⟨(1889/6400),(477/1600),(71/100),(18/25)⟩
  data := momentData0001
  roots := ![1981943768491555497250,97283169268663058799,718692111704354407,12413378926880022239,17222229363646505658,173024789155292211,2674546157705694]
  phase_lower := by decide +kernel
  phase_upper := by decide +kernel
  accepted := by decide +kernel

def leaf0036 : Leaf 80 window where
  rectangle := ⟨(3797/12800),(477/1600),(141/200),(71/100)⟩
  data := momentData0001
  roots := ![1102524450414075454962,76251525259151583221,621318889213393842,11927713324434608258,17222229363646505658,173024789046993566,2674546157705694]
  phase_lower := by decide +kernel
  phase_upper := by decide +kernel
  accepted := by decide +kernel

def leaf0037 : Leaf 80 window where
  rectangle := ⟨(3797/12800),(477/1600),(7/10),(141/200)⟩
  data := momentData0001
  roots := ![970031032305195573986,75097303889464243937,621031124918836145,11934807957158159900,17222229363646505658,173024789046993566,2674546157705694]
  phase_lower := by decide +kernel
  phase_upper := by decide +kernel
  accepted := by decide +kernel

def leaf0038 : Leaf 80 window where
  rectangle := ⟨(1889/6400),(3797/12800),(141/200),(71/100)⟩
  data := momentData0001
  roots := ![1152643478869642459475,83991307665412028869,692796417963621988,11927801516144662937,17222229136091396232,173024789155292211,2674546157705694]
  phase_lower := by decide +kernel
  phase_upper := by decide +kernel
  accepted := by decide +kernel

def leaf0039 : Leaf 80 window where
  rectangle := ⟨(303/1024),(3797/12800),(7/10),(141/200)⟩
  data := momentData0001
  roots := ![927214153109512174921,78778210975806252515,654477731194294161,11934766886289466868,17222229136091396232,173024789102889641,2674546157705694]
  phase_lower := by decide +kernel
  phase_upper := by decide +kernel
  accepted := by decide +kernel

def leaf0040 : Leaf 80 window where
  rectangle := ⟨(1889/6400),(303/1024),(7/10),(141/200)⟩
  data := momentData0001
  roots := ![950469940826839587047,82637095519658767112,690123377369227003,11934811300017223458,17222229024429397344,173024789155292211,2674546157705694]
  phase_lower := by decide +kernel
  phase_upper := by decide +kernel
  accepted := by decide +kernel

def leaf0041 : Leaf 80 window where
  rectangle := ⟨(3759/12800),(1889/6400),(71/100),(143/200)⟩
  data := momentData0001
  roots := ![1352241839348269699508,94118870141338316712,763332644806028220,11920224684812348145,17222228914158991703,173024789260097351,2674546157705694]
  phase_lower := by decide +kernel
  phase_upper := by decide +kernel
  accepted := by decide +kernel

def leaf0042 : Leaf 80 window where
  rectangle := ⟨(3759/12800),(1889/6400),(143/200),(18/25)⟩
  data := momentData0001
  roots := ![1511311237166094063446,97762626671102510807,763392137780458238,11912028059354326831,17222228914158991703,173024789260097351,2674546157705694]
  phase_lower := by decide +kernel
  phase_upper := by decide +kernel
  accepted := by decide +kernel

def leaf0043 : Leaf 80 window where
  rectangle := ⟨(187/640),(3759/12800),(143/200),(18/25)⟩
  data := momentData0001
  roots := ![1568517921656062179210,105032132346075160959,832651278463291415,11912113901722805240,17222228697737575884,173024789361408987,2674546157705694]
  phase_lower := by decide +kernel
  phase_upper := by decide +kernel
  accepted := by decide +kernel

def leaf0044 : Leaf 80 window where
  rectangle := ⟨(187/640),(3759/12800),(71/100),(143/200)⟩
  data := momentData0001
  roots := ![1405663842469427670082,101597236601336812774,832636357667164895,11920309962930212667,17222228697737575884,173024789361408987,2674546157705694]
  phase_lower := by decide +kernel
  phase_upper := by decide +kernel
  accepted := by decide +kernel

def leaf0045 : Leaf 80 window where
  rectangle := ⟨(3759/12800),(1889/6400),(141/200),(71/100)⟩
  data := momentData0001
  roots := ![1202507824720817187450,91657098035149553880,763203737205895557,11927887947350107632,17222228914158991703,173024789260097351,2674546157705694]
  phase_lower := by decide +kernel
  phase_upper := by decide +kernel
  accepted := by decide +kernel

def leaf0046 : Leaf 80 window where
  rectangle := ⟨(7537/25600),(1889/6400),(281/400),(141/200)⟩
  data := momentData0001
  roots := ![763962267647653511988,82178363692600602497,714656565768653633,11676683956049020049,17222228914158991703,173024789207694781,2674546157705694]
  phase_lower := by decide +kernel
  phase_upper := by decide +kernel
  accepted := by decide +kernel

def leaf0047 : Leaf 80 window where
  rectangle := ⟨(7537/25600),(1889/6400),(7/10),(281/400)⟩
  data := momentData0001
  roots := ![695524818271622294341,81940187127072391087,714597739613001187,11678374985785271239,17222228914158991703,173024789207694781,2674546157705694]
  phase_lower := by decide +kernel
  phase_upper := by decide +kernel
  accepted := by decide +kernel

def leaf0048 : Leaf 80 window where
  rectangle := ⟨(3759/12800),(7537/25600),(281/400),(141/200)⟩
  data := momentData0001
  roots := ![788085833392693055775,86039218427763683736,749230863071686252,11676726044333308049,17222228805266315690,173024789260097351,2674546157705694]
  phase_lower := by decide +kernel
  phase_upper := by decide +kernel
  accepted := by decide +kernel

def leaf0049 : Leaf 80 window where
  rectangle := ⟨(3759/12800),(7537/25600),(7/10),(281/400)⟩
  data := momentData0001
  roots := ![718685761313329482916,85781101294516054304,749177383852800508,11678416996341838021,17222228805266315690,173024789260097351,2674546157705694]
  phase_lower := by decide +kernel
  phase_upper := by decide +kernel
  accepted := by decide +kernel

def leaf0050 : Leaf 80 window where
  rectangle := ⟨(187/640),(3759/12800),(141/200),(71/100)⟩
  data := momentData0001
  roots := ![1252117487967599638884,99248389327333529883,832551445757819899,11927972644187171466,17222228697737575884,173024789361408987,2674546157705694]
  phase_lower := by decide +kernel
  phase_upper := by decide +kernel
  accepted := by decide +kernel

def leaf0051 : Leaf 80 window where
  rectangle := ⟨(7499/25600),(3759/12800),(281/400),(141/200)⟩
  data := momentData0001
  roots := ![812148096400031607275,89880816023936266810,783543974720486256,11676767710163728397,17222228697737575884,173024789312499921,2674546157705694]
  phase_lower := by decide +kernel
  phase_upper := by decide +kernel
  accepted := by decide +kernel

def leaf0052 : Leaf 80 window where
  rectangle := ⟨(7499/25600),(3759/12800),(7/10),(281/400)⟩
  data := momentData0001
  roots := ![741787828393462980130,89604547047603424013,783495802437852289,11678458585182564995,17222228697737575884,173024789312499921,2674546157705694]
  phase_lower := by decide +kernel
  phase_upper := by decide +kernel
  accepted := by decide +kernel

def leaf0053 : Leaf 80 window where
  rectangle := ⟨(187/640),(7499/25600),(281/400),(141/200)⟩
  data := momentData0001
  roots := ![836149056669669166488,93703176798795125962,817597218458504840,11676808956684447247,17222228591559049058,173024789361408987,2674546157705694]
  phase_lower := by decide +kernel
  phase_upper := by decide +kernel
  accepted := by decide +kernel

def leaf0054 : Leaf 80 window where
  rectangle := ⟨(187/640),(7499/25600),(7/10),(281/400)⟩
  data := momentData0001
  roots := ![764831019512022785980,93410313736233786299,817554313635993865,11678499755446373184,17222228591559049058,173024789361408987,2674546157705694]
  phase_lower := by decide +kernel
  phase_upper := by decide +kernel
  accepted := by decide +kernel

def leaf0055 : Leaf 80 window where
  rectangle := ⟨(3721/12800),(187/640),(143/200),(18/25)⟩
  data := momentData0001
  roots := ![1625431523399064428964,112272388393362315748,900862948969083448,11912198014214328689,17222228486717152374,173024789466214127,2674546157705694]
  phase_lower := by decide +kernel
  phase_upper := by decide +kernel
  accepted := by decide +kernel

def leaf0056 : Leaf 80 window where
  rectangle := ⟨(3721/12800),(187/640),(71/100),(143/200)⟩
  data := momentData0001
  roots := ![1458811892668022132687,109017529050282095899,900891806826074935,11920393521674836076,17222228486717152374,173024789466214127,2674546157705694]
  phase_lower := by decide +kernel
  phase_upper := by decide +kernel
  accepted := by decide +kernel

def leaf0057 : Leaf 80 window where
  rectangle := ⟨(1851/6400),(3721/12800),(143/200),(18/25)⟩
  data := momentData0001
  roots := ![1682052042395100812711,119474541100641496979,968037636612269736,11912280422776638518,17222228280989339260,173024789560538753,2674546157705694]
  phase_lower := by decide +kernel
  phase_upper := by decide +kernel
  accepted := by decide +kernel

def leaf0058 : Leaf 80 window where
  rectangle := ⟨(1851/6400),(3721/12800),(71/100),(143/200)⟩
  data := momentData0001
  roots := ![1511685989944053087322,116376310573763445062,968109524153213449,11920475386847752380,17222228280989339260,173024789560538753,2674546157705694]
  phase_lower := by decide +kernel
  phase_upper := by decide +kernel
  accepted := by decide +kernel

def leaf0059 : Leaf 80 window where
  rectangle := ⟨(3721/12800),(187/640),(141/200),(283/400)⟩
  data := momentData0001
  roots := ![1023454068190930974260,102111731727020680015,887583533105369058,11675200307582247460,17222228486717152374,173024789466214127,2674546157705694]
  phase_lower := by decide +kernel
  phase_upper := by decide +kernel
  accepted := by decide +kernel

def leaf0060 : Leaf 80 window where
  rectangle := ⟨(3721/12800),(187/640),(283/400),(71/100)⟩
  data := momentData0001
  roots := ![1100982978619812044370,103020230591061171589,887727721162473093,11673358055829247795,17222228486717152374,173024789466214127,2674546157705694]
  phase_lower := by decide +kernel
  phase_upper := by decide +kernel
  accepted := by decide +kernel

def leaf0061 : Leaf 80 window where
  rectangle := ⟨(7461/25600),(187/640),(281/400),(141/200)⟩
  data := momentData0001
  roots := ![860088714201605733414,97506325852395848379,851391908871630000,11676849787024993389,17222228486717152374,173024789417305062,2674546157705694]
  phase_lower := by decide +kernel
  phase_upper := by decide +kernel
  accepted := by decide +kernel

def leaf0062 : Leaf 80 window where
  rectangle := ⟨(7461/25600),(187/640),(7/10),(561/800)⟩
  data := momentData0001
  roots := ![648664959025420702965,94989537025058967949,844816954391832890,11549850059063578656,17222228486717152374,173024789417305062,2674546157705694]
  phase_lower := by decide +kernel
  phase_upper := by decide +kernel
  accepted := by decide +kernel

def leaf0063 : Leaf 80 window where
  rectangle := ⟨(7461/25600),(187/640),(561/800),(281/400)⟩
  data := momentData0001
  roots := ![684502150737902081149,95072361328521778166,844862927026111374,11549437813781839567,17222228486717152374,173024789417305062,2674546157705694]
  phase_lower := by decide +kernel
  phase_upper := by decide +kernel
  accepted := by decide +kernel

end Erdos513.Certificates.ArithmeticA9Part2Data
