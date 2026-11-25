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

def leaf0256 : Leaf 80 window where
  rectangle := ⟨(11407/51200),(5713/25600),(101/160),(79/125)⟩
  data := momentData0001
  roots := ![-364965590155860272300,-13164169399345699222,909837167831889662,293631884778741547621,8313518112324599731,71333674465700431,204142329892053]
  phase_lower := by decide +kernel
  phase_upper := by decide +kernel
  accepted := by decide +kernel

def leaf0257 : Leaf 80 window where
  rectangle := ⟨(11407/51200),(5713/25600),(1261/2000),(101/160)⟩
  data := momentData0001
  roots := ![-361123457516735270463,-13105858027221844735,908800399942952956,293626882691341935196,8313518112324599731,71333674465700431,204142329892053]
  phase_lower := by decide +kernel
  phase_upper := by decide +kernel
  accepted := by decide +kernel

def leaf0258 : Leaf 80 window where
  rectangle := ⟨(2847/12800),(11407/51200),(101/160),(79/125)⟩
  data := momentData0001
  roots := ![-371947945848964140833,-13393869689163422131,924289302964836002,293631873254155193709,8313518125565242390,71333674465700431,204142329892053]
  phase_lower := by decide +kernel
  phase_upper := by decide +kernel
  accepted := by decide +kernel

def leaf0259 : Leaf 80 window where
  rectangle := ⟨(2847/12800),(11407/51200),(1261/2000),(101/160)⟩
  data := momentData0001
  roots := ![-368086658652280111460,-13334541786236926139,923234747558963490,293626871166685134248,8313518125565242390,71333674465700431,204142329892053]
  phase_lower := by decide +kernel
  phase_upper := by decide +kernel
  accepted := by decide +kernel

def leaf0260 : Leaf 80 window where
  rectangle := ⟨(2847/12800),(5713/25600),(629/1000),(1261/2000)⟩
  data := momentData0001
  roots := ![-337378808313589031792,-12965412397799048043,928546460158129814,295395801763952393896,8313518125565242390,71333674474174169,204142329892053]
  phase_lower := by decide +kernel
  phase_upper := by decide +kernel
  accepted := by decide +kernel

def leaf0261 : Leaf 80 window where
  rectangle := ⟨(2847/12800),(1433/6400),(313/500),(251/400)⟩
  data := momentData0001
  roots := ![-298646227252892115689,-12281519605501757206,927816985327388668,295353246949921569476,8313518125565242390,71333674474174169,204142329892053]
  phase_lower := by decide +kernel
  phase_upper := by decide +kernel
  accepted := by decide +kernel

def leaf0262 : Leaf 80 window where
  rectangle := ⟨(2847/12800),(1433/6400),(251/400),(629/1000)⟩
  data := momentData0001
  roots := ![-306807534124870945709,-12395872978441827684,929887391111746462,295374935038150161067,8313518125565242390,71333674474174169,204142329892053]
  phase_lower := by decide +kernel
  phase_upper := by decide +kernel
  accepted := by decide +kernel

def leaf0263 : Leaf 80 window where
  rectangle := ⟨(11369/51200),(2847/12800),(101/160),(79/125)⟩
  data := momentData0001
  roots := ![-378918693101877751073,-13622806057472499564,938669268775102504,293631861806096002034,8313518138695804455,71333674465700431,204142329892053]
  phase_lower := by decide +kernel
  phase_upper := by decide +kernel
  accepted := by decide +kernel

def leaf0264 : Leaf 80 window where
  rectangle := ⟨(11369/51200),(2847/12800),(1261/2000),(101/160)⟩
  data := momentData0001
  roots := ![-375038283246676111369,-13562465004424691709,937597014385088994,293626859718556083509,8313518138695804455,71333674465700431,204142329892053]
  phase_lower := by decide +kernel
  phase_upper := by decide +kernel
  accepted := by decide +kernel

def leaf0265 : Leaf 80 window where
  rectangle := ⟨(227/1024),(11369/51200),(101/160),(79/125)⟩
  data := momentData0001
  roots := ![-385877831914601103021,-13850979776688898937,952977305923764484,293631850434182211462,8313518151717158426,71333674474174169,204142329892053]
  phase_lower := by decide +kernel
  phase_upper := by decide +kernel
  accepted := by decide +kernel

def leaf0266 : Leaf 80 window where
  rectangle := ⟨(227/1024),(11369/51200),(1261/2000),(101/160)⟩
  data := momentData0001
  roots := ![-381978331299923270192,-13789628948570166356,951887440788151431,293626848346573018310,8313518151717158426,71333674474174169,204142329892053]
  phase_lower := by decide +kernel
  phase_upper := by decide +kernel
  accepted := by decide +kernel

def leaf0267 : Leaf 80 window where
  rectangle := ⟨(227/1024),(2847/12800),(629/1000),(1261/2000)⟩
  data := momentData0001
  roots := ![-351246173139777191314,-13417152570420831682,957293722317854022,295395778550696356896,8313518151717158426,71333674474174169,204142329892053]
  phase_lower := by decide +kernel
  phase_upper := by decide +kernel
  accepted := by decide +kernel

def leaf0268 : Leaf 80 window where
  rectangle := ⟨(11331/51200),(227/1024),(101/160),(79/125)⟩
  data := momentData0001
  roots := ![-392825362287134196676,-14078392119228587665,967213654669963798,293631839138033332631,8313518164629885973,71333674465700431,204142329892053]
  phase_lower := by decide +kernel
  phase_upper := by decide +kernel
  accepted := by decide +kernel

def leaf0269 : Leaf 80 window where
  rectangle := ⟨(11331/51200),(227/1024),(1261/2000),(101/160)⟩
  data := momentData0001
  roots := ![-388906802812021587926,-14016034885458374989,966106266733529118,293626837050355445769,8313518164629885973,71333674465700431,204142329892053]
  phase_lower := by decide +kernel
  phase_upper := by decide +kernel
  accepted := by decide +kernel

def leaf0270 : Leaf 80 window where
  rectangle := ⟨(707/3200),(11331/51200),(101/160),(79/125)⟩
  data := momentData0001
  roots := ![-399761284219477032039,-14305044357507533163,981378554870908854,293631827917270145840,8313518177434932305,71333674474174169,204142329892053]
  phase_lower := by decide +kernel
  phase_upper := by decide +kernel
  accepted := by decide +kernel

def leaf0271 : Leaf 80 window where
  rectangle := ⟨(707/3200),(11331/51200),(1261/2000),(101/160)⟩
  data := momentData0001
  roots := ![-395823697782971064575,-14241684081874342518,980253731785156731,293626825829524142675,8313518177434932305,71333674474174169,204142329892053]
  phase_lower := by decide +kernel
  phase_upper := by decide +kernel
  accepted := by decide +kernel

def leaf0272 : Leaf 80 window where
  rectangle := ⟨(707/3200),(227/1024),(629/1000),(1261/2000)⟩
  data := momentData0001
  roots := ![-365067438149446943849,-13865888030282600942,985753581201220705,295395755645209935453,8313518177434932305,71333674474174169,204142329892053]
  phase_lower := by decide +kernel
  phase_upper := by decide +kernel
  accepted := by decide +kernel

def leaf0273 : Leaf 80 window where
  rectangle := ⟨(227/1024),(2847/12800),(313/500),(629/1000)⟩
  data := momentData0001
  roots := ![-311776647586295357816,-13125476844935118067,964831462982902864,298917817546909229704,8313518151717158426,71333674474174169,204142329892053]
  phase_lower := by decide +kernel
  phase_upper := by decide +kernel
  accepted := by decide +kernel

def leaf0274 : Leaf 80 window where
  rectangle := ⟨(707/3200),(227/1024),(313/500),(629/1000)⟩
  data := momentData0001
  roots := ![-325473737661061006493,-13564463853392830874,993509345840889587,298917794167795406385,8313518177434932305,71333674474174169,204142329892053]
  phase_lower := by decide +kernel
  phase_upper := by decide +kernel
  accepted := by decide +kernel

def leaf0275 : Leaf 80 window where
  rectangle := ⟨(2847/12800),(1433/6400),(623/1000),(313/500)⟩
  data := momentData0001
  roots := ![-258676288738728229669,-12006861386440651832,935090017153973593,298909348433459508412,8313518125565242390,71333674474174169,204142329892053]
  phase_lower := by decide +kernel
  phase_upper := by decide +kernel
  accepted := by decide +kernel

def leaf0276 : Leaf 80 window where
  rectangle := ⟨(2847/12800),(1433/6400),(31/50),(623/1000)⟩
  data := momentData0001
  roots := ![-241057675297999908769,-11773463536935219082,930581357477103972,299112343332787975792,8313518125565242390,71333674474174169,204142329892053]
  phase_lower := by decide +kernel
  phase_upper := by decide +kernel
  accepted := by decide +kernel

def leaf0277 : Leaf 80 window where
  rectangle := ⟨(707/3200),(2847/12800),(623/1000),(313/500)⟩
  data := momentData0001
  roots := ![-285954075040250357339,-12876968139808977624,992353202351657872,298909302173847860338,8313518177434932305,71333674482647908,204142329892053]
  phase_lower := by decide +kernel
  phase_upper := by decide +kernel
  accepted := by decide +kernel

def leaf0278 : Leaf 80 window where
  rectangle := ⟨(707/3200),(2847/12800),(31/50),(623/1000)⟩
  data := momentData0001
  roots := ![-268021141928025039273,-12626667854739301160,987512957493424138,299112297007712085391,8313518177434932305,71333674482647908,204142329892053]
  phase_lower := by decide +kernel
  phase_upper := by decide +kernel
  accepted := by decide +kernel

def leaf0279 : Leaf 80 window where
  rectangle := ⟨(11293/51200),(707/3200),(101/160),(79/125)⟩
  data := momentData0001
  roots := ![-406685597711629609108,-14530937763941702845,995472245981874593,293631816771514698912,8313518190132733673,71333674474174169,204142329892053]
  phase_lower := by decide +kernel
  phase_upper := by decide +kernel
  accepted := by decide +kernel

def leaf0280 : Leaf 80 window where
  rectangle := ⟨(11293/51200),(707/3200),(1261/2000),(101/160)⟩
  data := momentData0001
  roots := ![-402729016212771700135,-14466577804603093851,994330075105525300,293626814683701153364,8313518190132733673,71333674474174169,204142329892053]
  phase_lower := by decide +kernel
  phase_upper := by decide +kernel
  accepted := by decide +kernel

def leaf0281 : Leaf 80 window where
  rectangle := ⟨(5637/25600),(11293/51200),(101/160),(79/125)⟩
  data := momentData0001
  roots := ![-413598302763591927886,-14756073610947064128,1009494967056202512,293631805700390305087,8313518202724307996,71333674482647908,204142329892053]
  phase_lower := by decide +kernel
  phase_upper := by decide +kernel
  accepted := by decide +kernel

def leaf0282 : Leaf 80 window where
  rectangle := ⟨(5637/25600),(11293/51200),(1261/2000),(101/160)⟩
  data := momentData0001
  roots := ![-409622758101423494609,-14690717320429653899,1008335535455682216,293626803612509787590,8313518202724307996,71333674482647908,204142329892053]
  phase_lower := by decide +kernel
  phase_upper := by decide +kernel
  accepted := by decide +kernel

def leaf0283 : Leaf 80 window where
  rectangle := ⟨(5637/25600),(707/3200),(629/1000),(1261/2000)⟩
  data := momentData0001
  roots := ![-378842603342598289395,-14311628803565749660,1013927958779104972,295395733044422529194,8313518202724307996,71333674482647908,204142329892053]
  phase_lower := by decide +kernel
  phase_upper := by decide +kernel
  accepted := by decide +kernel

def leaf0284 : Leaf 80 window where
  rectangle := ⟨(2251/10240),(5637/25600),(101/160),(79/125)⟩
  data := momentData0001
  roots := ![-420499399375363988370,-14980453170939584426,1023446956745300643,293631794703521540888,8313518215210164234,71333674474174169,204142329892053]
  phase_lower := by decide +kernel
  phase_upper := by decide +kernel
  accepted := by decide +kernel

def leaf0285 : Leaf 80 window where
  rectangle := ⟨(2251/10240),(5637/25600),(1261/2000),(101/160)⟩
  data := momentData0001
  roots := ![-416504923448926447995,-14914103896139047571,1022270351195231222,293626792615574618411,8313518215210164234,71333674474174169,204142329892053]
  phase_lower := by decide +kernel
  phase_upper := by decide +kernel
  accepted := by decide +kernel

def leaf0286 : Leaf 80 window where
  rectangle := ⟨(2809/12800),(2251/10240),(101/160),(79/125)⟩
  data := momentData0001
  roots := ![-427388887546945790562,-15204077716335231154,1037328453298643569,293631783780534244003,8313518227591102179,71333674482647908,204142329892053]
  phase_lower := by decide +kernel
  phase_upper := by decide +kernel
  accepted := by decide +kernel

def leaf0287 : Leaf 80 window where
  rectangle := ⟨(2809/12800),(2251/10240),(1261/2000),(101/160)⟩
  data := momentData0001
  roots := ![-423375512255280560295,-15136738798516299775,1036134760282332417,293626781692521480065,8313518227591102179,71333674482647908,204142329892053]
  phase_lower := by decide +kernel
  phase_upper := by decide +kernel
  accepted := by decide +kernel

end Erdos513.Certificates.ArithmeticA9Part1Data
