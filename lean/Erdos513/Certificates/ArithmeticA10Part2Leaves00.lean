import Erdos513.Certificates.ArithmeticA10Part2Moments

/- Original A10 rows, Howe--Huffman--Kohlmeyer--Kruer, Hexagon 2611.00583v1.
AI-assisted certificate generation. Every proof field is kernel checked;
the external arithmetic only proposes witnesses. -/
set_option maxHeartbeats 0
set_option maxRecDepth 300000
set_option Elab.async false

namespace Erdos513.Certificates.ArithmeticA10Part2Data
open ArithmeticWindowCertificate ArithmeticRows EndpointInterval
open ArithmeticGroupedMoments

def leaf0000 : Leaf 80 window where
  rectangle := ⟨(2439/8000),(31/100),(87/125),(7/10)⟩
  data := momentData0001
  roots := ![1737951977349849662088,44607138627336716625,12517899993737607881,7163836368981222,582153378830203,4407264502041466171,82810283773878786,1588104389512817]
  phase_lower := by decide +kernel
  phase_upper := by decide +kernel
  accepted := by decide +kernel

def leaf0001 : Leaf 80 window where
  rectangle := ⟨(1199/4000),(2439/8000),(87/125),(349/500)⟩
  data := momentData0001
  roots := ![1319730500529158834021,21352828927681858194,8168322617217182178,6605502474891141,569088940526953,4407264502267217530,82810283773878786,1588104389512817]
  phase_lower := by decide +kernel
  phase_upper := by decide +kernel
  accepted := by decide +kernel

def leaf0002 : Leaf 80 window where
  rectangle := ⟨(1199/4000),(2439/8000),(349/500),(7/10)⟩
  data := momentData0001
  roots := ![1275431748785698000442,15451418241621471285,7230558385186862340,6601959408402669,569057878628944,4407264502267217530,82810283773878786,1588104389512817]
  phase_lower := by decide +kernel
  phase_upper := by decide +kernel
  accepted := by decide +kernel

def leaf0003 : Leaf 80 window where
  rectangle := ⟨(951/3200),(1199/4000),(87/125),(7/10)⟩
  data := momentData0001
  roots := ![1054263203300798567010,80735451570781635728,12300603047655911213,6243747635741249,582332477938998,4407264502371726968,82810283773878786,1588104389512817]
  phase_lower := by decide +kernel
  phase_upper := by decide +kernel
  accepted := by decide +kernel

def leaf0004 : Leaf 80 window where
  rectangle := ⟨(2357/8000),(951/3200),(87/125),(349/500)⟩
  data := momentData0001
  roots := ![758595927392798795735,43273874119226769467,8003566411859884407,6153375695087358,569146932229749,4407264502471024649,82810283773878786,1588104389512817]
  phase_lower := by decide +kernel
  phase_upper := by decide +kernel
  accepted := by decide +kernel

def leaf0005 : Leaf 80 window where
  rectangle := ⟨(2357/8000),(951/3200),(349/500),(7/10)⟩
  data := momentData0001
  roots := ![720674013177268891575,41330947126775941789,7438562575316791446,6153203690069968,569115457027959,4407264502471024649,82810283773878786,1588104389512817]
  phase_lower := by decide +kernel
  phase_upper := by decide +kernel
  accepted := by decide +kernel

def leaf0006 : Leaf 80 window where
  rectangle := ⟨(9387/32000),(2357/8000),(87/125),(7/10)⟩
  data := momentData0001
  roots := ![723048238045903721731,99078176450408305238,12201054419669297510,6155432358446033,582423316871482,4407264502518753369,82810283773878786,1588104389512817]
  phase_lower := by decide +kernel
  phase_upper := by decide +kernel
  accepted := by decide +kernel

def leaf0007 : Leaf 80 window where
  rectangle := ⟨(18733/64000),(9387/32000),(87/125),(7/10)⟩
  data := momentData0001
  roots := ![614504830838879052914,102101203955573729518,12172412550741536426,6131315795480417,582416273006335,4407264502542069123,82810283773878786,1588104389512817]
  phase_lower := by decide +kernel
  phase_upper := by decide +kernel
  accepted := by decide +kernel

def leaf0008 : Leaf 80 window where
  rectangle := ⟨(4673/16000),(18733/64000),(87/125),(349/500)⟩
  data := momentData0001
  roots := ![403845101888696695181,53940526287926966667,7907837397252453751,6084322384796645,569148277327919,4407264502565110574,82810283773878786,1588104389512817]
  phase_lower := by decide +kernel
  phase_upper := by decide +kernel
  accepted := by decide +kernel

def leaf0009 : Leaf 80 window where
  rectangle := ⟨(4673/16000),(18733/64000),(349/500),(7/10)⟩
  data := momentData0001
  roots := ![369410941755386663000,53915158582616027821,7538114165662690314,6084834956841584,569116587494990,4407264502565110574,82810283773878786,1588104389512817]
  phase_lower := by decide +kernel
  phase_upper := by decide +kernel
  accepted := by decide +kernel

def leaf0010 : Leaf 80 window where
  rectangle := ⟨(18651/64000),(4673/16000),(87/125),(349/500)⟩
  data := momentData0001
  roots := ![376654672497434111518,56587986280165457616,7898562161294111724,6118402671299490,569173787134638,4407264502588014873,82810283773878786,1588104389512817]
  phase_lower := by decide +kernel
  phase_upper := by decide +kernel
  accepted := by decide +kernel

def leaf0011 : Leaf 80 window where
  rectangle := ⟨(18651/64000),(4673/16000),(349/500),(7/10)⟩
  data := momentData0001
  roots := ![342820644806878581206,57045645646083184423,7562995018383584957,6118967290316727,569142068402904,4407264502588014873,82810283773878786,1588104389512817]
  phase_lower := by decide +kernel
  phase_upper := by decide +kernel
  accepted := by decide +kernel

def leaf0012 : Leaf 80 window where
  rectangle := ⟨(1861/6400),(18651/64000),(349/500),(7/10)⟩
  data := momentData0001
  roots := ![316288349682036424386,60162399351058515770,7587712318806175419,6155818564592653,569167277035856,4407264502610507718,82810283773878786,1588104389512817]
  phase_lower := by decide +kernel
  phase_upper := by decide +kernel
  accepted := by decide +kernel

def leaf0013 : Leaf 80 window where
  rectangle := ⟨(1861/6400),(18651/64000),(87/125),(349/500)⟩
  data := momentData0001
  roots := ![349523561036490455452,59223832015375130631,7889347625351016397,6155203932160401,569199024347782,4407264502610507718,82810283773878786,1588104389512817]
  phase_lower := by decide +kernel
  phase_upper := by decide +kernel
  accepted := by decide +kernel

def leaf0014 : Leaf 80 window where
  rectangle := ⟨(18569/64000),(1861/6400),(349/500),(7/10)⟩
  data := momentData0001
  roots := ![297046855316156235735,63265449887739437457,7612266785237720982,6195258823019839,569192215617528,4407264502632726260,82810283773878786,1588104389512817]
  phase_lower := by decide +kernel
  phase_upper := by decide +kernel
  accepted := by decide +kernel

def leaf0015 : Leaf 80 window where
  rectangle := ⟨(18569/64000),(1861/6400),(87/125),(349/500)⟩
  data := momentData0001
  roots := ![322451767505865726987,61848089025143099994,7880193524019803991,6194596206207242,569223991193896,4407264502632726260,82810283773878786,1588104389512817]
  phase_lower := by decide +kernel
  phase_upper := by decide +kernel
  accepted := by decide +kernel

def leaf0016 : Leaf 80 window where
  rectangle := ⟨(579/2000),(18569/64000),(349/500),(7/10)⟩
  data := momentData0001
  roots := ![291837713055540578623,66354827446323365079,7636659134404635393,6237159500911333,569216886360633,4407264502654670499,82810283773878786,1588104389512817]
  phase_lower := by decide +kernel
  phase_upper := by decide +kernel
  accepted := by decide +kernel

def leaf0017 : Leaf 80 window where
  rectangle := ⟨(579/2000),(18569/64000),(87/125),(349/500)⟩
  data := momentData0001
  roots := ![295439291905559926121,64460782841056479995,7871099592478599218,6236450915647393,569248689888535,4407264502654670499,82810283773878786,1588104389512817]
  phase_lower := by decide +kernel
  phase_upper := by decide +kernel
  accepted := by decide +kernel

def leaf0018 : Leaf 80 window where
  rectangle := ⟨(18487/64000),(579/2000),(349/500),(7/10)⟩
  data := momentData0001
  roots := ![286639743985972603663,69430562217007714232,7660890081452486872,6282016589880602,569241291466901,4407264502676203284,82810283773878786,1588104389512817]
  phase_lower := by decide +kernel
  phase_upper := by decide +kernel
  accepted := by decide +kernel

def leaf0019 : Leaf 80 window where
  rectangle := ⟨(18487/64000),(579/2000),(87/125),(349/500)⟩
  data := momentData0001
  roots := ![268486134235573052856,67061938994702384919,7862065566487015281,6284730424097363,569273122636249,4407264502676203284,82810283773878786,1588104389512817]
  phase_lower := by decide +kernel
  phase_upper := by decide +kernel
  accepted := by decide +kernel

def leaf0020 : Leaf 80 window where
  rectangle := ⟨(9223/32000),(18487/64000),(349/500),(7/10)⟩
  data := momentData0001
  roots := ![281452948107452310855,72492684389989900510,7684960339945998103,6333595767319286,569265433127042,4407264502697461765,82810283773878786,1588104389512817]
  phase_lower := by decide +kernel
  phase_upper := by decide +kernel
  accepted := by decide +kernel

def leaf0021 : Leaf 80 window where
  rectangle := ⟨(9223/32000),(18487/64000),(87/125),(349/500)⟩
  data := momentData0001
  roots := ![250627610486580814119,69651583017667929057,7853091182386153872,6336270714292645,569297291630549,4407264502697461765,82810283773878786,1588104389512817]
  phase_lower := by decide +kernel
  phase_upper := by decide +kernel
  accepted := by decide +kernel

def leaf0022 : Leaf 80 window where
  rectangle := ⟨(3681/12800),(9223/32000),(349/500),(7/10)⟩
  data := momentData0001
  roots := ![276277325419979700199,75541224155467339509,7708870621869046243,6387064039576899,569289313520729,4407264502718583095,82810283773878786,1588104389512817]
  phase_lower := by decide +kernel
  phase_upper := by decide +kernel
  accepted := by decide +kernel

def leaf0023 : Leaf 80 window where
  rectangle := ⟨(3681/12800),(9223/32000),(87/125),(349/500)⟩
  data := momentData0001
  roots := ![244843832472352456124,72229740441540226690,7844176177098605175,6389700077360421,569321199053892,4407264502718583095,82810283773878786,1588104389512817]
  phase_lower := by decide +kernel
  phase_upper := by decide +kernel
  accepted := by decide +kernel

def leaf0024 : Leaf 80 window where
  rectangle := ⟨(4591/16000),(3681/12800),(349/500),(7/10)⟩
  data := momentData0001
  roots := ![271112875923554771693,78576211703637446825,7732621637624662913,6442304849841708,569312934816574,4407264502739292971,82810283773878786,1588104389512817]
  phase_lower := by decide +kernel
  phase_upper := by decide +kernel
  accepted := by decide +kernel

def leaf0025 : Leaf 80 window where
  rectangle := ⟨(4591/16000),(3681/12800),(87/125),(349/500)⟩
  data := momentData0001
  roots := ![239072579356229436404,74796436797906392110,7835320288128447868,6444902037031725,569344847077650,4407264502739292971,82810283773878786,1588104389512817]
  phase_lower := by decide +kernel
  phase_upper := by decide +kernel
  accepted := by decide +kernel

def leaf0026 : Leaf 80 window where
  rectangle := ⟨(18323/64000),(4591/16000),(349/500),(7/10)⟩
  data := momentData0001
  roots := ![265959599618177525340,81597677224697638052,7756214096035034206,6499205347721715,569336299172110,4407264502759865695,82810283773878786,1588104389512817]
  phase_lower := by decide +kernel
  phase_upper := by decide +kernel
  accepted := by decide +kernel

def leaf0027 : Leaf 80 window where
  rectangle := ⟨(18323/64000),(4591/16000),(87/125),(349/500)⟩
  data := momentData0001
  roots := ![233313851138211754959,77351697618353539602,7826523253561249115,6501763816443881,569368237862100,4407264502759865695,82810283773878786,1588104389512817]
  phase_lower := by decide +kernel
  phase_upper := by decide +kernel
  accepted := by decide +kernel

def leaf0028 : Leaf 80 window where
  rectangle := ⟨(9141/32000),(18323/64000),(349/500),(7/10)⟩
  data := momentData0001
  roots := ![260817496503847961139,84605650908845328784,7779648704341500683,6557656511327204,569359408733770,4407264502780026965,82810283773878786,1588104389512817]
  phase_lower := by decide +kernel
  phase_upper := by decide +kernel
  accepted := by decide +kernel

def leaf0029 : Leaf 80 window where
  rectangle := ⟨(9141/32000),(18323/64000),(87/125),(349/500)⟩
  data := momentData0001
  roots := ![227567647818299411787,79895548434468783452,7817784812064064576,6560176460403934,569391373556394,4407264502780026965,82810283773878786,1588104389512817]
  phase_lower := by decide +kernel
  phase_upper := by decide +kernel
  accepted := by decide +kernel

def leaf0030 : Leaf 80 window where
  rectangle := ⟨(18241/64000),(9141/32000),(349/500),(7/10)⟩
  data := momentData0001
  roots := ![255686566580566079090,87600162946277934617,7802926168204557369,6617553230340359,569382265636866,4407264502799913931,82810283773878786,1588104389512817]
  phase_lower := by decide +kernel
  phase_upper := by decide +kernel
  accepted := by decide +kernel

def leaf0031 : Leaf 80 window where
  rectangle := ⟨(18241/64000),(9141/32000),(87/125),(349/500)⟩
  data := momentData0001
  roots := ![221833969396492406892,82428014777839237948,7809104702885438397,6620034918696994,569414256298548,4407264502799913931,82810283773878786,1588104389512817]
  phase_lower := by decide +kernel
  phase_upper := by decide +kernel
  accepted := by decide +kernel

end Erdos513.Certificates.ArithmeticA10Part2Data
