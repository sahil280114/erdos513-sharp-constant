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

def leaf0000 : Leaf 80 window where
  rectangle := ⟨(19/100),(81/400),(2299/3200),(18/25)⟩
  data := momentData0000
  roots := ![1527203916176787129166,1552317539458249092640,-39096394198593246567,-300007325905737677,55772533335046853242,4477259675747348796,43880963933702902]
  phase_lower := by decide +kernel
  phase_upper := by decide +kernel
  accepted := by decide +kernel

def leaf0001 : Leaf 80 window where
  rectangle := ⟨(81/400),(43/200),(2299/3200),(4603/6400)⟩
  data := momentData0000
  roots := ![2522903443671406822377,1482308223863831924662,-39514009792880656552,-354412855476194781,55772533884781545784,4477259675768004918,43880963933702902]
  phase_lower := by decide +kernel
  phase_upper := by decide +kernel
  accepted := by decide +kernel

def leaf0002 : Leaf 80 window where
  rectangle := ⟨(81/400),(43/200),(4603/6400),(18/25)⟩
  data := momentData0000
  roots := ![2562715724909961068640,1508171784167281829454,-40129646660998940188,-315258011106051166,55772533884781545784,4477259675768004918,43880963933702902]
  phase_lower := by decide +kernel
  phase_upper := by decide +kernel
  accepted := by decide +kernel

def leaf0003 : Leaf 80 window where
  rectangle := ⟨(19/100),(81/400),(1147/1600),(2299/3200)⟩
  data := momentData0000
  roots := ![1443568244702462504849,1500674414895342862291,-37859624796641027815,-378180490504031012,55772533335046853242,4477259675747348796,43880963933702902]
  phase_lower := by decide +kernel
  phase_upper := by decide +kernel
  accepted := by decide +kernel

def leaf0004 : Leaf 80 window where
  rectangle := ⟨(81/400),(43/200),(1147/1600),(4593/6400)⟩
  data := momentData0000
  roots := ![2444055378346124666596,1430863761397403827184,-38279330642994997532,-432778085282740470,55772533884781545784,4477259675768004918,43880963933702902]
  phase_lower := by decide +kernel
  phase_upper := by decide +kernel
  accepted := by decide +kernel

def leaf0005 : Leaf 80 window where
  rectangle := ⟨(81/400),(43/200),(4593/6400),(2299/3200)⟩
  data := momentData0000
  roots := ![2483349729260431397128,1456538719362173941456,-38897234856695077452,-393586564680061219,55772533884781545784,4477259675768004918,43880963933702902]
  phase_lower := by decide +kernel
  phase_upper := by decide +kernel
  accepted := by decide +kernel

def leaf0006 : Leaf 80 window where
  rectangle := ⟨(19/100),(81/400),(2289/3200),(1147/1600)⟩
  data := momentData0000
  roots := ![1360983689621117866690,1449409465479550605969,-36618357565694294318,-456423303587482362,55772533335046853242,4477259675747348796,43880963933702902]
  phase_lower := by decide +kernel
  phase_upper := by decide +kernel
  accepted := by decide +kernel

def leaf0007 : Leaf 80 window where
  rectangle := ⟨(81/400),(43/200),(2289/3200),(4583/6400)⟩
  data := momentData0000
  roots := ![2366247955532443989928,1379799449780773697023,-37040169829697994631,-511210324936910646,55772533884781545784,4477259675768004918,43880963933702902]
  phase_lower := by decide +kernel
  phase_upper := by decide +kernel
  accepted := by decide +kernel

def leaf0008 : Leaf 80 window where
  rectangle := ⟨(81/400),(43/200),(4583/6400),(1147/1600)⟩
  data := momentData0000
  roots := ![2405021187969049491173,1405283841058584708980,-37660305999214782375,-471986359444059719,55772533884781545784,4477259675768004918,43880963933702902]
  phase_lower := by decide +kernel
  phase_upper := by decide +kernel
  accepted := by decide +kernel

def leaf0009 : Leaf 80 window where
  rectangle := ⟨(19/100),(81/400),(571/800),(2289/3200)⟩
  data := momentData0000
  roots := ![1279456784503129901924,1398526623474198292181,-35372663929362816581,-534727280981582673,55772533335046853242,4477259675747348796,43880963933702902]
  phase_lower := by decide +kernel
  phase_upper := by decide +kernel
  accepted := by decide +kernel

def leaf0010 : Leaf 80 window where
  rectangle := ⟨(81/400),(43/200),(571/800),(2289/3200)⟩
  data := momentData0000
  roots := ![2394801215077119421460,1379539967134033703783,-35370440980054691327,-534729943034134439,55772533884781545784,4477259675768004918,43880963933702902]
  phase_lower := by decide +kernel
  phase_upper := by decide +kernel
  accepted := by decide +kernel

def leaf0011 : Leaf 80 window where
  rectangle := ⟨(19/100),(81/400),(1137/1600),(2279/3200)⟩
  data := momentData0000
  roots := ![1119602089070882931188,1297923017457094927216,-32868287699491799169,-691484444202269471,55772533335046853242,4477259675747348796,43880963933702902]
  phase_lower := by decide +kernel
  phase_upper := by decide +kernel
  accepted := by decide +kernel

def leaf0012 : Leaf 80 window where
  rectangle := ⟨(81/400),(43/200),(1137/1600),(2279/3200)⟩
  data := momentData0000
  roots := ![2244463754916135018500,1279431039362418358237,-32866110425820592056,-691486977725553646,55772533884781545784,4477259675768004918,43880963933702902]
  phase_lower := by decide +kernel
  phase_upper := by decide +kernel
  accepted := by decide +kernel

def leaf0013 : Leaf 80 window where
  rectangle := ⟨(19/100),(81/400),(2279/3200),(571/800)⟩
  data := momentData0000
  roots := ![1198994069103199658794,1348029826536381006781,-34122616224016333261,-613083868828538714,55772533335046853242,4477259675747348796,43880963933702902]
  phase_lower := by decide +kernel
  phase_upper := by decide +kernel
  accepted := by decide +kernel

def leaf0014 : Leaf 80 window where
  rectangle := ⟨(81/400),(43/200),(2279/3200),(571/800)⟩
  data := momentData0000
  roots := ![2319103249377915941181,1329289966320525933636,-34120416019239725687,-613086466799943646,55772533884781545784,4477259675768004918,43880963933702902]
  phase_lower := by decide +kernel
  phase_upper := by decide +kernel
  accepted := by decide +kernel

def leaf0015 : Leaf 80 window where
  rectangle := ⟨(19/100),(81/400),(283/400),(2269/3200)⟩
  data := momentData0000
  roots := ![964056545421162203187,1198895158124567502185,-30347085763010246370,-848382724314127186,55772533335046853242,4477259675747348796,43880963933702902]
  phase_lower := by decide +kernel
  phase_upper := by decide +kernel
  accepted := by decide +kernel

def leaf0016 : Leaf 80 window where
  rectangle := ⟨(81/400),(43/200),(283/400),(2269/3200)⟩
  data := momentData0000
  roots := ![2098385741098704778172,1180902177607771246145,-30344954907749502865,-848385127863043084,55772533884781545784,4477259675768004918,43880963933702902]
  phase_lower := by decide +kernel
  phase_upper := by decide +kernel
  accepted := by decide +kernel

def leaf0017 : Leaf 80 window where
  rectangle := ⟨(19/100),(81/400),(2269/3200),(1137/1600)⟩
  data := momentData0000
  roots := ![1041287395657749899329,1248210143897966295116,-31609752519682916192,-769920315743361008,55772533335046853242,4477259675747348796,43880963933702902]
  phase_lower := by decide +kernel
  phase_upper := by decide +kernel
  accepted := by decide +kernel

def leaf0018 : Leaf 80 window where
  rectangle := ⟨(81/400),(43/200),(2269/3200),(1137/1600)⟩
  data := momentData0000
  roots := ![2170889120875343976977,1229967127784404997045,-31607598362816257125,-769922784457227269,55772533884781545784,4477259675768004918,43880963933702902]
  phase_lower := by decide +kernel
  phase_upper := by decide +kernel
  accepted := by decide +kernel

def leaf0019 : Leaf 80 window where
  rectangle := ⟨(19/100),(43/200),(1127/1600),(2259/3200)⟩
  data := momentData0000
  roots := ![2455051994846275907321,1116025527847843678221,-27806865085731372345,-1005350109482911080,55772533884781545784,4477259675768004918,43880963933702902]
  phase_lower := by decide +kernel
  phase_upper := by decide +kernel
  accepted := by decide +kernel

def leaf0020 : Leaf 80 window where
  rectangle := ⟨(19/100),(43/200),(2259/3200),(283/400)⟩
  data := momentData0000
  roots := ![2527079001808960096622,1164477485298399641861,-29077543675112150003,-926861232333679178,55772533884781545784,4477259675768004918,43880963933702902]
  phase_lower := by decide +kernel
  phase_upper := by decide +kernel
  accepted := by decide +kernel

def leaf0021 : Leaf 80 window where
  rectangle := ⟨(19/100),(43/200),(561/800),(2249/3200)⟩
  data := momentData0000
  roots := ![2314242276161476118421,1020353409472872828344,-25253884779330448268,-1162318420194228436,55772533884781545784,4477259675768004918,43880963933702902]
  phase_lower := by decide +kernel
  phase_upper := by decide +kernel
  accepted := by decide +kernel

def leaf0022 : Leaf 80 window where
  rectangle := ⟨(19/100),(43/200),(2249/3200),(1127/1600)⟩
  data := momentData0000
  roots := ![2384104286649032442424,1067982848135692867030,-26532285874440501065,-1083838846531656384,55772533884781545784,4477259675768004918,43880963933702902]
  phase_lower := by decide +kernel
  phase_upper := by decide +kernel
  accepted := by decide +kernel

def leaf0023 : Leaf 80 window where
  rectangle := ⟨(19/100),(43/200),(1117/1600),(2239/3200)⟩
  data := momentData0000
  roots := ![2177800961182792503895,926350124332097391789,-22685936464737392249,-1319213664014872861,55772533884781545784,4477259675768004918,43880963933702902]
  phase_lower := by decide +kernel
  phase_upper := by decide +kernel
  accepted := by decide +kernel

def leaf0024 : Leaf 80 window where
  rectangle := ⟨(19/100),(43/200),(2239/3200),(561/800)⟩
  data := momentData0000
  roots := ![2245472365807912214260,973141178386343803889,-23971741453492789835,-1240779742988566912,55772533884781545784,4477259675768004918,43880963933702902]
  phase_lower := by decide +kernel
  phase_upper := by decide +kernel
  accepted := by decide +kernel

def leaf0025 : Leaf 80 window where
  rectangle := ⟨(19/100),(43/200),(139/200),(2229/3200)⟩
  data := momentData0000
  roots := ![2045779305463366800885,834047438043283907457,-20103668340688817658,-1258006998262926134,55772533884781545784,4477259675768004918,43880963933702902]
  phase_lower := by decide +kernel
  phase_upper := by decide +kernel
  accepted := by decide +kernel

def leaf0026 : Leaf 80 window where
  rectangle := ⟨(19/100),(43/200),(2229/3200),(1117/1600)⟩
  data := momentData0000
  roots := ![2111234470737435036552,879984219404686768286,-21396551295178677387,-1337304256418665617,55772533884781545784,4477259675768004918,43880963933702902]
  phase_lower := by decide +kernel
  phase_upper := by decide +kernel
  accepted := by decide +kernel

def leaf0027 : Leaf 80 window where
  rectangle := ⟨(19/100),(43/200),(1107/1600),(2219/3200)⟩
  data := momentData0000
  roots := ![1918228605172595362955,743477153710267906687,-17507743224967137079,-1098633452384564412,55772533884781545784,4477259675768004918,43880963933702902]
  phase_lower := by decide +kernel
  phase_upper := by decide +kernel
  accepted := by decide +kernel

def leaf0028 : Leaf 80 window where
  rectangle := ⟨(19/100),(43/200),(2219/3200),(139/200)⟩
  data := momentData0000
  roots := ![1981441878572280300251,788543756734257770657,-18807370910216154805,-1178447359331810361,55772533884781545784,4477259675768004918,43880963933702902]
  phase_lower := by decide +kernel
  phase_upper := by decide +kernel
  accepted := by decide +kernel

def leaf0029 : Leaf 80 window where
  rectangle := ⟨(19/100),(43/200),(551/800),(2209/3200)⟩
  data := momentData0000
  roots := ![1795200186800286940613,654671102349617442946,-14898838530378988320,-938275747237089298,55772533884781545784,4477259675768004918,43880963933702902]
  phase_lower := by decide +kernel
  phase_upper := by decide +kernel
  accepted := by decide +kernel

def leaf0030 : Leaf 80 window where
  rectangle := ⟨(19/100),(43/200),(2209/3200),(1107/1600)⟩
  data := momentData0000
  roots := ![1856145901942617813714,698851608645868381534,-16204870417450071264,-1018573482609144660,55772533884781545784,4477259675768004918,43880963933702902]
  phase_lower := by decide +kernel
  phase_upper := by decide +kernel
  accepted := by decide +kernel

def leaf0031 : Leaf 80 window where
  rectangle := ⟨(19/100),(43/200),(1097/1600),(2199/3200)⟩
  data := momentData0000
  roots := ![1676745396643034366693,567661133093981062251,-12277646231889919380,-777000626383801387,55772533884781545784,4477259675768004918,43880963933702902]
  phase_lower := by decide +kernel
  phase_upper := by decide +kernel
  accepted := by decide +kernel

end Erdos513.Certificates.ArithmeticA9Part0Data
