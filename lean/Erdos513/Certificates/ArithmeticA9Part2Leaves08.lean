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

def leaf0256 : Leaf 80 window where
  rectangle := ⟨(13953/51200),(3493/12800),(7/10),(561/800)⟩
  data := momentData0003
  roots := ![105191127686561572211,58206149987223035749,230887547898774014,1579124729627869,155280473570291,1555916602718766182,28486759853921654]
  phase_lower := by decide +kernel
  phase_upper := by decide +kernel
  accepted := by decide +kernel

def leaf0257 : Leaf 80 window where
  rectangle := ⟨(6967/25600),(13953/51200),(561/800),(281/400)⟩
  data := momentData0003
  roots := ![133775415958010549774,73035295355816003695,244862111545080251,1645457148931116,155288258808749,1555916602698564539,28486759853921654]
  phase_lower := by decide +kernel
  phase_upper := by decide +kernel
  accepted := by decide +kernel

def leaf0258 : Leaf 80 window where
  rectangle := ⟨(6967/25600),(13953/51200),(7/10),(1121/1600)⟩
  data := momentData0003
  roots := ![24643567146793416257,43269736199506139477,243377293021929050,1636847510993592,155288258808749,1555916602698564539,28486759853921654]
  phase_lower := by decide +kernel
  phase_upper := by decide +kernel
  accepted := by decide +kernel

def leaf0259 : Leaf 80 window where
  rectangle := ⟨(6967/25600),(13953/51200),(1121/1600),(561/800)⟩
  data := momentData0003
  roots := ![41091398792888905689,48137261497779500095,243628844055732732,1636685487812716,155288258808749,1555916602698564539,28486759853921654]
  phase_lower := by decide +kernel
  phase_upper := by decide +kernel
  accepted := by decide +kernel

def leaf0260 : Leaf 80 window where
  rectangle := ⟨(2783/10240),(6967/25600),(563/800),(141/200)⟩
  data := momentData0003
  roots := ![198063665564628516511,103609374826242986797,259354505915681749,1711726433275444,155296043656921,1555916602677974403,28486759853921654]
  phase_lower := by decide +kernel
  phase_upper := by decide +kernel
  accepted := by decide +kernel

def leaf0261 : Leaf 80 window where
  rectangle := ⟨(2783/10240),(6967/25600),(281/400),(563/800)⟩
  data := momentData0003
  roots := ![163456252219434218961,89090031859708706888,258846010973206362,1712088659156976,155296043656921,1555916602677974403,28486759853921654]
  phase_lower := by decide +kernel
  phase_upper := by decide +kernel
  accepted := by decide +kernel

def leaf0262 : Leaf 80 window where
  rectangle := ⟨(1737/6400),(2783/10240),(563/800),(141/200)⟩
  data := momentData0000
  roots := ![1113745892597709618399,119793940853577896409,168823145164349718,21183497034994509,1530606675175650,1758557879460824993,41244502962387272]
  phase_lower := by decide +kernel
  phase_upper := by decide +kernel
  accepted := by decide +kernel

def leaf0263 : Leaf 80 window where
  rectangle := ⟨(1737/6400),(2783/10240),(281/400),(563/800)⟩
  data := momentData0000
  roots := ![1157141078389592879209,143195986028640154531,170209321236618630,21183624597452238,1530606675175650,1758557879460824993,41244502962387272]
  phase_lower := by decide +kernel
  phase_upper := by decide +kernel
  accepted := by decide +kernel

def leaf0264 : Leaf 80 window where
  rectangle := ⟨(2783/10240),(6967/25600),(561/800),(281/400)⟩
  data := momentData0003
  roots := ![129515433963588482078,74714270809963154844,258325389013500979,1712442173319121,155296043656921,1555916602677974403,28486759853921654]
  phase_lower := by decide +kernel
  phase_upper := by decide +kernel
  accepted := by decide +kernel

def leaf0265 : Leaf 80 window where
  rectangle := ⟨(27849/102400),(6967/25600),(7/10),(561/800)⟩
  data := momentData0003
  roots := ![77876688682126950155,60625740259421271939,250952930235125634,1675644636325341,155292151281618,1555916602677974403,28486759853921654]
  phase_lower := by decide +kernel
  phase_upper := by decide +kernel
  accepted := by decide +kernel

def leaf0266 : Leaf 80 window where
  rectangle := ⟨(2783/10240),(27849/102400),(7/10),(1121/1600)⟩
  data := momentData0003
  roots := ![-267760560174716880,44796596106243948497,256612441631608883,1699756928836348,155292151281618,1555916602667485089,28486759853921654]
  phase_lower := by decide +kernel
  phase_upper := by decide +kernel
  accepted := by decide +kernel

def leaf0267 : Leaf 80 window where
  rectangle := ⟨(2783/10240),(27849/102400),(1121/1600),(561/800)⟩
  data := momentData0003
  roots := ![16142952737017790319,49777975502886823218,256880785511220295,1699672623683168,155292151281618,1555916602667485089,28486759853921654]
  phase_lower := by decide +kernel
  phase_upper := by decide +kernel
  accepted := by decide +kernel

def leaf0268 : Leaf 80 window where
  rectangle := ⟨(1737/6400),(2783/10240),(561/800),(281/400)⟩
  data := momentData0003
  roots := ![125261188282604851770,76388667160431744400,271733628131225112,1779630146371503,155299935934668,1555916602657384267,28486759853921654]
  phase_lower := by decide +kernel
  phase_upper := by decide +kernel
  accepted := by decide +kernel

def leaf0269 : Leaf 80 window where
  rectangle := ⟨(27811/102400),(2783/10240),(7/10),(1121/1600)⟩
  data := momentData0003
  roots := ![-1632272596294846936,45596839578132205153,263276796657480798,1733180908902762,155296043656921,1555916602657384267,28486759853921654]
  phase_lower := by decide +kernel
  phase_upper := by decide +kernel
  accepted := by decide +kernel

def leaf0270 : Leaf 80 window where
  rectangle := ⟨(27811/102400),(2783/10240),(1121/1600),(561/800)⟩
  data := momentData0003
  roots := ![13969199814733484382,50617009592961608120,263554798645457936,1733097984822903,155296043656921,1555916602657384267,28486759853921654]
  phase_lower := by decide +kernel
  phase_upper := by decide +kernel
  accepted := by decide +kernel

def leaf0271 : Leaf 80 window where
  rectangle := ⟨(1737/6400),(27811/102400),(7/10),(561/800)⟩
  data := momentData0004
  roots := ![167746875545198129046,39357188693354325697,38606921303050663,263169313912711,502772656627547,1863853451226874504,36792891704426788]
  phase_lower := by decide +kernel
  phase_upper := by decide +kernel
  accepted := by decide +kernel

def leaf0272 : Leaf 80 window where
  rectangle := ⟨(691/2560),(1737/6400),(143/200),(18/25)⟩
  data := momentData0000
  roots := ![1272984977449206613004,259663287332921616524,159944104073168878,21920626478078308,1530852293969623,1758557879462887351,41244502962387272]
  phase_lower := by decide +kernel
  phase_upper := by decide +kernel
  accepted := by decide +kernel

def leaf0273 : Leaf 80 window where
  rectangle := ⟨(691/2560),(1737/6400),(71/100),(143/200)⟩
  data := momentData0000
  roots := ![1364093956497182923005,171627001678327169059,165125585387777206,21926657335967773,1530852293969623,1758557879462887351,41244502962387272]
  phase_lower := by decide +kernel
  phase_upper := by decide +kernel
  accepted := by decide +kernel

def leaf0274 : Leaf 80 window where
  rectangle := ⟨(859/3200),(691/2560),(143/200),(18/25)⟩
  data := momentData0000
  roots := ![1225250126753268407781,267969835185468479290,144658099433132568,21873290656722519,1531090767115753,1758557879447763386,41244502962387272]
  phase_lower := by decide +kernel
  phase_upper := by decide +kernel
  accepted := by decide +kernel

def leaf0275 : Leaf 80 window where
  rectangle := ⟨(859/3200),(691/2560),(71/100),(143/200)⟩
  data := momentData0000
  roots := ![1242725229176812669323,179889999346555278364,149110938907536152,21878608896873080,1531090767115753,1758557879447763386,41244502962387272]
  phase_lower := by decide +kernel
  phase_upper := by decide +kernel
  accepted := by decide +kernel

def leaf0276 : Leaf 80 window where
  rectangle := ⟨(6929/25600),(1737/6400),(283/400),(71/100)⟩
  data := momentData0000
  roots := ![1119560053254149285108,83045051745929158637,162947125846375212,21424071372637162,1530730279269930,1758557879458762634,41244502962387272]
  phase_lower := by decide +kernel
  phase_upper := by decide +kernel
  accepted := by decide +kernel

def leaf0277 : Leaf 80 window where
  rectangle := ⟨(6929/25600),(1737/6400),(141/200),(283/400)⟩
  data := momentData0000
  roots := ![1201580151833841142282,128468246770785719002,165599120222890297,21424899274255051,1530730279269930,1758557879458762634,41244502962387272]
  phase_lower := by decide +kernel
  phase_upper := by decide +kernel
  accepted := by decide +kernel

def leaf0278 : Leaf 80 window where
  rectangle := ⟨(691/2560),(6929/25600),(283/400),(71/100)⟩
  data := momentData0000
  roots := ![1058012797198921715291,84970031891378450952,154821012637072967,21401938826264461,1530852293969623,1758557879451200651,41244502962387272]
  phase_lower := by decide +kernel
  phase_upper := by decide +kernel
  accepted := by decide +kernel

def leaf0279 : Leaf 80 window where
  rectangle := ⟨(691/2560),(6929/25600),(141/200),(283/400)⟩
  data := momentData0000
  roots := ![1139234862825670952193,130354054346918782187,157292819585704395,21402675396205797,1530852293969623,1758557879451200651,41244502962387272]
  phase_lower := by decide +kernel
  phase_upper := by decide +kernel
  accepted := by decide +kernel

def leaf0280 : Leaf 80 window where
  rectangle := ⟨(6929/25600),(1737/6400),(281/400),(141/200)⟩
  data := momentData0004
  roots := ![445171774469021928920,122053979407570995026,39831491411769183,481827824579288,502781072369534,1863853451220388340,36792891704426788]
  phase_lower := by decide +kernel
  phase_upper := by decide +kernel
  accepted := by decide +kernel

def leaf0281 : Leaf 80 window where
  rectangle := ⟨(13877/51200),(1737/6400),(561/800),(281/400)⟩
  data := momentData0004
  roots := ![213364867210564932871,56738250271497503065,37069387579535116,359731108125695,502771454367192,1863853451220064032,36792891704426788]
  phase_lower := by decide +kernel
  phase_upper := by decide +kernel
  accepted := by decide +kernel

def leaf0282 : Leaf 80 window where
  rectangle := ⟨(13877/51200),(1737/6400),(7/10),(561/800)⟩
  data := momentData0004
  roots := ![181664010237801309100,41180574770355896202,37014996740753597,343816465817032,502771454367192,1863853451220064032,36792891704426788]
  phase_lower := by decide +kernel
  phase_upper := by decide +kernel
  accepted := by decide +kernel

def leaf0283 : Leaf 80 window where
  rectangle := ⟨(6929/25600),(13877/51200),(561/800),(281/400)⟩
  data := momentData0004
  roots := ![204596897409985433293,58610266658384238627,34475860325228962,438853740964423,502757027018685,1863853451205470164,36792891704426788]
  phase_lower := by decide +kernel
  phase_upper := by decide +kernel
  accepted := by decide +kernel

def leaf0284 : Leaf 80 window where
  rectangle := ⟨(6929/25600),(13877/51200),(7/10),(561/800)⟩
  data := momentData0004
  roots := ![172681893094675553732,42853378325686008566,34406617794131970,423001028779334,502757027018685,1863853451205470164,36792891704426788]
  phase_lower := by decide +kernel
  phase_upper := by decide +kernel
  accepted := by decide +kernel

def leaf0285 : Leaf 80 window where
  rectangle := ⟨(691/2560),(6929/25600),(281/400),(141/200)⟩
  data := momentData0004
  roots := ![428055632668397076813,125777031212991221569,45940743959831191,639029920134063,502752217810511,1863853451192173529,36792891704426788]
  phase_lower := by decide +kernel
  phase_upper := by decide +kernel
  accepted := by decide +kernel

def leaf0286 : Leaf 80 window where
  rectangle := ⟨(13839/51200),(6929/25600),(561/800),(281/400)⟩
  data := momentData0004
  roots := ![195840855145384120802,60477156165564529506,38037931928224152,517543623050953,502742599256151,1863853451191524913,36792891704426788]
  phase_lower := by decide +kernel
  phase_upper := by decide +kernel
  accepted := by decide +kernel

def leaf0287 : Leaf 80 window where
  rectangle := ⟨(13839/51200),(6929/25600),(7/10),(561/800)⟩
  data := momentData0004
  roots := ![163711996685259585706,44539005136027228170,38038813907563710,501752501520991,502742599256151,1863853451191524913,36792891704426788]
  phase_lower := by decide +kernel
  phase_upper := by decide +kernel
  accepted := by decide +kernel

end Erdos513.Certificates.ArithmeticA9Part2Data
