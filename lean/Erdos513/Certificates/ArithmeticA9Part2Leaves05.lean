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

def leaf0160 : Leaf 80 window where
  rectangle := ⟨(3569/12800),(7157/25600),(141/200),(283/400)⟩
  data := momentData0002
  roots := ![510140006933770525433,133191960819801093415,430824463321218497,4277843603659585,21489757166911,981152091432672875,19136026499883050]
  phase_lower := by decide +kernel
  phase_upper := by decide +kernel
  accepted := by decide +kernel

def leaf0161 : Leaf 80 window where
  rectangle := ⟨(7157/25600),(897/3200),(281/400),(563/800)⟩
  data := momentData0002
  roots := ![289149795123542816161,85339465702800065775,395842444903652177,4082928324167069,21405206974799,981152091483190995,19136026499883050]
  phase_lower := by decide +kernel
  phase_upper := by decide +kernel
  accepted := by decide +kernel

def leaf0162 : Leaf 80 window where
  rectangle := ⟨(7157/25600),(897/3200),(563/800),(141/200)⟩
  data := momentData0002
  roots := ![324489311719040744867,95321325225049658226,396418296831910197,4082260130003057,21405206974799,981152091483190995,19136026499883050]
  phase_lower := by decide +kernel
  phase_upper := by decide +kernel
  accepted := by decide +kernel

def leaf0163 : Leaf 80 window where
  rectangle := ⟨(14333/51200),(897/3200),(561/800),(281/400)⟩
  data := momentData0002
  roots := ![214971853824222518801,73692084809584602896,379373546464222855,4001723579191228,21376949263502,981152091483190995,19136026499883050]
  phase_lower := by decide +kernel
  phase_upper := by decide +kernel
  accepted := by decide +kernel

def leaf0164 : Leaf 80 window where
  rectangle := ⟨(14333/51200),(897/3200),(7/10),(561/800)⟩
  data := momentData0002
  roots := ![181030941512907954059,65145818373183949346,378810329944441549,4002099818269442,21376949263502,981152091483190995,19136026499883050]
  phase_lower := by decide +kernel
  phase_upper := by decide +kernel
  accepted := by decide +kernel

def leaf0165 : Leaf 80 window where
  rectangle := ⟨(7157/25600),(14333/51200),(561/800),(281/400)⟩
  data := momentData0002
  roots := ![215495414448256156705,75431859195862707336,394665105830637432,4077432936370078,21405206974799,981152091457931935,19136026499883050]
  phase_lower := by decide +kernel
  phase_upper := by decide +kernel
  accepted := by decide +kernel

def leaf0166 : Leaf 80 window where
  rectangle := ⟨(7157/25600),(14333/51200),(7/10),(561/800)⟩
  data := momentData0002
  roots := ![181332915351728897584,66892403136374234458,394074203735075576,4077806738304752,21405206974799,981152091457931935,19136026499883050]
  phase_lower := by decide +kernel
  phase_upper := by decide +kernel
  accepted := by decide +kernel

def leaf0167 : Leaf 80 window where
  rectangle := ⟨(2859/10240),(7157/25600),(281/400),(563/800)⟩
  data := momentData0002
  roots := ![251047387864476547686,87049479105656664439,410495366339353296,4152418997909927,21433427431318,981152091432672875,19136026499883050]
  phase_lower := by decide +kernel
  phase_upper := by decide +kernel
  accepted := by decide +kernel

def leaf0168 : Leaf 80 window where
  rectangle := ⟨(2859/10240),(7157/25600),(563/800),(141/200)⟩
  data := momentData0002
  roots := ![286719161832317299841,97030305987444686676,411075878461169725,4152026327982423,21433427431318,981152091432672875,19136026499883050]
  phase_lower := by decide +kernel
  phase_upper := by decide +kernel
  accepted := by decide +kernel

def leaf0169 : Leaf 80 window where
  rectangle := ⟨(3569/12800),(2859/10240),(563/800),(141/200)⟩
  data := momentData0002
  roots := ![287682393735105058393,98758700187636841078,426298856013230559,4227055198346990,21489757166911,981152091407413816,19136026499883050]
  phase_lower := by decide +kernel
  phase_upper := by decide +kernel
  accepted := by decide +kernel

def leaf0170 : Leaf 80 window where
  rectangle := ⟨(3569/12800),(2859/10240),(281/400),(563/800)⟩
  data := momentData0002
  roots := ![251790155508531221284,88778975060060641282,425692294415370297,4227445720048138,21489757166911,981152091407413816,19136026499883050]
  phase_lower := by decide +kernel
  phase_upper := by decide +kernel
  accepted := by decide +kernel

def leaf0171 : Leaf 80 window where
  rectangle := ⟨(2859/10240),(7157/25600),(561/800),(281/400)⟩
  data := momentData0002
  roots := ![216018212115725700347,77167020967671137849,409895890465721026,4152801129383208,21433427431318,981152091432672875,19136026499883050]
  phase_lower := by decide +kernel
  phase_upper := by decide +kernel
  accepted := by decide +kernel

def leaf0172 : Leaf 80 window where
  rectangle := ⟨(2859/10240),(7157/25600),(7/10),(1121/1600)⟩
  data := momentData0002
  roots := ![107886814780759691397,57132629230823995939,407644195177806777,4130130166214333,21433427431318,981152091432672875,19136026499883050]
  phase_lower := by decide +kernel
  phase_upper := by decide +kernel
  accepted := by decide +kernel

def leaf0173 : Leaf 80 window where
  rectangle := ⟨(2859/10240),(7157/25600),(1121/1600),(561/800)⟩
  data := momentData0002
  roots := ![124998698301058495682,60186074723425820260,407960613147746151,4129976840488882,21433427431318,981152091432672875,19136026499883050]
  phase_lower := by decide +kernel
  phase_upper := by decide +kernel
  accepted := by decide +kernel

def leaf0174 : Leaf 80 window where
  rectangle := ⟨(3569/12800),(2859/10240),(561/800),(281/400)⟩
  data := momentData0002
  roots := ![216540246826631149722,78897576247776831053,425066061611810505,4227825640424139,21489757166911,981152091407413816,19136026499883050]
  phase_lower := by decide +kernel
  phase_upper := by decide +kernel
  accepted := by decide +kernel

def leaf0175 : Leaf 80 window where
  rectangle := ⟨(28571/102400),(2859/10240),(7/10),(1121/1600)⟩
  data := momentData0002
  roots := ![88551900895513407914,57976960421938900343,414913678373792355,4164252203139823,21433427431318,981152091407413816,19136026499883050]
  phase_lower := by decide +kernel
  phase_upper := by decide +kernel
  accepted := by decide +kernel

def leaf0176 : Leaf 80 window where
  rectangle := ⟨(28571/102400),(2859/10240),(1121/1600),(561/800)⟩
  data := momentData0002
  roots := ![105746650321225688782,61044330564545461649,415231752002635430,4164161599267736,21433427431318,981152091407413816,19136026499883050]
  phase_lower := by decide +kernel
  phase_upper := by decide +kernel
  accepted := by decide +kernel

def leaf0177 : Leaf 80 window where
  rectangle := ⟨(3569/12800),(28571/102400),(1121/1600),(561/800)⟩
  data := momentData0002
  roots := ![105960484960527934721,61915446016641734459,422772546545994281,4201436621216652,21489757166911,981152091395708398,19136026499883050]
  phase_lower := by decide +kernel
  phase_upper := by decide +kernel
  accepted := by decide +kernel

def leaf0178 : Leaf 80 window where
  rectangle := ⟨(3569/12800),(28571/102400),(7/10),(1121/1600)⟩
  data := momentData0002
  roots := ![88710525654871869441,58840246288653669895,422447469650421010,4201526937787384,21489757166911,981152091395708398,19136026499883050]
  phase_lower := by decide +kernel
  phase_upper := by decide +kernel
  accepted := by decide +kernel

def leaf0179 : Leaf 80 window where
  rectangle := ⟨(7119/25600),(3569/12800),(283/400),(71/100)⟩
  data := momentData0000
  roots := ![1744278604041523370927,63206919741778578440,247946691875158361,21752675266659940,1529416326772328,1758557879542631895,41244502962387272]
  phase_lower := by decide +kernel
  phase_upper := by decide +kernel
  accepted := by decide +kernel

def leaf0180 : Leaf 80 window where
  rectangle := ⟨(7119/25600),(3569/12800),(141/200),(283/400)⟩
  data := momentData0000
  roots := ![1834399350399964486916,109033777896714438417,252483735690606608,21754488241457775,1529416326772328,1758557879542631895,41244502962387272]
  phase_lower := by decide +kernel
  phase_upper := by decide +kernel
  accepted := by decide +kernel

def leaf0181 : Leaf 80 window where
  rectangle := ⟨(71/256),(7119/25600),(283/400),(71/100)⟩
  data := momentData0000
  roots := ![1681050258852641548810,65239306420896454413,239135316152799585,21710289508884800,1529555439494190,1758557879533351280,41244502962387272]
  phase_lower := by decide +kernel
  phase_upper := by decide +kernel
  accepted := by decide +kernel

def leaf0182 : Leaf 80 window where
  rectangle := ⟨(71/256),(7119/25600),(141/200),(283/400)⟩
  data := momentData0000
  roots := ![1770351096212808579783,111024812714837066297,243476925958228470,21711998227072995,1529555439494190,1758557879533351280,41244502962387272]
  phase_lower := by decide +kernel
  phase_upper := by decide +kernel
  accepted := by decide +kernel

def leaf0183 : Leaf 80 window where
  rectangle := ⟨(14257/51200),(3569/12800),(563/800),(141/200)⟩
  data := momentData0002
  roots := ![288644276272635869104,100482499764132201262,441461170458213510,4301738044545395,21489757166911,981152091382770830,19136026499883050]
  phase_lower := by decide +kernel
  phase_upper := by decide +kernel
  accepted := by decide +kernel

def leaf0184 : Leaf 80 window where
  rectangle := ⟨(14257/51200),(3569/12800),(281/400),(563/800)⟩
  data := momentData0002
  roots := ![252531866812736832295,90503873461754171019,440828663297775726,4302126490393537,21489757166911,981152091382770830,19136026499883050]
  phase_lower := by decide +kernel
  phase_upper := by decide +kernel
  accepted := by decide +kernel

def leaf0185 : Leaf 80 window where
  rectangle := ⟨(7119/25600),(14257/51200),(563/800),(141/200)⟩
  data := momentData0002
  roots := ![289604809444909731972,102201710832050665791,456562983171019829,4376072968763064,21517866737026,981152091358743920,19136026499883050]
  phase_lower := by decide +kernel
  phase_upper := by decide +kernel
  accepted := by decide +kernel

def leaf0186 : Leaf 80 window where
  rectangle := ⟨(7119/25600),(14257/51200),(281/400),(563/800)⟩
  data := momentData0002
  roots := ![253272521777093380719,92224180429755727724,455904634084757261,4376459407256549,21517866737026,981152091358743920,19136026499883050]
  phase_lower := by decide +kernel
  phase_upper := by decide +kernel
  accepted := by decide +kernel

def leaf0187 : Leaf 80 window where
  rectangle := ⟨(14257/51200),(3569/12800),(561/800),(281/400)⟩
  data := momentData0002
  roots := ![217061518580972504836,80623531158946723572,440175780297061256,4302504273365119,21489757166911,981152091382770830,19136026499883050]
  phase_lower := by decide +kernel
  phase_upper := by decide +kernel
  accepted := by decide +kernel

def leaf0188 : Leaf 80 window where
  rectangle := ⟨(14257/51200),(3569/12800),(7/10),(561/800)⟩
  data := momentData0003
  roots := ![177634998262624966316,31589245249561898521,39092252159548259,752353798801375,155194810171547,1555916603076179861,28486759853921654]
  phase_lower := by decide +kernel
  phase_upper := by decide +kernel
  accepted := by decide +kernel

def leaf0189 : Leaf 80 window where
  rectangle := ⟨(7119/25600),(14257/51200),(7/10),(281/400)⟩
  data := momentData0003
  roots := ![324657559111977386530,67157798875234360486,34375646495605033,769025710846083,155198704988160,1555916603052481780,28486759853921654]
  phase_lower := by decide +kernel
  phase_upper := by decide +kernel
  accepted := by decide +kernel

def leaf0190 : Leaf 80 window where
  rectangle := ⟨(71/256),(7119/25600),(281/400),(141/200)⟩
  data := momentData0003
  roots := ![418222207369939481169,99053878904787281743,52129449435794666,840086946001135,155214283277282,1555916603029172192,28486759853921654]
  phase_lower := by decide +kernel
  phase_upper := by decide +kernel
  accepted := by decide +kernel

def leaf0191 : Leaf 80 window where
  rectangle := ⟨(14219/51200),(7119/25600),(7/10),(561/800)⟩
  data := momentData0003
  roots := ![168495186937850709209,34897465013664189318,39595090024844246,789962077240009,155206494328173,1555916603029172192,28486759853921654]
  phase_lower := by decide +kernel
  phase_upper := by decide +kernel
  accepted := by decide +kernel

end Erdos513.Certificates.ArithmeticA9Part2Data
