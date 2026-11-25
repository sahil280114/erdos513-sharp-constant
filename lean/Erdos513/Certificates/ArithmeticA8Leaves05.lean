import Erdos513.Certificates.ArithmeticA8Moments00

/- Original A8 rows, Howe--Huffman--Kohlmeyer--Kruer, Hexagon 2611.00583v1.
AI-assisted certificate generation. Every proof field is kernel checked;
the external arithmetic only proposes witnesses. -/
set_option maxHeartbeats 0
set_option maxRecDepth 300000
set_option Elab.async false

namespace Erdos513.Certificates.ArithmeticA8Data
open ArithmeticA6Certificate ArithmeticRows EndpointInterval
open ArithmeticGroupedMoments

def leaf0320 : Leaf 80 where
  rectangle := ⟨(217/800),(6957/25600),(18/25),(577/800)⟩
  data := momentData0002
  roots := ![2368836402877247828682,-4624564580722600226,277074717705330816,693743836514927928127,48374789741524137543]
  phase_lower := by decide +kernel
  phase_upper := by decide +kernel
  accepted := by decide +kernel

def leaf0321 : Leaf 80 where
  rectangle := ⟨(171/640),(217/800),(37/50),(19/25)⟩
  data := momentData0002
  roots := ![3517788202868048422628,-3240968395202953526,290712408052013823,693744394736151586113,48374790148239100458]
  phase_lower := by decide +kernel
  phase_upper := by decide +kernel
  accepted := by decide +kernel

def leaf0322 : Leaf 80 where
  rectangle := ⟨(421/1600),(171/640),(37/50),(19/25)⟩
  data := momentData0002
  roots := ![3501657194132665069250,-1940501341293558470,240281083221484270,693744301833469792419,48374790082644362698]
  phase_lower := by decide +kernel
  phase_upper := by decide +kernel
  accepted := by decide +kernel

def leaf0323 : Leaf 80 where
  rectangle := ⟨(171/640),(217/800),(73/100),(37/50)⟩
  data := momentData0002
  roots := ![2943454231565462624087,-3053599461786881501,300055677124249075,693744394736151586113,48374790148239100458]
  phase_lower := by decide +kernel
  phase_upper := by decide +kernel
  accepted := by decide +kernel

def leaf0324 : Leaf 80 where
  rectangle := ⟨(1723/6400),(217/800),(29/40),(73/100)⟩
  data := momentData0002
  roots := ![2543608014110767397528,-3890557645489097550,281224566886258351,693744075027554083576,48374789916524013851]
  phase_lower := by decide +kernel
  phase_upper := by decide +kernel
  accepted := by decide +kernel

def leaf0325 : Leaf 80 where
  rectangle := ⟨(3459/12800),(217/800),(289/400),(29/40)⟩
  data := momentData0002
  roots := ![2348289892705144469740,-4304469091691571023,271936438239100333,693743911513809784882,48374789797342715636]
  phase_lower := by decide +kernel
  phase_upper := by decide +kernel
  accepted := by decide +kernel

def leaf0326 : Leaf 80 where
  rectangle := ⟨(6931/25600),(217/800),(577/800),(289/400)⟩
  data := momentData0002
  roots := ![2251807961493574796386,-4510199251342457721,267326833915603728,693743828829940505341,48374789736906408198]
  phase_lower := by decide +kernel
  phase_upper := by decide +kernel
  accepted := by decide +kernel

def leaf0327 : Leaf 80 where
  rectangle := ⟨(6931/25600),(217/800),(18/25),(577/800)⟩
  data := momentData0002
  roots := ![2332655843530381245219,-4468942065016142124,270079040264048665,693743828829940505341,48374789736906408198]
  phase_lower := by decide +kernel
  phase_upper := by decide +kernel
  accepted := by decide +kernel

def leaf0328 : Leaf 80 where
  rectangle := ⟨(3459/12800),(6931/25600),(577/800),(289/400)⟩
  data := momentData0002
  roots := ![2215989911392007945380,-4353760408068198895,260462068856040067,693743821201169597767,48374789732330650939]
  phase_lower := by decide +kernel
  phase_upper := by decide +kernel
  accepted := by decide +kernel

def leaf0329 : Leaf 80 where
  rectangle := ⟨(3459/12800),(6931/25600),(18/25),(577/800)⟩
  data := momentData0002
  roots := ![2296542812651371336653,-4313902784499145333,263122484393359980,693743821201169597767,48374789732330650939]
  phase_lower := by decide +kernel
  phase_upper := by decide +kernel
  accepted := by decide +kernel

def leaf0330 : Leaf 80 where
  rectangle := ⟨(1723/6400),(3459/12800),(289/400),(29/40)⟩
  data := momentData0002
  roots := ![2277210886523248235094,-3991954100448899026,258255999027823215,693743895077361328498,48374789787106736852]
  phase_lower := by decide +kernel
  phase_upper := by decide +kernel
  accepted := by decide +kernel

def leaf0331 : Leaf 80 where
  rectangle := ⟨(1381/5120),(3459/12800),(577/800),(289/400)⟩
  data := momentData0002
  roots := ![2180238836648376576473,-4197908953269709663,253635763486629189,693743813628305862385,48374789727796565878]
  phase_lower := by decide +kernel
  phase_upper := by decide +kernel
  accepted := by decide +kernel

def leaf0332 : Leaf 80 where
  rectangle := ⟨(1381/5120),(3459/12800),(18/25),(577/800)⟩
  data := momentData0002
  roots := ![2260497310240218102993,-4159445644209854262,256204903969693377,693743813628305862385,48374789727796565878]
  phase_lower := by decide +kernel
  phase_upper := by decide +kernel
  accepted := by decide +kernel

def leaf0333 : Leaf 80 where
  rectangle := ⟨(1723/6400),(1381/5120),(577/800),(289/400)⟩
  data := momentData0002
  roots := ![2144554737262680689661,-4042643782126478133,246847773892799338,693743806111041100170,48374789723303815638]
  phase_lower := by decide +kernel
  phase_upper := by decide +kernel
  accepted := by decide +kernel

def leaf0334 : Leaf 80 where
  rectangle := ⟨(1723/6400),(1381/5120),(18/25),(577/800)⟩
  data := momentData0002
  roots := ![2224519336296921544228,-4005569549186513315,249326153142881255,693743806111041100170,48374789723303815638]
  phase_lower := by decide +kernel
  phase_upper := by decide +kernel
  accepted := by decide +kernel

def leaf0335 : Leaf 80 where
  rectangle := ⟨(171/640),(1723/6400),(29/40),(73/100)⟩
  data := momentData0002
  roots := ![2403674715025246417780,-3267071004492231934,254068206069701911,693744037520959424990,48374789891813775164]
  phase_lower := by decide +kernel
  phase_upper := by decide +kernel
  accepted := by decide +kernel

def leaf0336 : Leaf 80 where
  rectangle := ⟨(3433/12800),(1723/6400),(289/400),(29/40)⟩
  data := momentData0002
  roots := ![2206397367258812482307,-3681792515009412039,244728466214879056,693743878877191421880,48374789777053016139]
  phase_lower := by decide +kernel
  phase_upper := by decide +kernel
  accepted := by decide +kernel

def leaf0337 : Leaf 80 where
  rectangle := ⟨(6879/25600),(1723/6400),(577/800),(289/400)⟩
  data := momentData0002
  roots := ![2108937613234920284947,-3887963789817992415,240097956429743636,693743798649068252612,48374789718852125320]
  phase_lower := by decide +kernel
  phase_upper := by decide +kernel
  accepted := by decide +kernel

def leaf0338 : Leaf 80 where
  rectangle := ⟨(6879/25600),(1723/6400),(18/25),(577/800)⟩
  data := momentData0002
  roots := ![2188608890821481660367,-3852273404467366901,242486086336159805,693743798649068252612,48374789718852125320]
  phase_lower := by decide +kernel
  phase_upper := by decide +kernel
  accepted := by decide +kernel

def leaf0339 : Leaf 80 where
  rectangle := ⟨(3433/12800),(6879/25600),(577/800),(289/400)⟩
  data := momentData0002
  roots := ![2073387464565095362328,-3733867871523740616,233386167722420083,693743791242081404326,48374789714441182539]
  phase_lower := by decide +kernel
  phase_upper := by decide +kernel
  accepted := by decide +kernel

def leaf0340 : Leaf 80 where
  rectangle := ⟨(3433/12800),(6879/25600),(18/25),(577/800)⟩
  data := momentData0002
  roots := ![2152765973813898451405,-3699556115090659424,235684558246168993,693743791242081404326,48374789714441182539]
  phase_lower := by decide +kernel
  phase_upper := by decide +kernel
  accepted := by decide +kernel

def leaf0341 : Leaf 80 where
  rectangle := ⟨(171/640),(3433/12800),(289/400),(29/40)⟩
  data := momentData0002
  roots := ![2135849334911837211377,-3373975440727523043,231352696199806366,693743862910743775519,48374789767178954453]
  phase_lower := by decide +kernel
  phase_upper := by decide +kernel
  accepted := by decide +kernel

def leaf0342 : Leaf 80 where
  rectangle := ⟨(6853/25600),(3433/12800),(577/800),(289/400)⟩
  data := momentData0002
  roots := ![2037904291253205921806,-3580354922423210846,226712264665551560,693743783889775776955,48374789710070687406]
  phase_lower := by decide +kernel
  phase_upper := by decide +kernel
  accepted := by decide +kernel

def leaf0343 : Leaf 80 where
  rectangle := ⟨(6853/25600),(3433/12800),(18/25),(577/800)⟩
  data := momentData0002
  roots := ![2116990585274171917342,-3547416586094635291,228921423842952582,693743783889775776955,48374789710070687406]
  phase_lower := by decide +kernel
  phase_upper := by decide +kernel
  accepted := by decide +kernel

def leaf0344 : Leaf 80 where
  rectangle := ⟨(171/640),(6853/25600),(577/800),(289/400)⟩
  data := momentData0002
  roots := ![2002488093299251963382,-3427423837695891213,220076104423625824,693743776591847726555,48374789705740352524]
  phase_lower := by decide +kernel
  phase_upper := by decide +kernel
  accepted := by decide +kernel

def leaf0345 : Leaf 80 where
  rectangle := ⟨(171/640),(6853/25600),(18/25),(577/800)⟩
  data := momentData0002
  roots := ![2081282725202302058182,-3395853722517538909,222196538369958117,693743776591847726555,48374789705740352524]
  phase_lower := by decide +kernel
  phase_upper := by decide +kernel
  accepted := by decide +kernel

def leaf0346 : Leaf 80 where
  rectangle := ⟨(421/1600),(171/640),(73/100),(37/50)⟩
  data := momentData0002
  roots := ![2672453939044829534457,-1813527768372717552,246622572347876041,693744301833469792419,48374790082644362698]
  phase_lower := by decide +kernel
  phase_upper := by decide +kernel
  accepted := by decide +kernel

def leaf0347 : Leaf 80 where
  rectangle := ⟨(1697/6400),(171/640),(29/40),(73/100)⟩
  data := momentData0002
  roots := ![2264783987149733889072,-2653027302525587866,227515834239640131,693744001058865916377,48374789867954374030]
  phase_lower := by decide +kernel
  phase_upper := by decide +kernel
  accepted := by decide +kernel

def leaf0348 : Leaf 80 where
  rectangle := ⟨(3407/12800),(171/640),(289/400),(29/40)⟩
  data := momentData0002
  roots := ![2065566789482322422306,-3068493982957645015,218127549674672238,693743847175480698322,48374789757481990233]
  phase_lower := by decide +kernel
  phase_upper := by decide +kernel
  accepted := by decide +kernel

def leaf0349 : Leaf 80 where
  rectangle := ⟨(6827/25600),(171/640),(577/800),(289/400)⟩
  data := momentData0002
  roots := ![1967138870703233487053,-3275073512521269827,213477544430895513,693743769347994743599,48374789701449878006]
  phase_lower := by decide +kernel
  phase_upper := by decide +kernel
  accepted := by decide +kernel

def leaf0350 : Leaf 80 where
  rectangle := ⟨(6827/25600),(171/640),(18/25),(577/800)⟩
  data := momentData0002
  roots := ![2045642393598288873921,-3244866429397614684,215509757344036927,693743769347994743599,48374789701449878006]
  phase_lower := by decide +kernel
  phase_upper := by decide +kernel
  accepted := by decide +kernel

def leaf0351 : Leaf 80 where
  rectangle := ⟨(3407/12800),(6827/25600),(577/800),(289/400)⟩
  data := momentData0002
  roots := ![1931856623465150492823,-3123302842078834796,206916442391378142,693743762157915450359,48374789697198963960]
  phase_lower := by decide +kernel
  phase_upper := by decide +kernel
  accepted := by decide +kernel

def leaf0352 : Leaf 80 where
  rectangle := ⟨(3407/12800),(6827/25600),(18/25),(577/800)⟩
  data := momentData0002
  roots := ![2010069590462132364562,-3094453611773107023,208860936555444129,693743762157915450359,48374789697198963960]
  phase_lower := by decide +kernel
  phase_upper := by decide +kernel
  accepted := by decide +kernel

def leaf0353 : Leaf 80 where
  rectangle := ⟨(1697/6400),(3407/12800),(289/400),(29/40)⟩
  data := momentData0002
  roots := ![1995549730970268115094,-2765339247054190936,205051891624072355,693743831668883031404,48374789747959561921]
  phase_lower := by decide +kernel
  phase_upper := by decide +kernel
  accepted := by decide +kernel

def leaf0354 : Leaf 80 where
  rectangle := ⟨(6801/25600),(3407/12800),(577/800),(289/400)⟩
  data := momentData0002
  roots := ![1896641351585002980691,-2972110721548074228,200392656278856108,693743755021309597422,48374789692987322993]
  phase_lower := by decide +kernel
  phase_upper := by decide +kernel
  accepted := by decide +kernel

def leaf0355 : Leaf 80 where
  rectangle := ⟨(6801/25600),(3407/12800),(18/25),(577/800)⟩
  data := momentData0002
  roots := ![1974564315793832530103,-2944614174682260332,202249932067838627,693743755021309597422,48374789692987322993]
  phase_lower := by decide +kernel
  phase_upper := by decide +kernel
  accepted := by decide +kernel

def leaf0356 : Leaf 80 where
  rectangle := ⟨(1697/6400),(6801/25600),(577/800),(289/400)⟩
  data := momentData0002
  roots := ![1861493055062790950653,-2821496046108476233,193906044336876683,693743747937878063695,48374789688814667709]
  phase_lower := by decide +kernel
  phase_upper := by decide +kernel
  accepted := by decide +kernel

def leaf0357 : Leaf 80 where
  rectangle := ⟨(1697/6400),(6801/25600),(18/25),(577/800)⟩
  data := momentData0002
  roots := ![1939126569593389370543,-2795347023163319017,195676600218283109,693743747937878063695,48374789688814667709]
  phase_lower := by decide +kernel
  phase_upper := by decide +kernel
  accepted := by decide +kernel

def leaf0358 : Leaf 80 where
  rectangle := ⟨(421/1600),(1697/6400),(29/40),(73/100)⟩
  data := momentData0002
  roots := ![2126935830484229811407,-2048354487118133655,201558429479570945,693743965619389906282,48374789844922344067]
  phase_lower := by decide +kernel
  phase_upper := by decide +kernel
  accepted := by decide +kernel

def leaf0359 : Leaf 80 where
  rectangle := ⟨(3381/12800),(1697/6400),(289/400),(29/40)⟩
  data := momentData0002
  roots := ![1925798159375674289741,-2464502338371573784,192124591325130987,693743816388450071425,48374789738609170435]
  phase_lower := by decide +kernel
  phase_upper := by decide +kernel
  accepted := by decide +kernel

def leaf0360 : Leaf 80 where
  rectangle := ⟨(271/1024),(1697/6400),(577/800),(289/400)⟩
  data := momentData0002
  roots := ![1826411733898514402713,-2671457710939528920,187456465078752016,693743740907322848555,48374789684680698220]
  phase_lower := by decide +kernel
  phase_upper := by decide +kernel
  accepted := by decide +kernel

def leaf0361 : Leaf 80 where
  rectangle := ⟨(271/1024),(1697/6400),(18/25),(577/800)⟩
  data := momentData0002
  roots := ![1903756351860802885884,-2646651062254527484,189140797617244048,693743740907322848555,48374789684680698220]
  phase_lower := by decide +kernel
  phase_upper := by decide +kernel
  accepted := by decide +kernel

def leaf0362 : Leaf 80 where
  rectangle := ⟨(3381/12800),(271/1024),(577/800),(289/400)⟩
  data := momentData0002
  roots := ![1791397388092173336868,-2521994611220720396,181043777287559144,693743733929347079698,48374789680585152121]
  phase_lower := by decide +kernel
  phase_upper := by decide +kernel
  accepted := by decide +kernel

def leaf0363 : Leaf 80 where
  rectangle := ⟨(3381/12800),(271/1024),(18/25),(577/800)⟩
  data := momentData0002
  roots := ![1868453662596073076125,-2498525196994130141,182642381148591707,693743733929347079698,48374789680585152121]
  phase_lower := by decide +kernel
  phase_upper := by decide +kernel
  accepted := by decide +kernel

def leaf0364 : Leaf 80 where
  rectangle := ⟨(421/1600),(3381/12800),(289/400),(29/40)⟩
  data := momentData0002
  roots := ![1856312074698540946244,-2165974362264206538,179344522347500996,693743801331699502634,48374789729428329186]
  phase_lower := by decide +kernel
  phase_upper := by decide +kernel
  accepted := by decide +kernel

def leaf0365 : Leaf 80 where
  rectangle := ⟨(6749/25600),(3381/12800),(577/800),(289/400)⟩
  data := momentData0002
  roots := ![1756450017643767753121,-2373105642131538771,174667840016139972,693743727003655000069,48374789676527717027]
  phase_lower := by decide +kernel
  phase_upper := by decide +kernel
  accepted := by decide +kernel

def leaf0366 : Leaf 80 where
  rectangle := ⟨(6749/25600),(3381/12800),(18/25),(577/800)⟩
  data := momentData0002
  roots := ![1833218501799199941267,-2350968332420371393,176181207969600132,693743727003655000069,48374789676527717027]
  phase_lower := by decide +kernel
  phase_upper := by decide +kernel
  accepted := by decide +kernel

def leaf0367 : Leaf 80 where
  rectangle := ⟨(421/1600),(6749/25600),(577/800),(289/400)⟩
  data := momentData0002
  roots := ![1721569622553297651472,-2224789698851472154,168328512587101291,693743720129951973085,48374789672508118040]
  phase_lower := by decide +kernel
  phase_upper := by decide +kernel
  accepted := by decide +kernel

def leaf0368 : Leaf 80 where
  rectangle := ⟨(421/1600),(6749/25600),(18/25),(577/800)⟩
  data := momentData0002
  roots := ![1798050869470183481311,-2203979373571495647,169757135510947156,693743720129951973085,48374789672508118040]
  phase_lower := by decide +kernel
  phase_upper := by decide +kernel
  accepted := by decide +kernel

def leaf0369 : Leaf 80 where
  rectangle := ⟨(829/3200),(421/1600),(37/50),(3/4)⟩
  data := momentData0002
  roots := ![1981298493739592789504,-706708249520623511,187155321275226457,693744213875221339941,48374790021375398878]
  phase_lower := by decide +kernel
  phase_upper := by decide +kernel
  accepted := by decide +kernel

def leaf0370 : Leaf 80 where
  rectangle := ⟨(829/3200),(421/1600),(3/4),(19/25)⟩
  data := momentData0002
  roots := ![2416433477334319254468,-799921276056611736,178380600468699607,693744213875221339941,48374790021375398878]
  phase_lower := by decide +kernel
  phase_upper := by decide +kernel
  accepted := by decide +kernel

def leaf0371 : Leaf 80 where
  rectangle := ⟨(51/200),(829/3200),(3/4),(19/25)⟩
  data := momentData0002
  roots := ![2511213172618444567427,5034608314088571669,142117940444121995,693744130663973273879,48374789964204267715]
  phase_lower := by decide +kernel
  phase_upper := by decide +kernel
  accepted := by decide +kernel

def leaf0372 : Leaf 80 where
  rectangle := ⟨(51/200),(829/3200),(37/50),(3/4)⟩
  data := momentData0002
  roots := ![2043051366201481710532,5206069283953012115,145537385315033247,693744130663973273879,48374789964204267715]
  phase_lower := by decide +kernel
  phase_upper := by decide +kernel
  accepted := by decide +kernel

def leaf0373 : Leaf 80 where
  rectangle := ⟨(829/3200),(421/1600),(73/100),(37/50)⟩
  data := momentData0002
  roots := ![2405468007345429018194,-611438227295274957,195541719231024982,693744213875221339941,48374790021375398878]
  phase_lower := by decide +kernel
  phase_upper := by decide +kernel
  accepted := by decide +kernel

def leaf0374 : Leaf 80 where
  rectangle := ⟨(1671/6400),(421/1600),(29/40),(73/100)⟩
  data := momentData0002
  roots := ![1990130245028734184785,-1452980505798837615,176187037756608563,693743931180955642233,48374789822694743702]
  phase_lower := by decide +kernel
  phase_upper := by decide +kernel
  accepted := by decide +kernel

def leaf0375 : Leaf 80 where
  rectangle := ⟨(671/2560),(421/1600),(289/400),(29/40)⟩
  data := momentData0002
  roots := ![1787091476938868084608,-1869746424086502177,166710562553363829,693743786496167321953,48374789720414551590]
  phase_lower := by decide +kernel
  phase_upper := by decide +kernel
  accepted := by decide +kernel

def leaf0376 : Leaf 80 where
  rectangle := ⟨(6723/25600),(421/1600),(577/800),(289/400)⟩
  data := momentData0002
  roots := ![1686756202820763031920,-2077045676560008653,162025654592814766,693743713307944476542,48374789668526067764]
  phase_lower := by decide +kernel
  phase_upper := by decide +kernel
  accepted := by decide +kernel

def leaf0377 : Leaf 80 where
  rectangle := ⟨(6723/25600),(421/1600),(18/25),(577/800)⟩
  data := momentData0002
  roots := ![1762950765609023696253,-2057557225485747310,163370021476714397,693743713307944476542,48374789668526067764]
  phase_lower := by decide +kernel
  phase_upper := by decide +kernel
  accepted := by decide +kernel

def leaf0378 : Leaf 80 where
  rectangle := ⟨(671/2560),(6723/25600),(577/800),(289/400)⟩
  data := momentData0002
  roots := ![1652009758446163894463,-1929872470436636377,155759125895416946,693743706537340101741,48374789664581291300]
  phase_lower := by decide +kernel
  phase_upper := by decide +kernel
  accepted := by decide +kernel

def leaf0379 : Leaf 80 where
  rectangle := ⟨(671/2560),(6723/25600),(18/25),(577/800)⟩
  data := momentData0002
  roots := ![1727918190215720586096,-1911700793201370786,157019723844387259,693743706537340101741,48374789664581291300]
  phase_lower := by decide +kernel
  phase_upper := by decide +kernel
  accepted := by decide +kernel

def leaf0380 : Leaf 80 where
  rectangle := ⟨(1671/6400),(671/2560),(289/400),(29/40)⟩
  data := momentData0002
  roots := ![1718136366096655704830,-1575809629192873681,154221594097429523,693743771879407772760,48374789711565426031]
  phase_lower := by decide +kernel
  phase_upper := by decide +kernel
  accepted := by decide +kernel

def leaf0381 : Leaf 80 where
  rectangle := ⟨(6697/25600),(671/2560),(577/800),(289/400)⟩
  data := momentData0002
  roots := ![1617330289429500239103,-1783268975660843434,149528786626809252,693743699817847551748,48374789660673501255]
  phase_lower := by decide +kernel
  phase_upper := by decide +kernel
  accepted := by decide +kernel

def leaf0382 : Leaf 80 where
  rectangle := ⟨(6697/25600),(671/2560),(18/25),(577/800)⟩
  data := momentData0002
  roots := ![1692953143290274150839,-1766408981756610485,150706100864854933,693743699817847551748,48374789660673501255]
  phase_lower := by decide +kernel
  phase_upper := by decide +kernel
  accepted := by decide +kernel

def leaf0383 : Leaf 80 where
  rectangle := ⟨(1671/6400),(6697/25600),(577/800),(289/400)⟩
  data := momentData0002
  roots := ![1582717795770772065841,-1637234087412117935,143334497188657990,693743693149176638776,48374789656802447720]
  phase_lower := by decide +kernel
  phase_upper := by decide +kernel
  accepted := by decide +kernel

end Erdos513.Certificates.ArithmeticA8Data
