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

def leaf0000 : Leaf 80 where
  rectangle := ⟨(1011/3200),(8/25),(3/5),(31/50)⟩
  data := momentData0000
  roots := ![2705524407484230723379,529628955102667304267,7923288642196739199,351896058897068591140,10712209745982275660]
  phase_lower := by decide +kernel
  phase_upper := by decide +kernel
  accepted := by decide +kernel

def leaf0001 : Leaf 80 where
  rectangle := ⟨(499/1600),(1011/3200),(3/5),(31/50)⟩
  data := momentData0000
  roots := ![2572632436396780150751,489345736296194216650,7263915150376137811,351894822237260379140,10712209525200085739]
  phase_lower := by decide +kernel
  phase_upper := by decide +kernel
  accepted := by decide +kernel

def leaf0002 : Leaf 80 where
  rectangle := ⟨(197/640),(499/1600),(61/100),(31/50)⟩
  data := momentData0000
  roots := ![2151134590599146976954,437768318411063069671,6183973912857646125,351893647575049317520,10712209318127905284]
  phase_lower := by decide +kernel
  phase_upper := by decide +kernel
  accepted := by decide +kernel

def leaf0003 : Leaf 80 where
  rectangle := ⟨(197/640),(499/1600),(3/5),(61/100)⟩
  data := momentData0000
  roots := ![1994823211250655766197,434080653687679606497,6305204093222248734,351893647575049317520,10712209318127905284]
  phase_lower := by decide +kernel
  phase_upper := by decide +kernel
  accepted := by decide +kernel

def leaf0004 : Leaf 80 where
  rectangle := ⟨(243/800),(197/640),(61/100),(31/50)⟩
  data := momentData0000
  roots := ![2020046985255187225438,400565523959014637060,5615151847259494814,351892532549505746760,10712209124075965639]
  phase_lower := by decide +kernel
  phase_upper := by decide +kernel
  accepted := by decide +kernel

def leaf0005 : Leaf 80 where
  rectangle := ⟨(243/800),(197/640),(3/5),(61/100)⟩
  data := momentData0000
  roots := ![1867892013511078408336,397191466007257379168,5725105574798762333,351892532549505746760,10712209124075965639]
  phase_lower := by decide +kernel
  phase_upper := by decide +kernel
  accepted := by decide +kernel

def leaf0006 : Leaf 80 where
  rectangle := ⟨(959/3200),(243/800),(61/100),(31/50)⟩
  data := momentData0000
  roots := ![1890667028405289559950,364331692187818354414,5068385844099371916,351891474860419372499,10712208942380962535]
  phase_lower := by decide +kernel
  phase_upper := by decide +kernel
  accepted := by decide +kernel

def leaf0007 : Leaf 80 where
  rectangle := ⟨(959/3200),(243/800),(3/5),(61/100)⟩
  data := momentData0000
  roots := ![1742613738523403477641,361263070162453771096,5167501407612522113,351891474860419372499,10712208942380962535]
  phase_lower := by decide +kernel
  phase_upper := by decide +kernel
  accepted := by decide +kernel

def leaf0008 : Leaf 80 where
  rectangle := ⟨(473/1600),(959/3200),(61/100),(31/50)⟩
  data := momentData0000
  roots := ![1762994720049453980490,329054037371257505909,4543098257353869380,351890472267507606940,10712208772405266115]
  phase_lower := by decide +kernel
  phase_upper := by decide +kernel
  accepted := by decide +kernel

def leaf0009 : Leaf 80 where
  rectangle := ⟨(473/1600),(959/3200),(3/5),(61/100)⟩
  data := momentData0000
  roots := ![1618988386287630974113,326282788281842483332,4631802438746496090,351890472267507606940,10712208772405266115]
  phase_lower := by decide +kernel
  phase_upper := by decide +kernel
  accepted := by decide +kernel

def leaf0010 : Leaf 80 where
  rectangle := ⟨(933/3200),(473/1600),(61/100),(31/50)⟩
  data := momentData0000
  roots := ![1637030060187680487057,294719773783115375722,4038719106039389267,351889522589623959842,10712208613536130959]
  phase_lower := by decide +kernel
  phase_upper := by decide +kernel
  accepted := by decide +kernel

def leaf0011 : Leaf 80 where
  rectangle := ⟨(933/3200),(473/1600),(3/5),(61/100)⟩
  data := momentData0000
  roots := ![1497015956803760897750,292237942493997216926,4117427333398147147,351889522589623959842,10712208613536130959]
  phase_lower := by decide +kernel
  phase_upper := by decide +kernel
  accepted := by decide +kernel

def leaf0012 : Leaf 80 where
  rectangle := ⟨(23/80),(933/3200),(61/100),(31/50)⟩
  data := momentData0000
  roots := ![1512773048819969079651,261316115697175248022,3554686074212143746,351888623703966496725,10712208465185413957]
  phase_lower := by decide +kernel
  phase_upper := by decide +kernel
  accepted := by decide +kernel

def leaf0013 : Leaf 80 where
  rectangle := ⟨(23/80),(933/3200),(3/5),(61/100)⟩
  data := momentData0000
  roots := ![1376696450071793248557,259115854927491672924,3623802574879433033,351888623703966496725,10712208465185413957]
  phase_lower := by decide +kernel
  phase_upper := by decide +kernel
  accepted := by decide +kernel

def leaf0014 : Leaf 80 where
  rectangle := ⟨(907/3200),(23/80),(61/100),(31/50)⟩
  data := momentData0000
  roots := ![1390223685946319758270,228830277387220406991,3090444510968155096,351887773545286334942,10712208326788389336]
  phase_lower := by decide +kernel
  phase_upper := by decide +kernel
  accepted := by decide +kernel

def leaf0015 : Leaf 80 where
  rectangle := ⟨(907/3200),(23/80),(3/5),(61/100)⟩
  data := momentData0000
  roots := ![1258029866091728026529,226903847710899552381,3150362464616806373,351887773545286334942,10712208326788389336]
  phase_lower := by decide +kernel
  phase_upper := by decide +kernel
  accepted := by decide +kernel

def leaf0016 : Leaf 80 where
  rectangle := ⟨(447/1600),(907/3200),(61/100),(31/50)⟩
  data := momentData0000
  roots := ![1269381971566732522919,197249473127034136798,2645447430443255713,351886970105096192288,10712208197803353677]
  phase_lower := by decide +kernel
  phase_upper := by decide +kernel
  accepted := by decide +kernel

def leaf0017 : Leaf 80 where
  rectangle := ⟨(447/1600),(907/3200),(3/5),(61/100)⟩
  data := momentData0000
  roots := ![1141016204863565231669,195589242972794556341,2696549122151214660,351886970105096192288,10712208197803353677]
  phase_lower := by decide +kernel
  phase_upper := by decide +kernel
  accepted := by decide +kernel

def leaf0018 : Leaf 80 where
  rectangle := ⟨(881/3200),(447/1600),(61/100),(31/50)⟩
  data := momentData0000
  roots := ![1150247905681207373596,166560917190399721619,2219155511813088097,351886211430878971348,10712208077711400212]
  phase_lower := by decide +kernel
  phase_upper := by decide +kernel
  accepted := by decide +kernel

def leaf0019 : Leaf 80 where
  rectangle := ⟨(881/3200),(447/1600),(3/5),(61/100)⟩
  data := momentData0000
  roots := ![1025655466387304863977,165159362841750385855,2261812485138100256,351886211430878971348,10712208077711400212]
  phase_lower := by decide +kernel
  phase_upper := by decide +kernel
  accepted := by decide +kernel

def leaf0020 : Leaf 80 where
  rectangle := ⟨(217/800),(881/3200),(61/100),(31/50)⟩
  data := momentData0000
  roots := ![1032821488289744310298,136751823851100445631,1811037099293104865,351885495625296413687,10712207966014951714]
  phase_lower := by decide +kernel
  phase_upper := by decide +kernel
  accepted := by decide +kernel

def leaf0021 : Leaf 80 where
  rectangle := ⟨(217/800),(881/3200),(3/5),(61/100)⟩
  data := momentData0000
  roots := ![911947650662946923449,135601529446340741976,1845610309347400395,351885495625296413687,10712207966014951714]
  phase_lower := by decide +kernel
  phase_upper := by decide +kernel
  accepted := by decide +kernel

def leaf0022 : Leaf 80 where
  rectangle := ⟨(171/640),(217/800),(61/100),(31/50)⟩
  data := momentData0000
  roots := ![917102719392343333028,107809407382919593008,1420568202138568740,351884820845397754408,10712207862237816930]
  phase_lower := by decide +kernel
  phase_upper := by decide +kernel
  accepted := by decide +kernel

def leaf0023 : Leaf 80 where
  rectangle := ⟨(171/640),(217/800),(3/5),(61/100)⟩
  data := momentData0000
  roots := ![799892757690491410090,106903064915139325749,1447408168663547178,351884820845397754408,10712207862237816930]
  phase_lower := by decide +kernel
  phase_upper := by decide +kernel
  accepted := by decide +kernel

def leaf0024 : Leaf 80 where
  rectangle := ⟨(421/1600),(171/640),(61/100),(31/50)⟩
  data := momentData0000
  roots := ![803091598989004441786,79720882059640447923,1047232494644552560,351884185301828451323,10712207765924287747]
  phase_lower := by decide +kernel
  phase_upper := by decide +kernel
  accepted := by decide +kernel

def leaf0025 : Leaf 80 where
  rectangle := ⟨(421/1600),(171/640),(3/5),(61/100)⟩
  data := momentData0000
  roots := ![690504852347164276377,79051291376719838226,1066679455085467581,351884185301828451323,10712207765924287747]
  phase_lower := by decide +kernel
  phase_upper := by decide +kernel
  accepted := by decide +kernel

def leaf0026 : Leaf 80 where
  rectangle := ⟨(1671/6400),(421/1600),(61/100),(31/50)⟩
  data := momentData0000
  roots := ![663689802116643613837,52270545674486083192,675119941541494234,351883587251849686801,10712207667296271652]
  phase_lower := by decide +kernel
  phase_upper := by decide +kernel
  accepted := by decide +kernel

def leaf0027 : Leaf 80 where
  rectangle := ⟨(829/3200),(1671/6400),(61/100),(31/50)⟩
  data := momentData0000
  roots := ![608390076416680771829,38961411938704430364,503199736732018416,351883301764135837154,10712207625517194305]
  phase_lower := by decide +kernel
  phase_upper := by decide +kernel
  accepted := by decide +kernel

def leaf0028 : Leaf 80 where
  rectangle := ⟨(829/3200),(421/1600),(3/5),(61/100)⟩
  data := momentData0000
  roots := ![602442683437128932871,52033530959655980456,702905378726583445,351883587258038923308,10712207676638744202]
  phase_lower := by decide +kernel
  phase_upper := by decide +kernel
  accepted := by decide +kernel

def leaf0029 : Leaf 80 where
  rectangle := ⟨(329/1280),(829/3200),(61/100),(31/50)⟩
  data := momentData0000
  roots := ![553517262840233451327,25857735155189556435,335242796988567964,351883025023681843755,10712207585329428240]
  phase_lower := by decide +kernel
  phase_upper := by decide +kernel
  accepted := by decide +kernel

def leaf0030 : Leaf 80 where
  rectangle := ⟨(51/200),(329/1280),(123/200),(31/50)⟩
  data := momentData0000
  roots := ![347752515755936641806,12864169147953978316,166013500400710987,351882756827918139254,10712207546683937991]
  phase_lower := by decide +kernel
  phase_upper := by decide +kernel
  accepted := by decide +kernel

def leaf0031 : Leaf 80 where
  rectangle := ⟨(51/200),(329/1280),(61/100),(123/200)⟩
  data := momentData0000
  roots := ![290262608865902017099,12787638246804916894,167453608229306068,351882756827918139254,10712207546683937991]
  phase_lower := by decide +kernel
  phase_upper := by decide +kernel
  accepted := by decide +kernel

def leaf0032 : Leaf 80 where
  rectangle := ⟨(51/200),(829/3200),(3/5),(61/100)⟩
  data := momentData0000
  roots := ![548173632039977011874,25916915675143571475,355662241810307963,351883025029493343589,10712207593964751647]
  phase_lower := by decide +kernel
  phase_upper := by decide +kernel
  accepted := by decide +kernel

def leaf0033 : Leaf 80 where
  rectangle := ⟨(1619/6400),(51/200),(123/200),(31/50)⟩
  data := momentData0000
  roots := ![293417015361095669775,3471610396845091198,169175335978328701,351882496977427123074,10712207509533098778]
  phase_lower := by decide +kernel
  phase_upper := by decide +kernel
  accepted := by decide +kernel

def leaf0034 : Leaf 80 where
  rectangle := ⟨(1619/6400),(51/200),(61/100),(123/200)⟩
  data := momentData0000
  roots := ![236774350456329189542,3482927749958286058,168950006263554883,351882496977427123074,10712207509533098778]
  phase_lower := by decide +kernel
  phase_upper := by decide +kernel
  accepted := by decide +kernel

def leaf0035 : Leaf 80 where
  rectangle := ⟨(803/3200),(1619/6400),(123/200),(31/50)⟩
  data := momentData0000
  roots := ![239510931839694549356,2643989336853343023,322686371264864271,351882245275918431729,10712207473830188662]
  phase_lower := by decide +kernel
  phase_upper := by decide +kernel
  accepted := by decide +kernel

def leaf0036 : Leaf 80 where
  rectangle := ⟨(803/3200),(1619/6400),(61/100),(123/200)⟩
  data := momentData0000
  roots := ![183911137520011920367,2924759346838749285,321835940198062096,351882245275918431729,10712207473830188662]
  phase_lower := by decide +kernel
  phase_upper := by decide +kernel
  accepted := by decide +kernel

def leaf0037 : Leaf 80 where
  rectangle := ⟨(803/3200),(51/200),(3/5),(61/100)⟩
  data := momentData0000
  roots := ![503135234466521704195,7098481007676710395,335809767050438692,351882496982878445545,10712207517504665762]
  phase_lower := by decide +kernel
  phase_upper := by decide +kernel
  accepted := by decide +kernel

def leaf0038 : Leaf 80 where
  rectangle := ⟨(1593/6400),(803/3200),(123/200),(31/50)⟩
  data := momentData0000
  roots := ![186034265191733280549,1831035090224680519,473931028326272156,351882001530204222280,10712207439529896388]
  phase_lower := by decide +kernel
  phase_upper := by decide +kernel
  accepted := by decide +kernel

def leaf0039 : Leaf 80 where
  rectangle := ⟨(1593/6400),(803/3200),(61/100),(123/200)⟩
  data := momentData0000
  roots := ![146808849001262333311,2376986201910315085,472444977334256037,351882001530204222280,10712207439529896388]
  phase_lower := by decide +kernel
  phase_upper := by decide +kernel
  accepted := by decide +kernel

def leaf0040 : Leaf 80 where
  rectangle := ⟨(79/320),(1593/6400),(123/200),(31/50)⟩
  data := momentData0000
  roots := ![132987015417211863352,1030690464139380229,621531302713099701,351881765550174441490,10712207406587587828]
  phase_lower := by decide +kernel
  phase_upper := by decide +kernel
  accepted := by decide +kernel

def leaf0041 : Leaf 80 where
  rectangle := ⟨(79/320),(1593/6400),(61/100),(123/200)⟩
  data := momentData0000
  roots := ![123763284255395637381,1837562495430529678,619410649588590986,351881765550174441490,10712207406587587828]
  phase_lower := by decide +kernel
  phase_upper := by decide +kernel
  accepted := by decide +kernel

def leaf0042 : Leaf 80 where
  rectangle := ⟨(79/320),(803/3200),(3/5),(61/100)⟩
  data := momentData0000
  roots := ![458786979434518648574,7133292372151037735,635870393813699630,351882001535312375492,10712207446879237562]
  phase_lower := by decide +kernel
  phase_upper := by decide +kernel
  accepted := by decide +kernel

def leaf0043 : Leaf 80 where
  rectangle := ⟨(1567/6400),(79/320),(123/200),(31/50)⟩
  data := momentData0000
  roots := ![80369182516130297765,242857053947463498,765532062827907259,351881537148772111688,10712207374960039544]
  phase_lower := by decide +kernel
  phase_upper := by decide +kernel
  accepted := by decide +kernel

def leaf0044 : Leaf 80 where
  rectangle := ⟨(1567/6400),(79/320),(61/100),(123/200)⟩
  data := momentData0000
  roots := ![100902249375011477775,1306424321007505750,762792193579727838,351881537148772111688,10712207374960039544]
  phase_lower := by decide +kernel
  phase_upper := by decide +kernel
  accepted := by decide +kernel

def leaf0045 : Leaf 80 where
  rectangle := ⟨(777/3200),(1567/6400),(123/200),(31/50)⟩
  data := momentData0000
  roots := ![28180766488488583789,-54852354869950504,905992310499992282,351881316141968605924,10712207344604930933]
  phase_lower := by decide +kernel
  phase_upper := by decide +kernel
  accepted := by decide +kernel

def leaf0046 : Leaf 80 where
  rectangle := ⟨(777/3200),(1567/6400),(61/100),(123/200)⟩
  data := momentData0000
  roots := ![78225744360109854498,783507772249355987,902648360409760095,351881316141968605924,10712207344604930933]
  phase_lower := by decide +kernel
  phase_upper := by decide +kernel
  accepted := by decide +kernel

def leaf0047 : Leaf 80 where
  rectangle := ⟨(777/3200),(79/320),(3/5),(61/100)⟩
  data := momentData0000
  roots := ![415128866943967845005,7167317427877218304,923924465935116438,351881537153553557670,10712207381726597708]
  phase_lower := by decide +kernel
  phase_upper := by decide +kernel
  accepted := by decide +kernel

def leaf0048 : Leaf 80 where
  rectangle := ⟨(1541/6400),(777/3200),(123/200),(31/50)⟩
  data := momentData0000
  roots := ![-1933105866728819157,-133449870714628660,1042970559982315758,351881102348738931372,10712207315480900661]
  phase_lower := by decide +kernel
  phase_upper := by decide +kernel
  accepted := by decide +kernel

def leaf0049 : Leaf 80 where
  rectangle := ⟨(1541/6400),(777/3200),(61/100),(123/200)⟩
  data := momentData0000
  roots := ![55733769210690767549,268748942764193075,1039037415664213871,351881102348738931372,10712207315480900661]
  phase_lower := by decide +kernel
  phase_upper := by decide +kernel
  accepted := by decide +kernel

def leaf0050 : Leaf 80 where
  rectangle := ⟨(191/800),(1541/6400),(123/200),(31/50)⟩
  data := momentData0000
  roots := ![-12875362688050110081,-210789177130622258,1176524837951502209,351880895591037003871,10712207287547715940]
  phase_lower := by decide +kernel
  phase_upper := by decide +kernel
  accepted := by decide +kernel

def leaf0051 : Leaf 80 where
  rectangle := ⟨(191/800),(1541/6400),(61/100),(123/200)⟩
  data := momentData0000
  roots := ![33426323926754216924,-24504600500780098,1172017139412047899,351880895591037003871,10712207287547715940]
  phase_lower := by decide +kernel
  phase_upper := by decide +kernel
  accepted := by decide +kernel

def leaf0052 : Leaf 80 where
  rectangle := ⟨(191/800),(777/3200),(3/5),(61/100)⟩
  data := momentData0000
  roots := ![372160896994869293490,7196662219219243214,1197869615613426509,351881102353209599806,10712207321702256510]
  phase_lower := by decide +kernel
  phase_upper := by decide +kernel
  accepted := by decide +kernel

def leaf0053 : Leaf 80 where
  rectangle := ⟨(303/1280),(191/800),(123/200),(31/50)⟩
  data := momentData0000
  roots := ![-23727027448684120488,-286880409484559652,1306712683507839700,351880695693770925704,10712207260766103252]
  phase_lower := by decide +kernel
  phase_upper := by decide +kernel
  accepted := by decide +kernel

def leaf0054 : Leaf 80 where
  rectangle := ⟨(303/1280),(191/800),(61/100),(123/200)⟩
  data := momentData0000
  roots := ![11303408508300202626,-75862434260473172,1301644826205653517,351880695693770925704,10712207260766103252]
  phase_lower := by decide +kernel
  phase_upper := by decide +kernel
  accepted := by decide +kernel

def leaf0055 : Leaf 80 where
  rectangle := ⟨(3017/12800),(303/1280),(123/200),(31/50)⟩
  data := momentData0000
  roots := ![-43653757842193654573,-518070234249825956,1368748688568746885,351880502482708616301,10712207232272649893]
  phase_lower := by decide +kernel
  phase_upper := by decide +kernel
  accepted := by decide +kernel

def leaf0056 : Leaf 80 where
  rectangle := ⟨(751/3200),(3017/12800),(123/200),(31/50)⟩
  data := momentData0000
  roots := ![-48960742847032170422,-553688547739721087,1431800985553383019,351880408333344530397,10712207219904704505]
  phase_lower := by decide +kernel
  phase_upper := by decide +kernel
  accepted := by decide +kernel

def leaf0057 : Leaf 80 where
  rectangle := ⟨(751/3200),(303/1280),(61/100),(123/200)⟩
  data := momentData0000
  roots := ![-4985145489689660318,-126399795292856932,1427977285080854677,351880502484778271811,10712207235097804770]
  phase_lower := by decide +kernel
  phase_upper := by decide +kernel
  accepted := by decide +kernel

def leaf0058 : Leaf 80 where
  rectangle := ⟨(751/3200),(191/800),(3/5),(61/100)⟩
  data := momentData0000
  roots := ![329883069587222994030,7221464634402384062,1458174243266052703,351880695697946213906,10712207266477975375]
  phase_lower := by decide +kernel
  phase_upper := by decide +kernel
  accepted := by decide +kernel

def leaf0059 : Leaf 80 where
  rectangle := ⟨(2991/12800),(751/3200),(247/400),(31/50)⟩
  data := momentData0000
  roots := ![-102032028537542185362,-759573892439296646,1476707310610959733,351880315792802293759,10712207207800162602]
  phase_lower := by decide +kernel
  phase_upper := by decide +kernel
  accepted := by decide +kernel

def leaf0060 : Leaf 80 where
  rectangle := ⟨(2991/12800),(751/3200),(123/200),(247/400)⟩
  data := momentData0000
  roots := ![-87754504663204830117,-631172099164046501,1473907747594769873,351880315792802293759,10712207207800162602]
  phase_lower := by decide +kernel
  phase_upper := by decide +kernel
  accepted := by decide +kernel

def leaf0061 : Leaf 80 where
  rectangle := ⟨(1489/6400),(2991/12800),(247/400),(31/50)⟩
  data := momentData0000
  roots := ![-107335402646585472227,-802337647747432742,1537426125120388147,351880224840374516043,10712207195954397131]
  phase_lower := by decide +kernel
  phase_upper := by decide +kernel
  accepted := by decide +kernel

def leaf0062 : Leaf 80 where
  rectangle := ⟨(1489/6400),(2991/12800),(123/200),(247/400)⟩
  data := momentData0000
  roots := ![-92940607439650146591,-668078258912565256,1534505147807717594,351880224840374516043,10712207195954397131]
  phase_lower := by decide +kernel
  phase_upper := by decide +kernel
  accepted := by decide +kernel

def leaf0063 : Leaf 80 where
  rectangle := ⟨(1489/6400),(751/3200),(61/100),(123/200)⟩
  data := momentData0000
  roots := ![-15182265343200101712,-176123265753467870,1551070839556907944,351880315794801370780,10712207210505409080]
  phase_lower := by decide +kernel
  phase_upper := by decide +kernel
  accepted := by decide +kernel

end Erdos513.Certificates.ArithmeticA8Data
