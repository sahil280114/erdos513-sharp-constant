import Erdos513.Certificates.ArithmeticA5Moments00
import Erdos513.Certificates.ArithmeticA5Moments01

/- Original A5 integer rows with proposed endpoint enclosures. All proof
fields below are checked in the Lean kernel; no external computation is trusted. -/
set_option maxHeartbeats 0
set_option maxRecDepth 300000
set_option Elab.async false

namespace Erdos513.Certificates.ArithmeticA5Data
open ArithmeticA5Certificate ArithmeticRows EndpointInterval
open ArithmeticGroupedMoments

def leaf0000 : Leaf 80 where
  rectangle := ⟨(1/10),(3/25),(19/20),1⟩
  data := momentData0001
  roots := ![6186927282009146261044,23186146722918334293,14782069984152342,1213782225409286005654,53649194266425435970]
  phase_lower := by decide +kernel
  phase_upper := by decide +kernel
  accepted := by decide +kernel

def leaf0001 : Leaf 80 where
  rectangle := ⟨(11/100),(3/25),(9/10),(19/20)⟩
  data := momentData0002
  roots := ![6507940533874951049740,892419878059542574299,42451040449866986,1211301333958337915664,53433451008087087837]
  phase_lower := by decide +kernel
  phase_upper := by decide +kernel
  accepted := by decide +kernel

def leaf0002 : Leaf 80 where
  rectangle := ⟨(1/10),(11/100),(9/10),(19/20)⟩
  data := momentData0001
  roots := ![9034362363494031014717,1772942667883316079344,12927410087266408,1213782131024255751904,53649194222157704516]
  phase_lower := by decide +kernel
  phase_upper := by decide +kernel
  accepted := by decide +kernel

def leaf0003 : Leaf 80 where
  rectangle := ⟨(11/100),(3/25),(7/8),(9/10)⟩
  data := momentData0003
  roots := ![5706188841359349451719,0,3704051132460702380598,625387124107827633139,41286010556010022034]
  phase_lower := by decide +kernel
  phase_upper := by decide +kernel
  accepted := by decide +kernel

def leaf0004 : Leaf 80 where
  rectangle := ⟨(11/100),(3/25),(17/20),(7/8)⟩
  data := momentData0003
  roots := ![3489165001016879824529,113924513415880630360,3704051132460702380598,625387124107827633139,41286010556010022034]
  phase_lower := by decide +kernel
  phase_upper := by decide +kernel
  accepted := by decide +kernel

def leaf0005 : Leaf 80 where
  rectangle := ⟨(1/10),(11/100),(17/20),(7/8)⟩
  data := momentData0003
  roots := ![3899898160159928574348,120707090777319835106,3704041934753171269480,625387106515493178960,41286010546995333951]
  phase_lower := by decide +kernel
  phase_upper := by decide +kernel
  accepted := by decide +kernel

def leaf0006 : Leaf 80 where
  rectangle := ⟨(1/10),(11/100),(7/8),(9/10)⟩
  data := momentData0003
  roots := ![6194472413517838549408,0,3704041934753171269480,625387106515493178960,41286010546995333951]
  phase_lower := by decide +kernel
  phase_upper := by decide +kernel
  accepted := by decide +kernel

def leaf0007 : Leaf 80 where
  rectangle := ⟨(11/100),(3/25),(33/40),(17/20)⟩
  data := momentData0004
  roots := ![3837224462076271624923,157229427074482851450,4201076275212165194834,537397061111743864293,38675190118974777520]
  phase_lower := by decide +kernel
  phase_upper := by decide +kernel
  accepted := by decide +kernel

def leaf0008 : Leaf 80 where
  rectangle := ⟨(23/200),(3/25),(4/5),(33/40)⟩
  data := momentData0005
  roots := ![3499100069386261023765,790166420792544666173,5065851226547647872430,362285830102673676174,32959669015428378368]
  phase_lower := by decide +kernel
  phase_upper := by decide +kernel
  accepted := by decide +kernel

def leaf0009 : Leaf 80 where
  rectangle := ⟨(11/100),(23/200),(4/5),(33/40)⟩
  data := momentData0004
  roots := ![4626971185714485954598,1201784912504248015250,4201071280808428382428,537397046926194918274,38675190113814885550]
  phase_lower := by decide +kernel
  phase_upper := by decide +kernel
  accepted := by decide +kernel

def leaf0010 : Leaf 80 where
  rectangle := ⟨(1/10),(11/100),(33/40),(17/20)⟩
  data := momentData0005
  roots := ![5342145405721243981815,0,5065843722537746188982,362285890352250684514,32959669043259553334]
  phase_lower := by decide +kernel
  phase_upper := by decide +kernel
  accepted := by decide +kernel

def leaf0011 : Leaf 80 where
  rectangle := ⟨(1/10),(11/100),(4/5),(33/40)⟩
  data := momentData0005
  roots := ![3612663054899109358941,797708404265445685584,5065843722537746188982,362285890352250684514,32959669043259553334]
  phase_lower := by decide +kernel
  phase_upper := by decide +kernel
  accepted := by decide +kernel

def leaf0012 : Leaf 80 where
  rectangle := ⟨(23/200),(3/25),(63/80),(4/5)⟩
  data := momentData0008
  roots := ![1949999931248131653615,122068117864731379737,6115577339433885955862,175276731879002380619,25816784606206835406]
  phase_lower := by decide +kernel
  phase_upper := by decide +kernel
  accepted := by decide +kernel

def leaf0013 : Leaf 80 where
  rectangle := ⟨(23/200),(3/25),(31/40),(63/80)⟩
  data := momentData0008
  roots := ![2400296244275297910239,695069541587844891617,6115577339433885955862,175276731879002380619,25816784606206835406]
  phase_lower := by decide +kernel
  phase_upper := by decide +kernel
  accepted := by decide +kernel

def leaf0014 : Leaf 80 where
  rectangle := ⟨(11/100),(23/200),(31/40),(63/80)⟩
  data := momentData0007
  roots := ![1974655469875662642659,155124413566731930568,6316448402355983670626,95624859425717205864,22610399277881714031]
  phase_lower := by decide +kernel
  phase_upper := by decide +kernel
  accepted := by decide +kernel

def leaf0015 : Leaf 80 where
  rectangle := ⟨(11/100),(23/200),(63/80),(4/5)⟩
  data := momentData0007
  roots := ![3044137056727475218999,0,6316448402355983670626,95624859425717205864,22610399277881714031]
  phase_lower := by decide +kernel
  phase_upper := by decide +kernel
  accepted := by decide +kernel

def leaf0016 : Leaf 80 where
  rectangle := ⟨(23/200),(3/25),(61/80),(31/40)⟩
  data := momentData0009
  roots := ![2001983190164305115479,146426676226847370019,6553975451882171327819,74499380233393149087,22260586189288999651]
  phase_lower := by decide +kernel
  phase_upper := by decide +kernel
  accepted := by decide +kernel

def leaf0017 : Leaf 80 where
  rectangle := ⟨(23/200),(3/25),(3/4),(61/80)⟩
  data := momentData0009
  roots := ![2446693766445328144647,733545772791195477592,6553975451882171327819,74499380233393149087,22260586189288999651]
  phase_lower := by decide +kernel
  phase_upper := by decide +kernel
  accepted := by decide +kernel

def leaf0018 : Leaf 80 where
  rectangle := ⟨(11/100),(23/200),(61/80),(31/40)⟩
  data := momentData0009
  roots := ![2092929380436618818847,146220584674975359911,6553973942541797922716,74499421451786146262,22260586208901512387]
  phase_lower := by decide +kernel
  phase_upper := by decide +kernel
  accepted := by decide +kernel

def leaf0019 : Leaf 80 where
  rectangle := ⟨(11/100),(23/200),(3/4),(61/80)⟩
  data := momentData0009
  roots := ![2217100796807877040679,732997156211593431634,6553973942541797922716,74499421451786146262,22260586208901512387]
  phase_lower := by decide +kernel
  phase_upper := by decide +kernel
  accepted := by decide +kernel

def leaf0020 : Leaf 80 where
  rectangle := ⟨(1/10),(11/100),(31/40),(4/5)⟩
  data := momentData0007
  roots := ![4026679730370036400174,302712819994059205228,6316448032866369097612,95624923029301907092,22610399305164565261]
  phase_lower := by decide +kernel
  phase_upper := by decide +kernel
  accepted := by decide +kernel

def leaf0021 : Leaf 80 where
  rectangle := ⟨(21/200),(11/100),(61/80),(31/40)⟩
  data := momentData0009
  roots := ![2194717061013438516421,146017187790854379680,6553972605570807381026,74499455819893570999,22260586224528720901]
  phase_lower := by decide +kernel
  phase_upper := by decide +kernel
  accepted := by decide +kernel

def leaf0022 : Leaf 80 where
  rectangle := ⟨(21/200),(11/100),(3/4),(61/80)⟩
  data := momentData0009
  roots := ![1997138411078574005241,732480302611475365477,6553972605570807381026,74499455819893570999,22260586224528720901]
  phase_lower := by decide +kernel
  phase_upper := by decide +kernel
  accepted := by decide +kernel

def leaf0023 : Leaf 80 where
  rectangle := ⟨(1/10),(21/200),(3/4),(31/40)⟩
  data := momentData0009
  roots := ![3354369124830570939053,878472218510301020591,6553971427439102457982,74499484229428527698,22260586236846650012]
  phase_lower := by decide +kernel
  phase_upper := by decide +kernel
  accepted := by decide +kernel

def leaf0024 : Leaf 80 where
  rectangle := ⟨(23/200),(3/25),(59/80),(3/4)⟩
  data := momentData0011
  roots := ![2032722467351950803221,198065860930230517904,6669062032467414759409,1611385213857820,19491508234636634638]
  phase_lower := by decide +kernel
  phase_upper := by decide +kernel
  accepted := by decide +kernel

def leaf0025 : Leaf 80 where
  rectangle := ⟨(23/200),(3/25),(29/40),(59/80)⟩
  data := momentData0011
  roots := ![2472954648370899922537,900053835323009188715,6669062032467414759409,1611385213857820,19491508234636634638]
  phase_lower := by decide +kernel
  phase_upper := by decide +kernel
  accepted := by decide +kernel

def leaf0026 : Leaf 80 where
  rectangle := ⟨(11/100),(23/200),(59/80),(3/4)⟩
  data := momentData0011
  roots := ![2069708471503079466113,196144174624844209814,6669062390670161073720,1649191207095902,19491508256196335000]
  phase_lower := by decide +kernel
  phase_upper := by decide +kernel
  accepted := by decide +kernel

def leaf0027 : Leaf 80 where
  rectangle := ⟨(11/100),(23/200),(29/40),(59/80)⟩
  data := momentData0011
  roots := ![2202379006778710555789,897790997991769282649,6669062390670161073720,1649191207095902,19491508256196335000]
  phase_lower := by decide +kernel
  phase_upper := by decide +kernel
  accepted := by decide +kernel

def leaf0028 : Leaf 80 where
  rectangle := ⟨(23/200),(3/25),(57/80),(29/40)⟩
  data := momentData0012
  roots := ![1885475789733846431850,212479876839335532095,5866143641720123136744,48919864552293020934,17963540812095277488]
  phase_lower := by decide +kernel
  phase_upper := by decide +kernel
  accepted := by decide +kernel

def leaf0029 : Leaf 80 where
  rectangle := ⟨(23/200),(3/25),(7/10),(57/80)⟩
  data := momentData0012
  roots := ![2287943834976023638789,893483159791313598820,5866143641720123136744,48919864552293020934,17963540812095277488]
  phase_lower := by decide +kernel
  phase_upper := by decide +kernel
  accepted := by decide +kernel

def leaf0030 : Leaf 80 where
  rectangle := ⟨(11/100),(23/200),(57/80),(29/40)⟩
  data := momentData0012
  roots := ![1853575656005065898475,208426070083009429659,5866150252125116224965,48919877340672886768,17963540833603723961]
  phase_lower := by decide +kernel
  phase_upper := by decide +kernel
  accepted := by decide +kernel

def leaf0031 : Leaf 80 where
  rectangle := ⟨(11/100),(23/200),(7/10),(57/80)⟩
  data := momentData0012
  roots := ![1995810401981396233784,889108243136848113686,5866150252125116224965,48919877340672886768,17963540833603723961]
  phase_lower := by decide +kernel
  phase_upper := by decide +kernel
  accepted := by decide +kernel

def leaf0032 : Leaf 80 where
  rectangle := ⟨(21/200),(11/100),(59/80),(3/4)⟩
  data := momentData0011
  roots := ![2121744488125041644738,194371339943589353832,6669062690049101893398,1680870287212446,19491508273375026231]
  phase_lower := by decide +kernel
  phase_upper := by decide +kernel
  accepted := by decide +kernel

def leaf0033 : Leaf 80 where
  rectangle := ⟨(21/200),(11/100),(29/40),(59/80)⟩
  data := momentData0011
  roots := ![1943117874525107608331,895705957007822005935,6669062690049101893398,1680870287212446,19491508273375026231]
  phase_lower := by decide +kernel
  phase_upper := by decide +kernel
  accepted := by decide +kernel

def leaf0034 : Leaf 80 where
  rectangle := ⟨(1/10),(21/200),(59/80),(3/4)⟩
  data := momentData0013
  roots := ![1983116422070176936813,207654481014873726812,6562596051713002727892,21663294978195900544,19687412741465704621]
  phase_lower := by decide +kernel
  phase_upper := by decide +kernel
  accepted := by decide +kernel

def leaf0035 : Leaf 80 where
  rectangle := ⟨(1/10),(21/200),(29/40),(59/80)⟩
  data := momentData0013
  roots := ![2411746597406363271123,948175019376500487744,6562596051713002727892,21663294978195900544,19687412741465704621]
  phase_lower := by decide +kernel
  phase_upper := by decide +kernel
  accepted := by decide +kernel

def leaf0036 : Leaf 80 where
  rectangle := ⟨(21/200),(11/100),(57/80),(29/40)⟩
  data := momentData0012
  roots := ![1839661326258355032390,204702593269275178446,5866156016928471684598,48919887919946903816,17963540850741580547]
  phase_lower := by decide +kernel
  phase_upper := by decide +kernel
  accepted := by decide +kernel

def leaf0037 : Leaf 80 where
  rectangle := ⟨(21/200),(11/100),(7/10),(57/80)⟩
  data := momentData0012
  roots := ![1715957917889038238177,885090855032740422333,5866156016928471684598,48919887919946903816,17963540850741580547]
  phase_lower := by decide +kernel
  phase_upper := by decide +kernel
  accepted := by decide +kernel

def leaf0038 : Leaf 80 where
  rectangle := ⟨(1/10),(21/200),(57/80),(29/40)⟩
  data := momentData0012
  roots := ![1826076196734168842655,201295430121573965763,5866161011502841850309,48919896588594842780,17963540864250211501]
  phase_lower := by decide +kernel
  phase_upper := by decide +kernel
  accepted := by decide +kernel

def leaf0039 : Leaf 80 where
  rectangle := ⟨(1/10),(21/200),(7/10),(57/80)⟩
  data := momentData0012
  roots := ![1448751178532609714545,881415775017538591579,5866161011502841850309,48919896588594842780,17963540864250211501]
  phase_lower := by decide +kernel
  phase_upper := by decide +kernel
  accepted := by decide +kernel

def leaf0040 : Leaf 80 where
  rectangle := ⟨(23/200),(3/25),(11/16),(7/10)⟩
  data := momentData0016
  roots := ![1536713506323682451947,144474520039655546955,4309142062125497389872,159064242013712037783,15526206940266520506]
  phase_lower := by decide +kernel
  phase_upper := by decide +kernel
  accepted := by decide +kernel

def leaf0041 : Leaf 80 where
  rectangle := ⟨(23/200),(3/25),(27/40),(11/16)⟩
  data := momentData0016
  roots := ![1861191224140104978570,570924005390968681782,4309142062125497389872,159064242013712037783,15526206940266520506]
  phase_lower := by decide +kernel
  phase_upper := by decide +kernel
  accepted := by decide +kernel

def leaf0042 : Leaf 80 where
  rectangle := ⟨(11/100),(23/200),(11/16),(7/10)⟩
  data := momentData0016
  roots := ![1459668386956567931794,138696498405596939764,4309157687067014198951,159064238880985079111,15526206950604816382]
  phase_lower := by decide +kernel
  phase_upper := by decide +kernel
  accepted := by decide +kernel

def leaf0043 : Leaf 80 where
  rectangle := ⟨(11/100),(23/200),(27/40),(11/16)⟩
  data := momentData0016
  roots := ![1585568779361361842071,564872974360660916382,4309157687067014198951,159064238880985079111,15526206950604816382]
  phase_lower := by decide +kernel
  phase_upper := by decide +kernel
  accepted := by decide +kernel

def leaf0044 : Leaf 80 where
  rectangle := ⟨(23/200),(3/25),(53/80),(27/40)⟩
  data := momentData0014
  roots := ![1129779782885278058231,14714617289983578014,879539727098492755738,355117509439623847408,11807450090781851854]
  phase_lower := by decide +kernel
  phase_upper := by decide +kernel
  accepted := by decide +kernel

def leaf0045 : Leaf 80 where
  rectangle := ⟨(23/200),(3/25),(13/20),(53/80)⟩
  data := momentData0014
  roots := ![871682935376064745078,14862721153180546647,879539727098492755738,355117509439623847408,11807450090781851854]
  phase_lower := by decide +kernel
  phase_upper := by decide +kernel
  accepted := by decide +kernel

def leaf0046 : Leaf 80 where
  rectangle := ⟨(11/100),(23/200),(53/80),(27/40)⟩
  data := momentData0017
  roots := ![969989876016989739141,54701696482674745961,2149319123024776339125,296716639132002895118,13198448612672935226]
  phase_lower := by decide +kernel
  phase_upper := by decide +kernel
  accepted := by decide +kernel

def leaf0047 : Leaf 80 where
  rectangle := ⟨(11/100),(23/200),(13/20),(53/80)⟩
  data := momentData0017
  roots := ![1172386339532530942894,202594993725580075716,2149319123024776339125,296716639132002895118,13198448612672935226]
  phase_lower := by decide +kernel
  phase_upper := by decide +kernel
  accepted := by decide +kernel

def leaf0048 : Leaf 80 where
  rectangle := ⟨(21/200),(11/100),(11/16),(7/10)⟩
  data := momentData0016
  roots := ![1400475190935895631479,133395819754774835827,4309171320527445591585,159064236172157737093,15526206958842314345]
  phase_lower := by decide +kernel
  phase_upper := by decide +kernel
  accepted := by decide +kernel

def leaf0049 : Leaf 80 where
  rectangle := ⟨(21/200),(11/100),(27/40),(11/16)⟩
  data := momentData0016
  roots := ![1321570259070212965860,559322364247044860284,4309171320527445591585,159064236172157737093,15526206958842314345]
  phase_lower := by decide +kernel
  phase_upper := by decide +kernel
  accepted := by decide +kernel

def leaf0050 : Leaf 80 where
  rectangle := ⟨(1/10),(21/200),(11/16),(7/10)⟩
  data := momentData0016
  roots := ![1343711042219758340810,128551913749758591890,4309183139376026377112,159064233844666477487,15526206965335395933]
  phase_lower := by decide +kernel
  phase_upper := by decide +kernel
  accepted := by decide +kernel

def leaf0051 : Leaf 80 where
  rectangle := ⟨(1/10),(21/200),(27/40),(11/16)⟩
  data := momentData0016
  roots := ![1069195663266658349933,554250585135603961545,4309183139376026377112,159064233844666477487,15526206965335395933]
  phase_lower := by decide +kernel
  phase_upper := by decide +kernel
  accepted := by decide +kernel

def leaf0052 : Leaf 80 where
  rectangle := ⟨(21/200),(11/100),(53/80),(27/40)⟩
  data := momentData0017
  roots := ![868396092990689717741,48166127776317930073,2149339418813826370774,296716634641548801476,13198448602166226588]
  phase_lower := by decide +kernel
  phase_upper := by decide +kernel
  accepted := by decide +kernel

def leaf0053 : Leaf 80 where
  rectangle := ⟨(21/200),(11/100),(13/20),(53/80)⟩
  data := momentData0017
  roots := ![953678896989154273345,195905008588375832224,2149339418813826370774,296716634641548801476,13198448602166226588]
  phase_lower := by decide +kernel
  phase_upper := by decide +kernel
  accepted := by decide +kernel

def leaf0054 : Leaf 80 where
  rectangle := ⟨(1/10),(21/200),(53/80),(27/40)⟩
  data := momentData0017
  roots := ![781666998655948402562,42196683702618378274,2149357013240159643474,296716630893561275837,13198448593794484583]
  phase_lower := by decide +kernel
  phase_upper := by decide +kernel
  accepted := by decide +kernel

def leaf0055 : Leaf 80 where
  rectangle := ⟨(1/10),(21/200),(13/20),(53/80)⟩
  data := momentData0017
  roots := ![744632419321428869494,189794817300558935330,2149357013240159643474,296716630893561275837,13198448593794484583]
  phase_lower := by decide +kernel
  phase_upper := by decide +kernel
  accepted := by decide +kernel

def leaf0056 : Leaf 80 where
  rectangle := ⟨(23/200),(3/25),(51/80),(13/20)⟩
  data := momentData0019
  roots := ![617863913033313671861,4691121045285334690,683971836320356599937,337242837014162672450,11082265834900306235]
  phase_lower := by decide +kernel
  phase_upper := by decide +kernel
  accepted := by decide +kernel

def leaf0057 : Leaf 80 where
  rectangle := ⟨(23/200),(3/25),(5/8),(51/80)⟩
  data := momentData0019
  roots := ![742549881796064686767,4584802491400295965,683971836320356599937,337242837014162672450,11082265834900306235]
  phase_lower := by decide +kernel
  phase_upper := by decide +kernel
  accepted := by decide +kernel

def leaf0058 : Leaf 80 where
  rectangle := ⟨(11/100),(23/200),(51/80),(13/20)⟩
  data := momentData0020
  roots := ![603584042299485788843,4288464602464766329,864996419134185611971,324049582587196734964,10864741602091625866]
  phase_lower := by decide +kernel
  phase_upper := by decide +kernel
  accepted := by decide +kernel

def leaf0059 : Leaf 80 where
  rectangle := ⟨(11/100),(23/200),(5/8),(51/80)⟩
  data := momentData0020
  roots := ![726658124621159650617,4205890431731085171,864996419134185611971,324049582587196734964,10864741602091625866]
  phase_lower := by decide +kernel
  phase_upper := by decide +kernel
  accepted := by decide +kernel

def leaf0060 : Leaf 80 where
  rectangle := ⟨(23/200),(3/25),(49/80),(5/8)⟩
  data := momentData0021
  roots := ![617406600014845681459,4528274340285147847,455083856811362774285,349654324588779728092,11206099986881954116]
  phase_lower := by decide +kernel
  phase_upper := by decide +kernel
  accepted := by decide +kernel

def leaf0061 : Leaf 80 where
  rectangle := ⟨(23/200),(3/25),(3/5),(49/80)⟩
  data := momentData0021
  roots := ![737813566630386932996,4383144376277503742,455083856811362774285,349654324588779728092,11206099986881954116]
  phase_lower := by decide +kernel
  phase_upper := by decide +kernel
  accepted := by decide +kernel

def leaf0062 : Leaf 80 where
  rectangle := ⟨(11/100),(23/200),(3/5),(49/80)⟩
  data := momentData0021
  roots := ![571700507033343427452,9894166561621394777,455083822710687839454,349654332005469091392,11206099970144425143]
  phase_lower := by decide +kernel
  phase_upper := by decide +kernel
  accepted := by decide +kernel

def leaf0063 : Leaf 80 where
  rectangle := ⟨(11/100),(23/200),(49/80),(5/8)⟩
  data := momentData0021
  roots := ![478548903240909434992,10104781117170462368,455083822710687839454,349654332005469091392,11206099970144425143]
  phase_lower := by decide +kernel
  phase_upper := by decide +kernel
  accepted := by decide +kernel

end Erdos513.Certificates.ArithmeticA5Data
