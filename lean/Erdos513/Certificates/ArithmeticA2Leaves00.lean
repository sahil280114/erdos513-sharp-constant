import Erdos513.Certificates.ArithmeticA2Moments00

/- Original A2 integer rows with proposed endpoint enclosures. All proof
fields below are checked in the Lean kernel; no external computation is trusted. -/
set_option maxHeartbeats 0
set_option maxRecDepth 300000
set_option Elab.async false

namespace Erdos513.Certificates.ArithmeticA2Data
open ArithmeticA2Certificate ArithmeticRows EndpointInterval

def leaf0000 : Leaf 80 where
  rectangle := ⟨(8/25),(17/50),(15/16),1⟩
  data := momentData0001
  roots := ![5203742622754939335244,113385298016809909339670,41585984835367506645550,188823610124768093107,4891066762350211546868]
  phase_lower := by decide +kernel
  phase_upper := by decide +kernel
  accepted := by decide +kernel

def leaf0001 : Leaf 80 where
  rectangle := ⟨(8/25),(17/50),(7/8),(15/16)⟩
  data := momentData0001
  roots := ![5203742622754939335244,113385298016809909339670,41585984835367506645550,188823610124768093107,4891066762350211546868]
  phase_lower := by decide +kernel
  phase_upper := by decide +kernel
  accepted := by decide +kernel

def leaf0002 : Leaf 80 where
  rectangle := ⟨(33/100),(17/50),(13/16),(7/8)⟩
  data := momentData0001
  roots := ![3931950056739614931951,112929161941173181614746,41552529912003597250051,176399059858379418913,4891066762350211546868]
  phase_lower := by decide +kernel
  phase_upper := by decide +kernel
  accepted := by decide +kernel

def leaf0003 : Leaf 80 where
  rectangle := ⟨(8/25),(33/100),(13/16),(7/8)⟩
  data := momentData0001
  roots := ![3701105646493620131968,106654711456916981193947,38011573750500885426291,162819898010139105729,4212178833520570587155]
  phase_lower := by decide +kernel
  phase_upper := by decide +kernel
  accepted := by decide +kernel

def leaf0004 : Leaf 80 where
  rectangle := ⟨(33/100),(17/50),(25/32),(13/16)⟩
  data := momentData0003
  roots := ![2668792249587895183991,113141391128090201859120,41390735506296709901748,366014627567027280842,4933028101059654337836]
  phase_lower := by decide +kernel
  phase_upper := by decide +kernel
  accepted := by decide +kernel

def leaf0005 : Leaf 80 where
  rectangle := ⟨(67/200),(17/50),(49/64),(25/32)⟩
  data := momentData0003
  roots := ![2009336093172192189567,112900113057566257974853,41369787488985466256422,358680642872769717870,4933028101059654337836]
  phase_lower := by decide +kernel
  phase_upper := by decide +kernel
  accepted := by decide +kernel

def leaf0006 : Leaf 80 where
  rectangle := ⟨(27/80),(17/50),(3/4),(49/64)⟩
  data := momentData0005
  roots := ![963081139983055719106,104331882736781243075214,36132981093766604003279,3181611042897905361686,3492901354757068536527]
  phase_lower := by decide +kernel
  phase_upper := by decide +kernel
  accepted := by decide +kernel

def leaf0007 : Leaf 80 where
  rectangle := ⟨(67/200),(27/80),(3/4),(49/64)⟩
  data := momentData0005
  roots := ![947478261237232206154,102872186028136298666302,35346018924811985814981,3088257657408225721945,3366191427988460203624]
  phase_lower := by decide +kernel
  phase_upper := by decide +kernel
  accepted := by decide +kernel

def leaf0008 : Leaf 80 where
  rectangle := ⟨(33/100),(67/200),(49/64),(25/32)⟩
  data := momentData0002
  roots := ![1941540958802331527238,109945658315363688286840,39607235728046691441249,427963040311622740601,4565407478729280945992]
  phase_lower := by decide +kernel
  phase_upper := by decide +kernel
  accepted := by decide +kernel

def leaf0009 : Leaf 80 where
  rectangle := ⟨(33/100),(67/200),(3/4),(49/64)⟩
  data := momentData0006
  roots := ![1277234361214589503358,106301077899989965153826,37358441189551273153983,1538661877410230462238,3948735073108339010920]
  phase_lower := by decide +kernel
  phase_upper := by decide +kernel
  accepted := by decide +kernel

def leaf0010 : Leaf 80 where
  rectangle := ⟨(8/25),(33/100),(25/32),(13/16)⟩
  data := momentData0007
  roots := ![2495732580303778205612,107154423736079523674291,37869068720007726191154,392555468877623643174,4231346161426660559833]
  phase_lower := by decide +kernel
  phase_upper := by decide +kernel
  accepted := by decide +kernel

def leaf0011 : Leaf 80 where
  rectangle := ⟨(13/40),(33/100),(49/64),(25/32)⟩
  data := momentData0007
  roots := ![1878817737547828220614,106940064345345341044060,37853568606725928659465,389843276492424249634,4231328115719633001009]
  phase_lower := by decide +kernel
  phase_upper := by decide +kernel
  accepted := by decide +kernel

def leaf0012 : Leaf 80 where
  rectangle := ⟨(13/40),(33/100),(3/4),(49/64)⟩
  data := momentData0008
  roots := ![1262702690126470002748,106937165698224483047716,37834384188751849161934,418172056358996145093,4238030983701316512594]
  phase_lower := by decide +kernel
  phase_upper := by decide +kernel
  accepted := by decide +kernel

def leaf0013 : Leaf 80 where
  rectangle := ⟨(8/25),(13/40),(49/64),(25/32)⟩
  data := momentData0007
  roots := ![1822915239717129297849,103851939279562686292391,36167374010491656846826,367880738780029281707,3920083467411326485722]
  phase_lower := by decide +kernel
  phase_upper := by decide +kernel
  accepted := by decide +kernel

def leaf0014 : Leaf 80 where
  rectangle := ⟨(8/25),(13/40),(3/4),(49/64)⟩
  data := momentData0009
  roots := ![1217190768965404842496,104211209119851873040371,36157051173410946810082,505891689690246958145,3916684949395887994914]
  phase_lower := by decide +kernel
  phase_upper := by decide +kernel
  accepted := by decide +kernel

def leaf0015 : Leaf 80 where
  rectangle := ⟨(27/80),(17/50),(95/128),(3/4)⟩
  data := momentData0012
  roots := ![875793098040590280058,89226173666224134338078,27446547111511597839592,7500439532165680366704,1908420692040816671368]
  phase_lower := by decide +kernel
  phase_upper := by decide +kernel
  accepted := by decide +kernel

def leaf0016 : Leaf 80 where
  rectangle := ⟨(27/80),(17/50),(47/64),(95/128)⟩
  data := momentData0012
  roots := ![875793098040590280058,89226173666224134338078,27446547111511597839592,7500439532165680366704,1908420692040816671368]
  phase_lower := by decide +kernel
  phase_upper := by decide +kernel
  accepted := by decide +kernel

def leaf0017 : Leaf 80 where
  rectangle := ⟨(67/200),(27/80),(95/128),(3/4)⟩
  data := momentData0012
  roots := ![862477978313752112191,87978465559106944652062,26848358984510396616615,7281745195278506722782,1839063801485146968430]
  phase_lower := by decide +kernel
  phase_upper := by decide +kernel
  accepted := by decide +kernel

def leaf0018 : Leaf 80 where
  rectangle := ⟨(67/200),(27/80),(47/64),(95/128)⟩
  data := momentData0012
  roots := ![862477978313752112191,87978465559106944652062,26848358984510396616615,7281745195278506722782,1839063801485146968430]
  phase_lower := by decide +kernel
  phase_upper := by decide +kernel
  accepted := by decide +kernel

def leaf0019 : Leaf 80 where
  rectangle := ⟨(271/800),(17/50),(93/128),(47/64)⟩
  data := momentData0014
  roots := ![408419322587952834425,77442515499434234326349,22988847107468480951894,9826545924996156026397,1386614764993674214180]
  phase_lower := by decide +kernel
  phase_upper := by decide +kernel
  accepted := by decide +kernel

def leaf0020 : Leaf 80 where
  rectangle := ⟨(27/80),(271/800),(93/128),(47/64)⟩
  data := momentData0014
  roots := ![407553547444383483577,76901505431857837359985,22738231003428280010215,9682767466783522290429,1361178064119683365646]
  phase_lower := by decide +kernel
  phase_upper := by decide +kernel
  accepted := by decide +kernel

def leaf0021 : Leaf 80 where
  rectangle := ⟨(271/800),(17/50),(185/256),(93/128)⟩
  data := momentData0015
  roots := ![389003192592851910718,70146775512305829023074,22363952102638904293619,10920688438035356382912,1100543337173401450502]
  phase_lower := by decide +kernel
  phase_upper := by decide +kernel
  accepted := by decide +kernel

def leaf0022 : Leaf 80 where
  rectangle := ⟨(271/800),(17/50),(23/32),(185/256)⟩
  data := momentData0015
  roots := ![389003192592851910718,70146775512305829023074,22363952102638904293619,10920688438035356382912,1100543337173401450502]
  phase_lower := by decide +kernel
  phase_upper := by decide +kernel
  accepted := by decide +kernel

def leaf0023 : Leaf 80 where
  rectangle := ⟨(27/80),(271/800),(185/256),(93/128)⟩
  data := momentData0015
  roots := ![387285107967840893243,69658032968867379275387,22120459762851756554831,10761037076260065583050,1080349403899857681452]
  phase_lower := by decide +kernel
  phase_upper := by decide +kernel
  accepted := by decide +kernel

def leaf0024 : Leaf 80 where
  rectangle := ⟨(27/80),(271/800),(23/32),(185/256)⟩
  data := momentData0015
  roots := ![387285107967840893243,69658032968867379275387,22120459762851756554831,10761037076260065583050,1080349403899857681452]
  phase_lower := by decide +kernel
  phase_upper := by decide +kernel
  accepted := by decide +kernel

def leaf0025 : Leaf 80 where
  rectangle := ⟨(269/800),(27/80),(93/128),(47/64)⟩
  data := momentData0016
  roots := ![411102753190884223134,79023100073994276244163,24053277119754021889263,8915387172974151582643,1180977913967745859936]
  phase_lower := by decide +kernel
  phase_upper := by decide +kernel
  accepted := by decide +kernel

def leaf0026 : Leaf 80 where
  rectangle := ⟨(67/200),(269/800),(93/128),(47/64)⟩
  data := momentData0016
  roots := ![410773549158482752813,78466810331964028681022,23788577995748706477697,8783943615504427110621,1159146238082462930373]
  phase_lower := by decide +kernel
  phase_upper := by decide +kernel
  accepted := by decide +kernel

def leaf0027 : Leaf 80 where
  rectangle := ⟨(269/800),(27/80),(185/256),(93/128)⟩
  data := momentData0017
  roots := ![387648097730968765322,71508662907858376051440,21488695903794958726365,10387799417682997266210,1235523570692099817771]
  phase_lower := by decide +kernel
  phase_upper := by decide +kernel
  accepted := by decide +kernel

def leaf0028 : Leaf 80 where
  rectangle := ⟨(269/800),(27/80),(23/32),(185/256)⟩
  data := momentData0017
  roots := ![387648097730968765322,71508662907858376051440,21488695903794958726365,10387799417682997266210,1235523570692099817771]
  phase_lower := by decide +kernel
  phase_upper := by decide +kernel
  accepted := by decide +kernel

def leaf0029 : Leaf 80 where
  rectangle := ⟨(67/200),(269/800),(185/256),(93/128)⟩
  data := momentData0017
  roots := ![385470486638630703095,71005213396622143960406,21253056746154237806098,10234770950844420617689,1212691195338521661398]
  phase_lower := by decide +kernel
  phase_upper := by decide +kernel
  accepted := by decide +kernel

def leaf0030 : Leaf 80 where
  rectangle := ⟨(67/200),(269/800),(23/32),(185/256)⟩
  data := momentData0017
  roots := ![385470486638630703095,71005213396622143960406,21253056746154237806098,10234770950844420617689,1212691195338521661398]
  phase_lower := by decide +kernel
  phase_upper := by decide +kernel
  accepted := by decide +kernel

def leaf0031 : Leaf 80 where
  rectangle := ⟨(133/400),(67/200),(95/128),(3/4)⟩
  data := momentData0018
  roots := ![861413476888881944489,89574893354487078437375,27081952862635445924295,6526824864899073235696,2079266574764487531703]
  phase_lower := by decide +kernel
  phase_upper := by decide +kernel
  accepted := by decide +kernel

def leaf0032 : Leaf 80 where
  rectangle := ⟨(133/400),(67/200),(47/64),(95/128)⟩
  data := momentData0018
  roots := ![861413476888881944489,89574893354487078437375,27081952862635445924295,6526824864899073235696,2079266574764487531703]
  phase_lower := by decide +kernel
  phase_upper := by decide +kernel
  accepted := by decide +kernel

def leaf0033 : Leaf 80 where
  rectangle := ⟨(33/100),(133/400),(95/128),(3/4)⟩
  data := momentData0018
  roots := ![848362497074081887370,88299963474553763926584,26482849967956939071432,6333641354071395640526,2002662561365877210261]
  phase_lower := by decide +kernel
  phase_upper := by decide +kernel
  accepted := by decide +kernel

def leaf0034 : Leaf 80 where
  rectangle := ⟨(33/100),(133/400),(47/64),(95/128)⟩
  data := momentData0018
  roots := ![848362497074081887370,88299963474553763926584,26482849967956939071432,6333641354071395640526,2002662561365877210261]
  phase_lower := by decide +kernel
  phase_upper := by decide +kernel
  accepted := by decide +kernel

def leaf0035 : Leaf 80 where
  rectangle := ⟨(267/800),(67/200),(93/128),(47/64)⟩
  data := momentData0020
  roots := ![412362338452144754074,81501295302155102733964,23952976228777471127157,8149285691851933539591,1453801492520876828036]
  phase_lower := by decide +kernel
  phase_upper := by decide +kernel
  accepted := by decide +kernel

def leaf0036 : Leaf 80 where
  rectangle := ⟨(133/400),(267/800),(93/128),(47/64)⟩
  data := momentData0020
  roots := ![410013739756818318123,80921530139496677799085,23687377757153908836180,8028192674517368354663,1426771461588717849069]
  phase_lower := by decide +kernel
  phase_upper := by decide +kernel
  accepted := by decide +kernel

def leaf0037 : Leaf 80 where
  rectangle := ⟨(267/800),(67/200),(185/256),(93/128)⟩
  data := momentData0021
  roots := ![387757318723118881493,72471338016666738590446,21950971370786994790525,9683908752475300431296,1045372659993524795140]
  phase_lower := by decide +kernel
  phase_upper := by decide +kernel
  accepted := by decide +kernel

def leaf0038 : Leaf 80 where
  rectangle := ⟨(267/800),(67/200),(23/32),(185/256)⟩
  data := momentData0021
  roots := ![387757318723118881493,72471338016666738590446,21950971370786994790525,9683908752475300431296,1045372659993524795140]
  phase_lower := by decide +kernel
  phase_upper := by decide +kernel
  accepted := by decide +kernel

def leaf0039 : Leaf 80 where
  rectangle := ⟨(133/400),(267/800),(185/256),(93/128)⟩
  data := momentData0021
  roots := ![386386108408522852429,71957048939267342340709,21708000488663469435916,9540176858619543314370,1025903638526578286532]
  phase_lower := by decide +kernel
  phase_upper := by decide +kernel
  accepted := by decide +kernel

def leaf0040 : Leaf 80 where
  rectangle := ⟨(133/400),(267/800),(23/32),(185/256)⟩
  data := momentData0021
  roots := ![386386108408522852429,71957048939267342340709,21708000488663469435916,9540176858619543314370,1025903638526578286532]
  phase_lower := by decide +kernel
  phase_upper := by decide +kernel
  accepted := by decide +kernel

def leaf0041 : Leaf 80 where
  rectangle := ⟨(53/160),(133/400),(93/128),(47/64)⟩
  data := momentData0022
  roots := ![413364462519606128719,82702090328543202118417,24891248518149873326341,7340071590314047925494,1361516425414228291924]
  phase_lower := by decide +kernel
  phase_upper := by decide +kernel
  accepted := by decide +kernel

def leaf0042 : Leaf 80 where
  rectangle := ⟨(33/100),(53/160),(93/128),(47/64)⟩
  data := momentData0022
  roots := ![411886938680666667156,82109021098164618548995,24612849457821378017759,7230147449367782291506,1336016969817995256940]
  phase_lower := by decide +kernel
  phase_upper := by decide +kernel
  accepted := by decide +kernel

def leaf0043 : Leaf 80 where
  rectangle := ⟨(53/160),(133/400),(185/256),(93/128)⟩
  data := momentData0023
  roots := ![388674386551501681795,74834947419653999797899,21586219604217237516542,8949843929863856646906,1227216609507081343915]
  phase_lower := by decide +kernel
  phase_upper := by decide +kernel
  accepted := by decide +kernel

def leaf0044 : Leaf 80 where
  rectangle := ⟨(53/160),(133/400),(23/32),(185/256)⟩
  data := momentData0023
  roots := ![388674386551501681795,74834947419653999797899,21586219604217237516542,8949843929863856646906,1227216609507081343915]
  phase_lower := by decide +kernel
  phase_upper := by decide +kernel
  accepted := by decide +kernel

def leaf0045 : Leaf 80 where
  rectangle := ⟨(33/100),(53/160),(185/256),(93/128)⟩
  data := momentData0023
  roots := ![388710457377004280371,74298432061556082268525,21345415680120631181003,8815958502460709844467,1204213668618208965104]
  phase_lower := by decide +kernel
  phase_upper := by decide +kernel
  accepted := by decide +kernel

def leaf0046 : Leaf 80 where
  rectangle := ⟨(33/100),(53/160),(23/32),(185/256)⟩
  data := momentData0023
  roots := ![388710457377004280371,74298432061556082268525,21345415680120631181003,8815958502460709844467,1204213668618208965104]
  phase_lower := by decide +kernel
  phase_upper := by decide +kernel
  accepted := by decide +kernel

def leaf0047 : Leaf 80 where
  rectangle := ⟨(271/800),(17/50),(183/256),(23/32)⟩
  data := momentData0026
  roots := ![381648000131140893563,65806927326599969513225,23203181898550521702700,11301405682825722863800,908709192188620620393]
  phase_lower := by decide +kernel
  phase_upper := by decide +kernel
  accepted := by decide +kernel

def leaf0048 : Leaf 80 where
  rectangle := ⟨(271/800),(17/50),(91/128),(183/256)⟩
  data := momentData0026
  roots := ![381648000131140893563,65806927326599969513225,23203181898550521702700,11301405682825722863800,908709192188620620393]
  phase_lower := by decide +kernel
  phase_upper := by decide +kernel
  accepted := by decide +kernel

def leaf0049 : Leaf 80 where
  rectangle := ⟨(27/80),(271/800),(183/256),(23/32)⟩
  data := momentData0026
  roots := ![379568352916117808595,65350247503646805572682,22950338090314355906586,11136264646043205566796,892084992624029710840]
  phase_lower := by decide +kernel
  phase_upper := by decide +kernel
  accepted := by decide +kernel

def leaf0050 : Leaf 80 where
  rectangle := ⟨(27/80),(271/800),(91/128),(183/256)⟩
  data := momentData0026
  roots := ![379568352916117808595,65350247503646805572682,22950338090314355906586,11136264646043205566796,892084992624029710840]
  phase_lower := by decide +kernel
  phase_upper := by decide +kernel
  accepted := by decide +kernel

def leaf0051 : Leaf 80 where
  rectangle := ⟨(271/800),(17/50),(181/256),(91/128)⟩
  data := momentData0027
  roots := ![349911123129356451908,55249332370650660504909,22435195659536735759301,12683577194794085398442,1378016547840902080868]
  phase_lower := by decide +kernel
  phase_upper := by decide +kernel
  accepted := by decide +kernel

def leaf0052 : Leaf 80 where
  rectangle := ⟨(271/800),(17/50),(45/64),(181/256)⟩
  data := momentData0027
  roots := ![349911123129356451908,55249332370650660504909,22435195659536735759301,12683577194794085398442,1378016547840902080868]
  phase_lower := by decide +kernel
  phase_upper := by decide +kernel
  accepted := by decide +kernel

def leaf0053 : Leaf 80 where
  rectangle := ⟨(27/80),(271/800),(181/256),(91/128)⟩
  data := momentData0027
  roots := ![347860542983119473342,54866485049891156234711,22192004522547710067881,12498340760972031837239,1352839589478669111101]
  phase_lower := by decide +kernel
  phase_upper := by decide +kernel
  accepted := by decide +kernel

def leaf0054 : Leaf 80 where
  rectangle := ⟨(27/80),(271/800),(45/64),(181/256)⟩
  data := momentData0027
  roots := ![347860542983119473342,54866485049891156234711,22192004522547710067881,12498340760972031837239,1352839589478669111101]
  phase_lower := by decide +kernel
  phase_upper := by decide +kernel
  accepted := by decide +kernel

def leaf0055 : Leaf 80 where
  rectangle := ⟨(269/800),(27/80),(183/256),(23/32)⟩
  data := momentData0028
  roots := ![380785383500616094871,67735534259219536439915,21983310197029942023183,10743531282716048627742,1030152390482213734318]
  phase_lower := by decide +kernel
  phase_upper := by decide +kernel
  accepted := by decide +kernel

def leaf0056 : Leaf 80 where
  rectangle := ⟨(269/800),(27/80),(91/128),(183/256)⟩
  data := momentData0028
  roots := ![380785383500616094871,67735534259219536439915,21983310197029942023183,10743531282716048627742,1030152390482213734318]
  phase_lower := by decide +kernel
  phase_upper := by decide +kernel
  accepted := by decide +kernel

def leaf0057 : Leaf 80 where
  rectangle := ⟨(67/200),(269/800),(183/256),(23/32)⟩
  data := momentData0028
  roots := ![379130829428405806137,67260176318947192046451,21742127617132029712194,10585322105376825479118,1011124324476885914460]
  phase_lower := by decide +kernel
  phase_upper := by decide +kernel
  accepted := by decide +kernel

def leaf0058 : Leaf 80 where
  rectangle := ⟨(67/200),(269/800),(91/128),(183/256)⟩
  data := momentData0028
  roots := ![379130829428405806137,67260176318947192046451,21742127617132029712194,10585322105376825479118,1011124324476885914460]
  phase_lower := by decide +kernel
  phase_upper := by decide +kernel
  accepted := by decide +kernel

def leaf0059 : Leaf 80 where
  rectangle := ⟨(269/800),(27/80),(181/256),(91/128)⟩
  data := momentData0029
  roots := ![357501420862639578562,58380888825746596903619,22709884072679443744728,11756562554354872740686,1086162059316317007835]
  phase_lower := by decide +kernel
  phase_upper := by decide +kernel
  accepted := by decide +kernel

def leaf0060 : Leaf 80 where
  rectangle := ⟨(269/800),(27/80),(45/64),(181/256)⟩
  data := momentData0029
  roots := ![357501420862639578562,58380888825746596903619,22709884072679443744728,11756562554354872740686,1086162059316317007835]
  phase_lower := by decide +kernel
  phase_upper := by decide +kernel
  accepted := by decide +kernel

def leaf0061 : Leaf 80 where
  rectangle := ⟨(67/200),(269/800),(181/256),(91/128)⟩
  data := momentData0029
  roots := ![354813301805585774387,57973407301767023753600,22460949609739157665065,11583576279126819433379,1066199531790868812770]
  phase_lower := by decide +kernel
  phase_upper := by decide +kernel
  accepted := by decide +kernel

def leaf0062 : Leaf 80 where
  rectangle := ⟨(67/200),(269/800),(45/64),(181/256)⟩
  data := momentData0029
  roots := ![354813301805585774387,57973407301767023753600,22460949609739157665065,11583576279126819433379,1066199531790868812770]
  phase_lower := by decide +kernel
  phase_upper := by decide +kernel
  accepted := by decide +kernel

def leaf0063 : Leaf 80 where
  rectangle := ⟨(271/800),(17/50),(179/256),(45/64)⟩
  data := momentData0031
  roots := ![340658754269189196973,50780892350137042589897,23671090540795616096025,12952927760046785584488,1407126696703230682606]
  phase_lower := by decide +kernel
  phase_upper := by decide +kernel
  accepted := by decide +kernel

end Erdos513.Certificates.ArithmeticA2Data
