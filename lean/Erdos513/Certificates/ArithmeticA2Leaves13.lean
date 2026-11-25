import Erdos513.Certificates.ArithmeticA2Moments08

/- Original A2 integer rows with proposed endpoint enclosures. All proof
fields below are checked in the Lean kernel; no external computation is trusted. -/
set_option maxHeartbeats 0
set_option maxRecDepth 300000
set_option Elab.async false

namespace Erdos513.Certificates.ArithmeticA2Data
open ArithmeticA2Certificate ArithmeticRows EndpointInterval

def leaf0832 : Leaf 80 where
  rectangle := ⟨(8/25),(2049/6400),(699/1024),(175/256)⟩
  data := momentData0267
  roots := ![35199289349255030561,44400995830169196323744,16379441285472632222955,11086115901760234003160,1534724940589244714517]
  phase_lower := by decide +kernel
  phase_upper := by decide +kernel
  accepted := by decide +kernel

def leaf0833 : Leaf 80 where
  rectangle := ⟨(2049/6400),(41/128),(349/512),(699/1024)⟩
  data := momentData0267
  roots := ![36138895476891584927,44441912490470909602567,16403081412964217439292,11107761247119640765365,1538476208163230604173]
  phase_lower := by decide +kernel
  phase_upper := by decide +kernel
  accepted := by decide +kernel

def leaf0834 : Leaf 80 where
  rectangle := ⟨(8/25),(2049/6400),(349/512),(699/1024)⟩
  data := momentData0267
  roots := ![35199289349255030561,44400995830169196323744,16379441285472632222955,11086115901760234003160,1534724940589244714517]
  phase_lower := by decide +kernel
  phase_upper := by decide +kernel
  accepted := by decide +kernel

def leaf0835 : Leaf 80 where
  rectangle := ⟨(2051/6400),(513/1600),(697/1024),(349/512)⟩
  data := momentData0266
  roots := ![35576935879193410344,44506276657421397386738,16446340905704480510123,11152313305409883363800,1546850684997583147554]
  phase_lower := by decide +kernel
  phase_upper := by decide +kernel
  accepted := by decide +kernel

def leaf0836 : Leaf 80 where
  rectangle := ⟨(41/128),(2051/6400),(697/1024),(349/512)⟩
  data := momentData0266
  roots := ![35915537788228644039,44465348934588823985088,16422663022803253232011,11130602386002609942475,1543082654655232719372]
  phase_lower := by decide +kernel
  phase_upper := by decide +kernel
  accepted := by decide +kernel

def leaf0837 : Leaf 80 where
  rectangle := ⟨(2051/6400),(513/1600),(87/128),(697/1024)⟩
  data := momentData0266
  roots := ![35576935879193410344,44506276657421397386738,16446340905704480510123,11152313305409883363800,1546850684997583147554]
  phase_lower := by decide +kernel
  phase_upper := by decide +kernel
  accepted := by decide +kernel

def leaf0838 : Leaf 80 where
  rectangle := ⟨(41/128),(2051/6400),(87/128),(697/1024)⟩
  data := momentData0266
  roots := ![35915537788228644039,44465348934588823985088,16422663022803253232011,11130602386002609942475,1543082654655232719372]
  phase_lower := by decide +kernel
  phase_upper := by decide +kernel
  accepted := by decide +kernel

def leaf0839 : Leaf 80 where
  rectangle := ⟨(2049/6400),(41/128),(697/1024),(349/512)⟩
  data := momentData0267
  roots := ![36138895476891584927,44441912490470909602567,16403081412964217439292,11107761247119640765365,1538476208163230604173]
  phase_lower := by decide +kernel
  phase_upper := by decide +kernel
  accepted := by decide +kernel

def leaf0840 : Leaf 80 where
  rectangle := ⟨(8/25),(2049/6400),(1395/2048),(349/512)⟩
  data := momentData0267
  roots := ![35199289349255030561,44400995830169196323744,16379441285472632222955,11086115901760234003160,1534724940589244714517]
  phase_lower := by decide +kernel
  phase_upper := by decide +kernel
  accepted := by decide +kernel

def leaf0841 : Leaf 80 where
  rectangle := ⟨(8/25),(2049/6400),(697/1024),(1395/2048)⟩
  data := momentData0267
  roots := ![35199289349255030561,44400995830169196323744,16379441285472632222955,11086115901760234003160,1534724940589244714517]
  phase_lower := by decide +kernel
  phase_upper := by decide +kernel
  accepted := by decide +kernel

def leaf0842 : Leaf 80 where
  rectangle := ⟨(2049/6400),(41/128),(87/128),(697/1024)⟩
  data := momentData0267
  roots := ![36138895476891584927,44441912490470909602567,16403081412964217439292,11107761247119640765365,1538476208163230604173]
  phase_lower := by decide +kernel
  phase_upper := by decide +kernel
  accepted := by decide +kernel

def leaf0843 : Leaf 80 where
  rectangle := ⟨(8/25),(2049/6400),(1393/2048),(697/1024)⟩
  data := momentData0267
  roots := ![35199289349255030561,44400995830169196323744,16379441285472632222955,11086115901760234003160,1534724940589244714517]
  phase_lower := by decide +kernel
  phase_upper := by decide +kernel
  accepted := by decide +kernel

def leaf0844 : Leaf 80 where
  rectangle := ⟨(8/25),(2049/6400),(87/128),(1393/2048)⟩
  data := momentData0267
  roots := ![35199289349255030561,44400995830169196323744,16379441285472632222955,11086115901760234003160,1534724940589244714517]
  phase_lower := by decide +kernel
  phase_upper := by decide +kernel
  accepted := by decide +kernel

def leaf0845 : Leaf 80 where
  rectangle := ⟨(1031/3200),(129/400),(695/1024),(87/128)⟩
  data := momentData0270
  roots := ![64643288664809547261,34617293251908516648780,18433561480325382244047,12126841121718514490154,1646504779057337569665]
  phase_lower := by decide +kernel
  phase_upper := by decide +kernel
  accepted := by decide +kernel

def leaf0846 : Leaf 80 where
  rectangle := ⟨(1031/3200),(129/400),(347/512),(695/1024)⟩
  data := momentData0270
  roots := ![64643288664809547261,34617293251908516648780,18433561480325382244047,12126841121718514490154,1646504779057337569665]
  phase_lower := by decide +kernel
  phase_upper := by decide +kernel
  accepted := by decide +kernel

def leaf0847 : Leaf 80 where
  rectangle := ⟨(103/320),(1031/3200),(695/1024),(87/128)⟩
  data := momentData0270
  roots := ![63321288969720350254,34554901896147556442118,18381088720355973996905,12079946028263799226565,1638535741715975191723]
  phase_lower := by decide +kernel
  phase_upper := by decide +kernel
  accepted := by decide +kernel

def leaf0848 : Leaf 80 where
  rectangle := ⟨(103/320),(1031/3200),(347/512),(695/1024)⟩
  data := momentData0270
  roots := ![63321288969720350254,34554901896147556442118,18381088720355973996905,12079946028263799226565,1638535741715975191723]
  phase_lower := by decide +kernel
  phase_upper := by decide +kernel
  accepted := by decide +kernel

def leaf0849 : Leaf 80 where
  rectangle := ⟨(1031/3200),(129/400),(693/1024),(347/512)⟩
  data := momentData0270
  roots := ![64643288664809547261,34617293251908516648780,18433561480325382244047,12126841121718514490154,1646504779057337569665]
  phase_lower := by decide +kernel
  phase_upper := by decide +kernel
  accepted := by decide +kernel

def leaf0850 : Leaf 80 where
  rectangle := ⟨(1031/3200),(129/400),(173/256),(693/1024)⟩
  data := momentData0270
  roots := ![64643288664809547261,34617293251908516648780,18433561480325382244047,12126841121718514490154,1646504779057337569665]
  phase_lower := by decide +kernel
  phase_upper := by decide +kernel
  accepted := by decide +kernel

def leaf0851 : Leaf 80 where
  rectangle := ⟨(103/320),(1031/3200),(693/1024),(347/512)⟩
  data := momentData0270
  roots := ![63321288969720350254,34554901896147556442118,18381088720355973996905,12079946028263799226565,1638535741715975191723]
  phase_lower := by decide +kernel
  phase_upper := by decide +kernel
  accepted := by decide +kernel

def leaf0852 : Leaf 80 where
  rectangle := ⟨(103/320),(1031/3200),(173/256),(693/1024)⟩
  data := momentData0270
  roots := ![63321288969720350254,34554901896147556442118,18381088720355973996905,12079946028263799226565,1638535741715975191723]
  phase_lower := by decide +kernel
  phase_upper := by decide +kernel
  accepted := by decide +kernel

def leaf0853 : Leaf 80 where
  rectangle := ⟨(1029/3200),(103/320),(695/1024),(87/128)⟩
  data := momentData0271
  roots := ![66432775776518599391,37006832638013169068540,17785094425447273178751,11897395181941072850130,1637201118521736179326]
  phase_lower := by decide +kernel
  phase_upper := by decide +kernel
  accepted := by decide +kernel

def leaf0854 : Leaf 80 where
  rectangle := ⟨(1029/3200),(103/320),(347/512),(695/1024)⟩
  data := momentData0271
  roots := ![66432775776518599391,37006832638013169068540,17785094425447273178751,11897395181941072850130,1637201118521736179326]
  phase_lower := by decide +kernel
  phase_upper := by decide +kernel
  accepted := by decide +kernel

def leaf0855 : Leaf 80 where
  rectangle := ⟨(257/800),(1029/3200),(695/1024),(87/128)⟩
  data := momentData0271
  roots := ![65513801786208105993,36939833603848247404363,17734276368194380911306,11851298432904994050413,1629264634283156401635]
  phase_lower := by decide +kernel
  phase_upper := by decide +kernel
  accepted := by decide +kernel

def leaf0856 : Leaf 80 where
  rectangle := ⟨(257/800),(1029/3200),(347/512),(695/1024)⟩
  data := momentData0271
  roots := ![65513801786208105993,36939833603848247404363,17734276368194380911306,11851298432904994050413,1629264634283156401635]
  phase_lower := by decide +kernel
  phase_upper := by decide +kernel
  accepted := by decide +kernel

def leaf0857 : Leaf 80 where
  rectangle := ⟨(1029/3200),(103/320),(693/1024),(347/512)⟩
  data := momentData0269
  roots := ![63413653750590910179,34435304258189176577236,18349253445244538114083,12032690862951177156643,1630000808119017530008]
  phase_lower := by decide +kernel
  phase_upper := by decide +kernel
  accepted := by decide +kernel

def leaf0858 : Leaf 80 where
  rectangle := ⟨(1029/3200),(103/320),(173/256),(693/1024)⟩
  data := momentData0269
  roots := ![63413653750590910179,34435304258189176577236,18349253445244538114083,12032690862951177156643,1630000808119017530008]
  phase_lower := by decide +kernel
  phase_upper := by decide +kernel
  accepted := by decide +kernel

def leaf0859 : Leaf 80 where
  rectangle := ⟨(257/800),(1029/3200),(693/1024),(347/512)⟩
  data := momentData0271
  roots := ![65513801786208105993,36939833603848247404363,17734276368194380911306,11851298432904994050413,1629264634283156401635]
  phase_lower := by decide +kernel
  phase_upper := by decide +kernel
  accepted := by decide +kernel

def leaf0860 : Leaf 80 where
  rectangle := ⟨(257/800),(1029/3200),(173/256),(693/1024)⟩
  data := momentData0271
  roots := ![65513801786208105993,36939833603848247404363,17734276368194380911306,11851298432904994050413,1629264634283156401635]
  phase_lower := by decide +kernel
  phase_upper := by decide +kernel
  accepted := by decide +kernel

def leaf0861 : Leaf 80 where
  rectangle := ⟨(1031/3200),(129/400),(691/1024),(173/256)⟩
  data := momentData0274
  roots := ![62374172920358988684,30301844206706671332508,20400595153526466839555,12117480773476320078376,1521436777837325195267]
  phase_lower := by decide +kernel
  phase_upper := by decide +kernel
  accepted := by decide +kernel

def leaf0862 : Leaf 80 where
  rectangle := ⟨(1031/3200),(129/400),(345/512),(691/1024)⟩
  data := momentData0274
  roots := ![62374172920358988684,30301844206706671332508,20400595153526466839555,12117480773476320078376,1521436777837325195267]
  phase_lower := by decide +kernel
  phase_upper := by decide +kernel
  accepted := by decide +kernel

def leaf0863 : Leaf 80 where
  rectangle := ⟨(103/320),(1031/3200),(691/1024),(173/256)⟩
  data := momentData0274
  roots := ![62030564915629937751,30248032610385406149408,20342347435862267711734,12070642145250887313122,1514079377775704369596]
  phase_lower := by decide +kernel
  phase_upper := by decide +kernel
  accepted := by decide +kernel

def leaf0864 : Leaf 80 where
  rectangle := ⟨(103/320),(1031/3200),(345/512),(691/1024)⟩
  data := momentData0274
  roots := ![62030564915629937751,30248032610385406149408,20342347435862267711734,12070642145250887313122,1514079377775704369596]
  phase_lower := by decide +kernel
  phase_upper := by decide +kernel
  accepted := by decide +kernel

def leaf0865 : Leaf 80 where
  rectangle := ⟨(1031/3200),(129/400),(43/64),(345/512)⟩
  data := momentData0274
  roots := ![62374172920358988684,30301844206706671332508,20400595153526466839555,12117480773476320078376,1521436777837325195267]
  phase_lower := by decide +kernel
  phase_upper := by decide +kernel
  accepted := by decide +kernel

def leaf0866 : Leaf 80 where
  rectangle := ⟨(103/320),(1031/3200),(689/1024),(345/512)⟩
  data := momentData0274
  roots := ![62030564915629937751,30248032610385406149408,20342347435862267711734,12070642145250887313122,1514079377775704369596]
  phase_lower := by decide +kernel
  phase_upper := by decide +kernel
  accepted := by decide +kernel

def leaf0867 : Leaf 80 where
  rectangle := ⟨(103/320),(1031/3200),(43/64),(689/1024)⟩
  data := momentData0274
  roots := ![62030564915629937751,30248032610385406149408,20342347435862267711734,12070642145250887313122,1514079377775704369596]
  phase_lower := by decide +kernel
  phase_upper := by decide +kernel
  accepted := by decide +kernel

def leaf0868 : Leaf 80 where
  rectangle := ⟨(1029/3200),(103/320),(691/1024),(173/256)⟩
  data := momentData0273
  roots := ![61213533487367008932,30101079796641697377007,20309957075343063414534,12026017047287965530117,1507165159272806961429]
  phase_lower := by decide +kernel
  phase_upper := by decide +kernel
  accepted := by decide +kernel

def leaf0869 : Leaf 80 where
  rectangle := ⟨(1029/3200),(103/320),(345/512),(691/1024)⟩
  data := momentData0273
  roots := ![61213533487367008932,30101079796641697377007,20309957075343063414534,12026017047287965530117,1507165159272806961429]
  phase_lower := by decide +kernel
  phase_upper := by decide +kernel
  accepted := by decide +kernel

def leaf0870 : Leaf 80 where
  rectangle := ⟨(257/800),(1029/3200),(691/1024),(173/256)⟩
  data := momentData0275
  roots := ![61303259239590901310,30214981601825444097460,20214688345716491905627,11974826178554954433393,1498398871892198705198]
  phase_lower := by decide +kernel
  phase_upper := by decide +kernel
  accepted := by decide +kernel

def leaf0871 : Leaf 80 where
  rectangle := ⟨(257/800),(1029/3200),(345/512),(691/1024)⟩
  data := momentData0275
  roots := ![61303259239590901310,30214981601825444097460,20214688345716491905627,11974826178554954433393,1498398871892198705198]
  phase_lower := by decide +kernel
  phase_upper := by decide +kernel
  accepted := by decide +kernel

def leaf0872 : Leaf 80 where
  rectangle := ⟨(1029/3200),(103/320),(689/1024),(345/512)⟩
  data := momentData0273
  roots := ![61213533487367008932,30101079796641697377007,20309957075343063414534,12026017047287965530117,1507165159272806961429]
  phase_lower := by decide +kernel
  phase_upper := by decide +kernel
  accepted := by decide +kernel

def leaf0873 : Leaf 80 where
  rectangle := ⟨(1029/3200),(103/320),(43/64),(689/1024)⟩
  data := momentData0273
  roots := ![61213533487367008932,30101079796641697377007,20309957075343063414534,12026017047287965530117,1507165159272806961429]
  phase_lower := by decide +kernel
  phase_upper := by decide +kernel
  accepted := by decide +kernel

def leaf0874 : Leaf 80 where
  rectangle := ⟨(257/800),(1029/3200),(689/1024),(345/512)⟩
  data := momentData0275
  roots := ![61303259239590901310,30214981601825444097460,20214688345716491905627,11974826178554954433393,1498398871892198705198]
  phase_lower := by decide +kernel
  phase_upper := by decide +kernel
  accepted := by decide +kernel

def leaf0875 : Leaf 80 where
  rectangle := ⟨(257/800),(1029/3200),(43/64),(689/1024)⟩
  data := momentData0275
  roots := ![61303259239590901310,30214981601825444097460,20214688345716491905627,11974826178554954433393,1498398871892198705198]
  phase_lower := by decide +kernel
  phase_upper := by decide +kernel
  accepted := by decide +kernel

def leaf0876 : Leaf 80 where
  rectangle := ⟨(1027/3200),(257/800),(695/1024),(87/128)⟩
  data := momentData0277
  roots := ![66603870758319771636,36922625897891564680653,17676102448839803918458,11804885383366177571122,1621389196328241842045]
  phase_lower := by decide +kernel
  phase_upper := by decide +kernel
  accepted := by decide +kernel

def leaf0877 : Leaf 80 where
  rectangle := ⟨(1027/3200),(257/800),(347/512),(695/1024)⟩
  data := momentData0277
  roots := ![66603870758319771636,36922625897891564680653,17676102448839803918458,11804885383366177571122,1621389196328241842045]
  phase_lower := by decide +kernel
  phase_upper := by decide +kernel
  accepted := by decide +kernel

def leaf0878 : Leaf 80 where
  rectangle := ⟨(513/1600),(1027/3200),(695/1024),(87/128)⟩
  data := momentData0277
  roots := ![64786990375030098702,36855614478738905133425,17625490660459223209994,11759057657512742436853,1613514160572384346622]
  phase_lower := by decide +kernel
  phase_upper := by decide +kernel
  accepted := by decide +kernel

def leaf0879 : Leaf 80 where
  rectangle := ⟨(513/1600),(1027/3200),(347/512),(695/1024)⟩
  data := momentData0277
  roots := ![64786990375030098702,36855614478738905133425,17625490660459223209994,11759057657512742436853,1613514160572384346622]
  phase_lower := by decide +kernel
  phase_upper := by decide +kernel
  accepted := by decide +kernel

def leaf0880 : Leaf 80 where
  rectangle := ⟨(1027/3200),(257/800),(693/1024),(347/512)⟩
  data := momentData0277
  roots := ![66603870758319771636,36922625897891564680653,17676102448839803918458,11804885383366177571122,1621389196328241842045]
  phase_lower := by decide +kernel
  phase_upper := by decide +kernel
  accepted := by decide +kernel

def leaf0881 : Leaf 80 where
  rectangle := ⟨(1027/3200),(257/800),(173/256),(693/1024)⟩
  data := momentData0277
  roots := ![66603870758319771636,36922625897891564680653,17676102448839803918458,11804885383366177571122,1621389196328241842045]
  phase_lower := by decide +kernel
  phase_upper := by decide +kernel
  accepted := by decide +kernel

def leaf0882 : Leaf 80 where
  rectangle := ⟨(513/1600),(1027/3200),(693/1024),(347/512)⟩
  data := momentData0277
  roots := ![64786990375030098702,36855614478738905133425,17625490660459223209994,11759057657512742436853,1613514160572384346622]
  phase_lower := by decide +kernel
  phase_upper := by decide +kernel
  accepted := by decide +kernel

def leaf0883 : Leaf 80 where
  rectangle := ⟨(513/1600),(1027/3200),(173/256),(693/1024)⟩
  data := momentData0277
  roots := ![64786990375030098702,36855614478738905133425,17625490660459223209994,11759057657512742436853,1613514160572384346622]
  phase_lower := by decide +kernel
  phase_upper := by decide +kernel
  accepted := by decide +kernel

def leaf0884 : Leaf 80 where
  rectangle := ⟨(2051/6400),(513/1600),(695/1024),(87/128)⟩
  data := momentData0279
  roots := ![33197957664568527493,36860273188155520827989,17557502410565147668748,11713036868106873690697,1605978362837036834668]
  phase_lower := by decide +kernel
  phase_upper := by decide +kernel
  accepted := by decide +kernel

def leaf0885 : Leaf 80 where
  rectangle := ⟨(41/128),(2051/6400),(695/1024),(87/128)⟩
  data := momentData0279
  roots := ![32277066732444471554,36826738931599797334670,17532303870875432046005,11690240207948276840110,1602066891718036018031]
  phase_lower := by decide +kernel
  phase_upper := by decide +kernel
  accepted := by decide +kernel

def leaf0886 : Leaf 80 where
  rectangle := ⟨(41/128),(513/1600),(347/512),(695/1024)⟩
  data := momentData0279
  roots := ![44174757590800957774,36864245819094649331074,17558367188872761283543,11713071242037314415334,1605978362837036834668]
  phase_lower := by decide +kernel
  phase_upper := by decide +kernel
  accepted := by decide +kernel

def leaf0887 : Leaf 80 where
  rectangle := ⟨(2049/6400),(41/128),(1391/2048),(87/128)⟩
  data := momentData0278
  roots := ![32149536110054958468,36767422809811397398186,17516164126017244356476,11667311172149061540383,1597902574931814385284]
  phase_lower := by decide +kernel
  phase_upper := by decide +kernel
  accepted := by decide +kernel

def leaf0888 : Leaf 80 where
  rectangle := ⟨(2049/6400),(41/128),(695/1024),(1391/2048)⟩
  data := momentData0278
  roots := ![32149536110054958468,36767422809811397398186,17516164126017244356476,11667311172149061540383,1597902574931814385284]
  phase_lower := by decide +kernel
  phase_upper := by decide +kernel
  accepted := by decide +kernel

def leaf0889 : Leaf 80 where
  rectangle := ⟨(8/25),(2049/6400),(1391/2048),(87/128)⟩
  data := momentData0280
  roots := ![31694101822674678791,36784197512767456914859,17478359114399519952911,11644533926971667262712,1594284480503583569173]
  phase_lower := by decide +kernel
  phase_upper := by decide +kernel
  accepted := by decide +kernel

def leaf0890 : Leaf 80 where
  rectangle := ⟨(8/25),(2049/6400),(695/1024),(1391/2048)⟩
  data := momentData0280
  roots := ![31694101822674678791,36784197512767456914859,17478359114399519952911,11644533926971667262712,1594284480503583569173]
  phase_lower := by decide +kernel
  phase_upper := by decide +kernel
  accepted := by decide +kernel

def leaf0891 : Leaf 80 where
  rectangle := ⟨(2049/6400),(41/128),(347/512),(695/1024)⟩
  data := momentData0280
  roots := ![33639212844293527106,36817734360548299415223,17503506385464495989020,11667263773382084950945,1598180739068319800972]
  phase_lower := by decide +kernel
  phase_upper := by decide +kernel
  accepted := by decide +kernel

def leaf0892 : Leaf 80 where
  rectangle := ⟨(8/25),(2049/6400),(347/512),(695/1024)⟩
  data := momentData0280
  roots := ![31694101822674678791,36784197512767456914859,17478359114399519952911,11644533926971667262712,1594284480503583569173]
  phase_lower := by decide +kernel
  phase_upper := by decide +kernel
  accepted := by decide +kernel

def leaf0893 : Leaf 80 where
  rectangle := ⟨(41/128),(513/1600),(693/1024),(347/512)⟩
  data := momentData0279
  roots := ![44174757590800957774,36864245819094649331074,17558367188872761283543,11713071242037314415334,1605978362837036834668]
  phase_lower := by decide +kernel
  phase_upper := by decide +kernel
  accepted := by decide +kernel

def leaf0894 : Leaf 80 where
  rectangle := ⟨(41/128),(513/1600),(173/256),(693/1024)⟩
  data := momentData0279
  roots := ![44174757590800957774,36864245819094649331074,17558367188872761283543,11713071242037314415334,1605978362837036834668]
  phase_lower := by decide +kernel
  phase_upper := by decide +kernel
  accepted := by decide +kernel

def leaf0895 : Leaf 80 where
  rectangle := ⟨(8/25),(41/128),(693/1024),(347/512)⟩
  data := momentData0280
  roots := ![44526957572985743385,36821691906963245547414,17504366254216565522421,11667297802786416317833,1598180739068319800972]
  phase_lower := by decide +kernel
  phase_upper := by decide +kernel
  accepted := by decide +kernel

end Erdos513.Certificates.ArithmeticA2Data
