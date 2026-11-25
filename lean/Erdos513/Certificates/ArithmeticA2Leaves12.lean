import Erdos513.Certificates.ArithmeticA2Moments08

/- Original A2 integer rows with proposed endpoint enclosures. All proof
fields below are checked in the Lean kernel; no external computation is trusted. -/
set_option maxHeartbeats 0
set_option maxRecDepth 300000
set_option Elab.async false

namespace Erdos513.Certificates.ArithmeticA2Data
open ArithmeticA2Certificate ArithmeticRows EndpointInterval

def leaf0768 : Leaf 80 where
  rectangle := ⟨(103/320),(1031/3200),(351/512),(703/1024)⟩
  data := momentData0262
  roots := ![72718029343409931013,43405964118774157732811,18224239045480866262938,11175935248838714968160,1380627159704263602788]
  phase_lower := by decide +kernel
  phase_upper := by decide +kernel
  accepted := by decide +kernel

def leaf0769 : Leaf 80 where
  rectangle := ⟨(1031/3200),(129/400),(701/1024),(351/512)⟩
  data := momentData0262
  roots := ![72718899535543084288,43485451683691472348390,18276541533580349708202,11219317897340106800697,1387340729135422759034]
  phase_lower := by decide +kernel
  phase_upper := by decide +kernel
  accepted := by decide +kernel

def leaf0770 : Leaf 80 where
  rectangle := ⟨(1031/3200),(129/400),(175/256),(701/1024)⟩
  data := momentData0262
  roots := ![72718899535543084288,43485451683691472348390,18276541533580349708202,11219317897340106800697,1387340729135422759034]
  phase_lower := by decide +kernel
  phase_upper := by decide +kernel
  accepted := by decide +kernel

def leaf0771 : Leaf 80 where
  rectangle := ⟨(103/320),(1031/3200),(701/1024),(351/512)⟩
  data := momentData0262
  roots := ![72718029343409931013,43405964118774157732811,18224239045480866262938,11175935248838714968160,1380627159704263602788]
  phase_lower := by decide +kernel
  phase_upper := by decide +kernel
  accepted := by decide +kernel

def leaf0772 : Leaf 80 where
  rectangle := ⟨(103/320),(1031/3200),(175/256),(701/1024)⟩
  data := momentData0262
  roots := ![72718029343409931013,43405964118774157732811,18224239045480866262938,11175935248838714968160,1380627159704263602788]
  phase_lower := by decide +kernel
  phase_upper := by decide +kernel
  accepted := by decide +kernel

def leaf0773 : Leaf 80 where
  rectangle := ⟨(1029/3200),(103/320),(703/1024),(11/16)⟩
  data := momentData0262
  roots := ![120985062449628703519,43326530777014713828891,18172032687347824649971,11132678304061870977642,1373939639888462962760]
  phase_lower := by decide +kernel
  phase_upper := by decide +kernel
  accepted := by decide +kernel

def leaf0774 : Leaf 80 where
  rectangle := ⟨(1029/3200),(103/320),(351/512),(703/1024)⟩
  data := momentData0262
  roots := ![120985062449628703519,43326530777014713828891,18172032687347824649971,11132678304061870977642,1373939639888462962760]
  phase_lower := by decide +kernel
  phase_upper := by decide +kernel
  accepted := by decide +kernel

def leaf0775 : Leaf 80 where
  rectangle := ⟨(257/800),(1029/3200),(703/1024),(11/16)⟩
  data := momentData0263
  roots := ![71279429563443205702,44667482418559199731994,16572900099910676958093,11288735573322365109662,1573388798934764761026]
  phase_lower := by decide +kernel
  phase_upper := by decide +kernel
  accepted := by decide +kernel

def leaf0776 : Leaf 80 where
  rectangle := ⟨(257/800),(1029/3200),(351/512),(703/1024)⟩
  data := momentData0263
  roots := ![71279429563443205702,44667482418559199731994,16572900099910676958093,11288735573322365109662,1573388798934764761026]
  phase_lower := by decide +kernel
  phase_upper := by decide +kernel
  accepted := by decide +kernel

def leaf0777 : Leaf 80 where
  rectangle := ⟨(1029/3200),(103/320),(701/1024),(351/512)⟩
  data := momentData0262
  roots := ![120985062449628703519,43326530777014713828891,18172032687347824649971,11132678304061870977642,1373939639888462962760]
  phase_lower := by decide +kernel
  phase_upper := by decide +kernel
  accepted := by decide +kernel

def leaf0778 : Leaf 80 where
  rectangle := ⟨(1029/3200),(103/320),(175/256),(701/1024)⟩
  data := momentData0262
  roots := ![120985062449628703519,43326530777014713828891,18172032687347824649971,11132678304061870977642,1373939639888462962760]
  phase_lower := by decide +kernel
  phase_upper := by decide +kernel
  accepted := by decide +kernel

def leaf0779 : Leaf 80 where
  rectangle := ⟨(257/800),(1029/3200),(701/1024),(351/512)⟩
  data := momentData0263
  roots := ![71279429563443205702,44667482418559199731994,16572900099910676958093,11288735573322365109662,1573388798934764761026]
  phase_lower := by decide +kernel
  phase_upper := by decide +kernel
  accepted := by decide +kernel

def leaf0780 : Leaf 80 where
  rectangle := ⟨(257/800),(1029/3200),(175/256),(701/1024)⟩
  data := momentData0263
  roots := ![71279429563443205702,44667482418559199731994,16572900099910676958093,11288735573322365109662,1573388798934764761026]
  phase_lower := by decide +kernel
  phase_upper := by decide +kernel
  accepted := by decide +kernel

def leaf0781 : Leaf 80 where
  rectangle := ⟨(1031/3200),(129/400),(699/1024),(175/256)⟩
  data := momentData0262
  roots := ![72718899535543084288,43485451683691472348390,18276541533580349708202,11219317897340106800697,1387340729135422759034]
  phase_lower := by decide +kernel
  phase_upper := by decide +kernel
  accepted := by decide +kernel

def leaf0782 : Leaf 80 where
  rectangle := ⟨(1031/3200),(129/400),(349/512),(699/1024)⟩
  data := momentData0262
  roots := ![72718899535543084288,43485451683691472348390,18276541533580349708202,11219317897340106800697,1387340729135422759034]
  phase_lower := by decide +kernel
  phase_upper := by decide +kernel
  accepted := by decide +kernel

def leaf0783 : Leaf 80 where
  rectangle := ⟨(103/320),(1031/3200),(699/1024),(175/256)⟩
  data := momentData0262
  roots := ![72718029343409931013,43405964118774157732811,18224239045480866262938,11175935248838714968160,1380627159704263602788]
  phase_lower := by decide +kernel
  phase_upper := by decide +kernel
  accepted := by decide +kernel

def leaf0784 : Leaf 80 where
  rectangle := ⟨(103/320),(1031/3200),(349/512),(699/1024)⟩
  data := momentData0262
  roots := ![72718029343409931013,43405964118774157732811,18224239045480866262938,11175935248838714968160,1380627159704263602788]
  phase_lower := by decide +kernel
  phase_upper := by decide +kernel
  accepted := by decide +kernel

def leaf0785 : Leaf 80 where
  rectangle := ⟨(1031/3200),(129/400),(697/1024),(349/512)⟩
  data := momentData0262
  roots := ![72718899535543084288,43485451683691472348390,18276541533580349708202,11219317897340106800697,1387340729135422759034]
  phase_lower := by decide +kernel
  phase_upper := by decide +kernel
  accepted := by decide +kernel

def leaf0786 : Leaf 80 where
  rectangle := ⟨(1031/3200),(129/400),(87/128),(697/1024)⟩
  data := momentData0262
  roots := ![72718899535543084288,43485451683691472348390,18276541533580349708202,11219317897340106800697,1387340729135422759034]
  phase_lower := by decide +kernel
  phase_upper := by decide +kernel
  accepted := by decide +kernel

def leaf0787 : Leaf 80 where
  rectangle := ⟨(103/320),(1031/3200),(697/1024),(349/512)⟩
  data := momentData0262
  roots := ![72718029343409931013,43405964118774157732811,18224239045480866262938,11175935248838714968160,1380627159704263602788]
  phase_lower := by decide +kernel
  phase_upper := by decide +kernel
  accepted := by decide +kernel

def leaf0788 : Leaf 80 where
  rectangle := ⟨(103/320),(1031/3200),(87/128),(697/1024)⟩
  data := momentData0262
  roots := ![72718029343409931013,43405964118774157732811,18224239045480866262938,11175935248838714968160,1380627159704263602788]
  phase_lower := by decide +kernel
  phase_upper := by decide +kernel
  accepted := by decide +kernel

def leaf0789 : Leaf 80 where
  rectangle := ⟨(1029/3200),(103/320),(699/1024),(175/256)⟩
  data := momentData0263
  roots := ![72807855781357804237,44749392189092769369328,16620539330073382807217,11332655864616865020390,1581054278262939887238]
  phase_lower := by decide +kernel
  phase_upper := by decide +kernel
  accepted := by decide +kernel

def leaf0790 : Leaf 80 where
  rectangle := ⟨(1029/3200),(103/320),(349/512),(699/1024)⟩
  data := momentData0263
  roots := ![72807855781357804237,44749392189092769369328,16620539330073382807217,11332655864616865020390,1581054278262939887238]
  phase_lower := by decide +kernel
  phase_upper := by decide +kernel
  accepted := by decide +kernel

def leaf0791 : Leaf 80 where
  rectangle := ⟨(257/800),(1029/3200),(699/1024),(175/256)⟩
  data := momentData0263
  roots := ![71279429563443205702,44667482418559199731994,16572900099910676958093,11288735573322365109662,1573388798934764761026]
  phase_lower := by decide +kernel
  phase_upper := by decide +kernel
  accepted := by decide +kernel

def leaf0792 : Leaf 80 where
  rectangle := ⟨(257/800),(1029/3200),(349/512),(699/1024)⟩
  data := momentData0263
  roots := ![71279429563443205702,44667482418559199731994,16572900099910676958093,11288735573322365109662,1573388798934764761026]
  phase_lower := by decide +kernel
  phase_upper := by decide +kernel
  accepted := by decide +kernel

def leaf0793 : Leaf 80 where
  rectangle := ⟨(1029/3200),(103/320),(697/1024),(349/512)⟩
  data := momentData0263
  roots := ![72807855781357804237,44749392189092769369328,16620539330073382807217,11332655864616865020390,1581054278262939887238]
  phase_lower := by decide +kernel
  phase_upper := by decide +kernel
  accepted := by decide +kernel

def leaf0794 : Leaf 80 where
  rectangle := ⟨(1029/3200),(103/320),(87/128),(697/1024)⟩
  data := momentData0263
  roots := ![72807855781357804237,44749392189092769369328,16620539330073382807217,11332655864616865020390,1581054278262939887238]
  phase_lower := by decide +kernel
  phase_upper := by decide +kernel
  accepted := by decide +kernel

def leaf0795 : Leaf 80 where
  rectangle := ⟨(257/800),(1029/3200),(697/1024),(349/512)⟩
  data := momentData0263
  roots := ![71279429563443205702,44667482418559199731994,16572900099910676958093,11288735573322365109662,1573388798934764761026]
  phase_lower := by decide +kernel
  phase_upper := by decide +kernel
  accepted := by decide +kernel

def leaf0796 : Leaf 80 where
  rectangle := ⟨(257/800),(1029/3200),(87/128),(697/1024)⟩
  data := momentData0263
  roots := ![71279429563443205702,44667482418559199731994,16572900099910676958093,11288735573322365109662,1573388798934764761026]
  phase_lower := by decide +kernel
  phase_upper := by decide +kernel
  accepted := by decide +kernel

def leaf0797 : Leaf 80 where
  rectangle := ⟨(1027/3200),(257/800),(703/1024),(11/16)⟩
  data := momentData0264
  roots := ![72443871257039415955,44620094340507045413554,16533502556277728025185,11242633213560876168283,1564058214343506170528]
  phase_lower := by decide +kernel
  phase_upper := by decide +kernel
  accepted := by decide +kernel

def leaf0798 : Leaf 80 where
  rectangle := ⟨(1027/3200),(257/800),(351/512),(703/1024)⟩
  data := momentData0264
  roots := ![72443871257039415955,44620094340507045413554,16533502556277728025185,11242633213560876168283,1564058214343506170528]
  phase_lower := by decide +kernel
  phase_upper := by decide +kernel
  accepted := by decide +kernel

def leaf0799 : Leaf 80 where
  rectangle := ⟨(513/1600),(1027/3200),(703/1024),(11/16)⟩
  data := momentData0264
  roots := ![71029159716070837990,44538229164922795492612,16486014629374891102269,11198976850333233286919,1556460477980111516762]
  phase_lower := by decide +kernel
  phase_upper := by decide +kernel
  accepted := by decide +kernel

def leaf0800 : Leaf 80 where
  rectangle := ⟨(513/1600),(1027/3200),(351/512),(703/1024)⟩
  data := momentData0264
  roots := ![71029159716070837990,44538229164922795492612,16486014629374891102269,11198976850333233286919,1556460477980111516762]
  phase_lower := by decide +kernel
  phase_upper := by decide +kernel
  accepted := by decide +kernel

def leaf0801 : Leaf 80 where
  rectangle := ⟨(1027/3200),(257/800),(701/1024),(351/512)⟩
  data := momentData0264
  roots := ![72443871257039415955,44620094340507045413554,16533502556277728025185,11242633213560876168283,1564058214343506170528]
  phase_lower := by decide +kernel
  phase_upper := by decide +kernel
  accepted := by decide +kernel

def leaf0802 : Leaf 80 where
  rectangle := ⟨(1027/3200),(257/800),(175/256),(701/1024)⟩
  data := momentData0264
  roots := ![72443871257039415955,44620094340507045413554,16533502556277728025185,11242633213560876168283,1564058214343506170528]
  phase_lower := by decide +kernel
  phase_upper := by decide +kernel
  accepted := by decide +kernel

def leaf0803 : Leaf 80 where
  rectangle := ⟨(513/1600),(1027/3200),(701/1024),(351/512)⟩
  data := momentData0264
  roots := ![71029159716070837990,44538229164922795492612,16486014629374891102269,11198976850333233286919,1556460477980111516762]
  phase_lower := by decide +kernel
  phase_upper := by decide +kernel
  accepted := by decide +kernel

def leaf0804 : Leaf 80 where
  rectangle := ⟨(513/1600),(1027/3200),(175/256),(701/1024)⟩
  data := momentData0264
  roots := ![71029159716070837990,44538229164922795492612,16486014629374891102269,11198976850333233286919,1556460477980111516762]
  phase_lower := by decide +kernel
  phase_upper := by decide +kernel
  accepted := by decide +kernel

def leaf0805 : Leaf 80 where
  rectangle := ⟨(2051/6400),(513/1600),(703/1024),(11/16)⟩
  data := momentData0266
  roots := ![35576935879193410344,44506276657421397386738,16446340905704480510123,11152313305409883363800,1546850684997583147554]
  phase_lower := by decide +kernel
  phase_upper := by decide +kernel
  accepted := by decide +kernel

def leaf0806 : Leaf 80 where
  rectangle := ⟨(41/128),(2051/6400),(703/1024),(11/16)⟩
  data := momentData0266
  roots := ![35915537788228644039,44465348934588823985088,16422663022803253232011,11130602386002609942475,1543082654655232719372]
  phase_lower := by decide +kernel
  phase_upper := by decide +kernel
  accepted := by decide +kernel

def leaf0807 : Leaf 80 where
  rectangle := ⟨(2051/6400),(513/1600),(351/512),(703/1024)⟩
  data := momentData0266
  roots := ![35576935879193410344,44506276657421397386738,16446340905704480510123,11152313305409883363800,1546850684997583147554]
  phase_lower := by decide +kernel
  phase_upper := by decide +kernel
  accepted := by decide +kernel

def leaf0808 : Leaf 80 where
  rectangle := ⟨(41/128),(2051/6400),(351/512),(703/1024)⟩
  data := momentData0266
  roots := ![35915537788228644039,44465348934588823985088,16422663022803253232011,11130602386002609942475,1543082654655232719372]
  phase_lower := by decide +kernel
  phase_upper := by decide +kernel
  accepted := by decide +kernel

def leaf0809 : Leaf 80 where
  rectangle := ⟨(2049/6400),(41/128),(703/1024),(11/16)⟩
  data := momentData0267
  roots := ![36138895476891584927,44441912490470909602567,16403081412964217439292,11107761247119640765365,1538476208163230604173]
  phase_lower := by decide +kernel
  phase_upper := by decide +kernel
  accepted := by decide +kernel

def leaf0810 : Leaf 80 where
  rectangle := ⟨(8/25),(2049/6400),(1407/2048),(11/16)⟩
  data := momentData0267
  roots := ![35199289349255030561,44400995830169196323744,16379441285472632222955,11086115901760234003160,1534724940589244714517]
  phase_lower := by decide +kernel
  phase_upper := by decide +kernel
  accepted := by decide +kernel

def leaf0811 : Leaf 80 where
  rectangle := ⟨(8/25),(2049/6400),(703/1024),(1407/2048)⟩
  data := momentData0267
  roots := ![35199289349255030561,44400995830169196323744,16379441285472632222955,11086115901760234003160,1534724940589244714517]
  phase_lower := by decide +kernel
  phase_upper := by decide +kernel
  accepted := by decide +kernel

def leaf0812 : Leaf 80 where
  rectangle := ⟨(2049/6400),(41/128),(351/512),(703/1024)⟩
  data := momentData0267
  roots := ![36138895476891584927,44441912490470909602567,16403081412964217439292,11107761247119640765365,1538476208163230604173]
  phase_lower := by decide +kernel
  phase_upper := by decide +kernel
  accepted := by decide +kernel

def leaf0813 : Leaf 80 where
  rectangle := ⟨(8/25),(2049/6400),(1405/2048),(703/1024)⟩
  data := momentData0267
  roots := ![35199289349255030561,44400995830169196323744,16379441285472632222955,11086115901760234003160,1534724940589244714517]
  phase_lower := by decide +kernel
  phase_upper := by decide +kernel
  accepted := by decide +kernel

def leaf0814 : Leaf 80 where
  rectangle := ⟨(8/25),(2049/6400),(351/512),(1405/2048)⟩
  data := momentData0267
  roots := ![35199289349255030561,44400995830169196323744,16379441285472632222955,11086115901760234003160,1534724940589244714517]
  phase_lower := by decide +kernel
  phase_upper := by decide +kernel
  accepted := by decide +kernel

def leaf0815 : Leaf 80 where
  rectangle := ⟨(41/128),(513/1600),(701/1024),(351/512)⟩
  data := momentData0266
  roots := ![47869426683553212596,44510344233818095473481,16447027880317211787018,11152335992469089653778,1546851844538459176272]
  phase_lower := by decide +kernel
  phase_upper := by decide +kernel
  accepted := by decide +kernel

def leaf0816 : Leaf 80 where
  rectangle := ⟨(41/128),(513/1600),(175/256),(701/1024)⟩
  data := momentData0266
  roots := ![47869426683553212596,44510344233818095473481,16447027880317211787018,11152335992469089653778,1546851844538459176272]
  phase_lower := by decide +kernel
  phase_upper := by decide +kernel
  accepted := by decide +kernel

def leaf0817 : Leaf 80 where
  rectangle := ⟨(2049/6400),(41/128),(701/1024),(351/512)⟩
  data := momentData0267
  roots := ![36138895476891584927,44441912490470909602567,16403081412964217439292,11107761247119640765365,1538476208163230604173]
  phase_lower := by decide +kernel
  phase_upper := by decide +kernel
  accepted := by decide +kernel

def leaf0818 : Leaf 80 where
  rectangle := ⟨(8/25),(2049/6400),(701/1024),(351/512)⟩
  data := momentData0267
  roots := ![35199289349255030561,44400995830169196323744,16379441285472632222955,11086115901760234003160,1534724940589244714517]
  phase_lower := by decide +kernel
  phase_upper := by decide +kernel
  accepted := by decide +kernel

def leaf0819 : Leaf 80 where
  rectangle := ⟨(2049/6400),(41/128),(175/256),(701/1024)⟩
  data := momentData0267
  roots := ![36138895476891584927,44441912490470909602567,16403081412964217439292,11107761247119640765365,1538476208163230604173]
  phase_lower := by decide +kernel
  phase_upper := by decide +kernel
  accepted := by decide +kernel

def leaf0820 : Leaf 80 where
  rectangle := ⟨(8/25),(2049/6400),(175/256),(701/1024)⟩
  data := momentData0267
  roots := ![35199289349255030561,44400995830169196323744,16379441285472632222955,11086115901760234003160,1534724940589244714517]
  phase_lower := by decide +kernel
  phase_upper := by decide +kernel
  accepted := by decide +kernel

def leaf0821 : Leaf 80 where
  rectangle := ⟨(1027/3200),(257/800),(699/1024),(175/256)⟩
  data := momentData0264
  roots := ![72443871257039415955,44620094340507045413554,16533502556277728025185,11242633213560876168283,1564058214343506170528]
  phase_lower := by decide +kernel
  phase_upper := by decide +kernel
  accepted := by decide +kernel

def leaf0822 : Leaf 80 where
  rectangle := ⟨(1027/3200),(257/800),(349/512),(699/1024)⟩
  data := momentData0264
  roots := ![72443871257039415955,44620094340507045413554,16533502556277728025185,11242633213560876168283,1564058214343506170528]
  phase_lower := by decide +kernel
  phase_upper := by decide +kernel
  accepted := by decide +kernel

def leaf0823 : Leaf 80 where
  rectangle := ⟨(513/1600),(1027/3200),(699/1024),(175/256)⟩
  data := momentData0264
  roots := ![71029159716070837990,44538229164922795492612,16486014629374891102269,11198976850333233286919,1556460477980111516762]
  phase_lower := by decide +kernel
  phase_upper := by decide +kernel
  accepted := by decide +kernel

def leaf0824 : Leaf 80 where
  rectangle := ⟨(513/1600),(1027/3200),(349/512),(699/1024)⟩
  data := momentData0264
  roots := ![71029159716070837990,44538229164922795492612,16486014629374891102269,11198976850333233286919,1556460477980111516762]
  phase_lower := by decide +kernel
  phase_upper := by decide +kernel
  accepted := by decide +kernel

def leaf0825 : Leaf 80 where
  rectangle := ⟨(1027/3200),(257/800),(697/1024),(349/512)⟩
  data := momentData0264
  roots := ![72443871257039415955,44620094340507045413554,16533502556277728025185,11242633213560876168283,1564058214343506170528]
  phase_lower := by decide +kernel
  phase_upper := by decide +kernel
  accepted := by decide +kernel

def leaf0826 : Leaf 80 where
  rectangle := ⟨(1027/3200),(257/800),(87/128),(697/1024)⟩
  data := momentData0264
  roots := ![72443871257039415955,44620094340507045413554,16533502556277728025185,11242633213560876168283,1564058214343506170528]
  phase_lower := by decide +kernel
  phase_upper := by decide +kernel
  accepted := by decide +kernel

def leaf0827 : Leaf 80 where
  rectangle := ⟨(513/1600),(1027/3200),(697/1024),(349/512)⟩
  data := momentData0264
  roots := ![71029159716070837990,44538229164922795492612,16486014629374891102269,11198976850333233286919,1556460477980111516762]
  phase_lower := by decide +kernel
  phase_upper := by decide +kernel
  accepted := by decide +kernel

def leaf0828 : Leaf 80 where
  rectangle := ⟨(513/1600),(1027/3200),(87/128),(697/1024)⟩
  data := momentData0264
  roots := ![71029159716070837990,44538229164922795492612,16486014629374891102269,11198976850333233286919,1556460477980111516762]
  phase_lower := by decide +kernel
  phase_upper := by decide +kernel
  accepted := by decide +kernel

def leaf0829 : Leaf 80 where
  rectangle := ⟨(41/128),(513/1600),(699/1024),(175/256)⟩
  data := momentData0266
  roots := ![47869426683553212596,44510344233818095473481,16447027880317211787018,11152335992469089653778,1546851844538459176272]
  phase_lower := by decide +kernel
  phase_upper := by decide +kernel
  accepted := by decide +kernel

def leaf0830 : Leaf 80 where
  rectangle := ⟨(41/128),(513/1600),(349/512),(699/1024)⟩
  data := momentData0266
  roots := ![47869426683553212596,44510344233818095473481,16447027880317211787018,11152335992469089653778,1546851844538459176272]
  phase_lower := by decide +kernel
  phase_upper := by decide +kernel
  accepted := by decide +kernel

def leaf0831 : Leaf 80 where
  rectangle := ⟨(2049/6400),(41/128),(699/1024),(175/256)⟩
  data := momentData0267
  roots := ![36138895476891584927,44441912490470909602567,16403081412964217439292,11107761247119640765365,1538476208163230604173]
  phase_lower := by decide +kernel
  phase_upper := by decide +kernel
  accepted := by decide +kernel

end Erdos513.Certificates.ArithmeticA2Data
