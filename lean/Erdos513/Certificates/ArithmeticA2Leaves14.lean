import Erdos513.Certificates.ArithmeticA2Moments08
import Erdos513.Certificates.ArithmeticA2Moments09

/- Original A2 integer rows with proposed endpoint enclosures. All proof
fields below are checked in the Lean kernel; no external computation is trusted. -/
set_option maxHeartbeats 0
set_option maxRecDepth 300000
set_option Elab.async false

namespace Erdos513.Certificates.ArithmeticA2Data
open ArithmeticA2Certificate ArithmeticRows EndpointInterval

def leaf0896 : Leaf 80 where
  rectangle := ⟨(8/25),(41/128),(173/256),(693/1024)⟩
  data := momentData0280
  roots := ![44526957572985743385,36821691906963245547414,17504366254216565522421,11667297802786416317833,1598180739068319800972]
  phase_lower := by decide +kernel
  phase_upper := by decide +kernel
  accepted := by decide +kernel

def leaf0897 : Leaf 80 where
  rectangle := ⟨(1027/3200),(257/800),(691/1024),(173/256)⟩
  data := momentData0282
  roots := ![62135556365323211528,30214039896347752058145,20149401735061790389167,11927425785666088658242,1490321864135784542414]
  phase_lower := by decide +kernel
  phase_upper := by decide +kernel
  accepted := by decide +kernel

def leaf0898 : Leaf 80 where
  rectangle := ⟨(1027/3200),(257/800),(345/512),(691/1024)⟩
  data := momentData0282
  roots := ![62135556365323211528,30214039896347752058145,20149401735061790389167,11927425785666088658242,1490321864135784542414]
  phase_lower := by decide +kernel
  phase_upper := by decide +kernel
  accepted := by decide +kernel

def leaf0899 : Leaf 80 where
  rectangle := ⟨(513/1600),(1027/3200),(691/1024),(173/256)⟩
  data := momentData0282
  roots := ![61353178489626627085,30160094239689610240521,20091632329414061761158,11881141553470585828158,1483086997403822322528]
  phase_lower := by decide +kernel
  phase_upper := by decide +kernel
  accepted := by decide +kernel

def leaf0900 : Leaf 80 where
  rectangle := ⟨(513/1600),(1027/3200),(345/512),(691/1024)⟩
  data := momentData0282
  roots := ![61353178489626627085,30160094239689610240521,20091632329414061761158,11881141553470585828158,1483086997403822322528]
  phase_lower := by decide +kernel
  phase_upper := by decide +kernel
  accepted := by decide +kernel

def leaf0901 : Leaf 80 where
  rectangle := ⟨(1027/3200),(257/800),(689/1024),(345/512)⟩
  data := momentData0282
  roots := ![62135556365323211528,30214039896347752058145,20149401735061790389167,11927425785666088658242,1490321864135784542414]
  phase_lower := by decide +kernel
  phase_upper := by decide +kernel
  accepted := by decide +kernel

def leaf0902 : Leaf 80 where
  rectangle := ⟨(1027/3200),(257/800),(43/64),(689/1024)⟩
  data := momentData0282
  roots := ![62135556365323211528,30214039896347752058145,20149401735061790389167,11927425785666088658242,1490321864135784542414]
  phase_lower := by decide +kernel
  phase_upper := by decide +kernel
  accepted := by decide +kernel

def leaf0903 : Leaf 80 where
  rectangle := ⟨(513/1600),(1027/3200),(689/1024),(345/512)⟩
  data := momentData0282
  roots := ![61353178489626627085,30160094239689610240521,20091632329414061761158,11881141553470585828158,1483086997403822322528]
  phase_lower := by decide +kernel
  phase_upper := by decide +kernel
  accepted := by decide +kernel

def leaf0904 : Leaf 80 where
  rectangle := ⟨(513/1600),(1027/3200),(43/64),(689/1024)⟩
  data := momentData0282
  roots := ![61353178489626627085,30160094239689610240521,20091632329414061761158,11881141553470585828158,1483086997403822322528]
  phase_lower := by decide +kernel
  phase_upper := by decide +kernel
  accepted := by decide +kernel

def leaf0905 : Leaf 80 where
  rectangle := ⟨(41/128),(513/1600),(691/1024),(173/256)⟩
  data := momentData0281
  roots := ![60775124305787617139,30034749928376113247085,20055326693765111544655,11835505778154180423039,1476061453755448818081]
  phase_lower := by decide +kernel
  phase_upper := by decide +kernel
  accepted := by decide +kernel

def leaf0906 : Leaf 80 where
  rectangle := ⟨(41/128),(513/1600),(345/512),(691/1024)⟩
  data := momentData0281
  roots := ![60775124305787617139,30034749928376113247085,20055326693765111544655,11835505778154180423039,1476061453755448818081]
  phase_lower := by decide +kernel
  phase_upper := by decide +kernel
  accepted := by decide +kernel

def leaf0907 : Leaf 80 where
  rectangle := ⟨(8/25),(41/128),(691/1024),(173/256)⟩
  data := momentData0284
  roots := ![61283232658138354167,30074648708299967297698,19974864555667632367464,11790225708568335328786,1468232116336294406123]
  phase_lower := by decide +kernel
  phase_upper := by decide +kernel
  accepted := by decide +kernel

def leaf0908 : Leaf 80 where
  rectangle := ⟨(8/25),(41/128),(345/512),(691/1024)⟩
  data := momentData0284
  roots := ![61283232658138354167,30074648708299967297698,19974864555667632367464,11790225708568335328786,1468232116336294406123]
  phase_lower := by decide +kernel
  phase_upper := by decide +kernel
  accepted := by decide +kernel

def leaf0909 : Leaf 80 where
  rectangle := ⟨(41/128),(513/1600),(689/1024),(345/512)⟩
  data := momentData0281
  roots := ![60775124305787617139,30034749928376113247085,20055326693765111544655,11835505778154180423039,1476061453755448818081]
  phase_lower := by decide +kernel
  phase_upper := by decide +kernel
  accepted := by decide +kernel

def leaf0910 : Leaf 80 where
  rectangle := ⟨(41/128),(513/1600),(43/64),(689/1024)⟩
  data := momentData0281
  roots := ![60775124305787617139,30034749928376113247085,20055326693765111544655,11835505778154180423039,1476061453755448818081]
  phase_lower := by decide +kernel
  phase_upper := by decide +kernel
  accepted := by decide +kernel

def leaf0911 : Leaf 80 where
  rectangle := ⟨(8/25),(41/128),(689/1024),(345/512)⟩
  data := momentData0284
  roots := ![61283232658138354167,30074648708299967297698,19974864555667632367464,11790225708568335328786,1468232116336294406123]
  phase_lower := by decide +kernel
  phase_upper := by decide +kernel
  accepted := by decide +kernel

def leaf0912 : Leaf 80 where
  rectangle := ⟨(8/25),(41/128),(43/64),(689/1024)⟩
  data := momentData0284
  roots := ![61283232658138354167,30074648708299967297698,19974864555667632367464,11790225708568335328786,1468232116336294406123]
  phase_lower := by decide +kernel
  phase_upper := by decide +kernel
  accepted := by decide +kernel

def leaf0913 : Leaf 80 where
  rectangle := ⟨(519/1600),(13/40),(343/512),(43/64)⟩
  data := momentData0287
  roots := ![121972631525361750373,26536642145220438893686,22744314668294076737393,12473892058323845050479,1492045890679263859635]
  phase_lower := by decide +kernel
  phase_upper := by decide +kernel
  accepted := by decide +kernel

def leaf0914 : Leaf 80 where
  rectangle := ⟨(519/1600),(13/40),(171/256),(343/512)⟩
  data := momentData0287
  roots := ![121972631525361750373,26536642145220438893686,22744314668294076737393,12473892058323845050479,1492045890679263859635]
  phase_lower := by decide +kernel
  phase_upper := by decide +kernel
  accepted := by decide +kernel

def leaf0915 : Leaf 80 where
  rectangle := ⟨(259/800),(519/1600),(343/512),(43/64)⟩
  data := momentData0287
  roots := ![120113201316157998329,26445177078089511380455,22615288519906428210946,12378373348757374746425,1477767365027303879199]
  phase_lower := by decide +kernel
  phase_upper := by decide +kernel
  accepted := by decide +kernel

def leaf0916 : Leaf 80 where
  rectangle := ⟨(259/800),(519/1600),(171/256),(343/512)⟩
  data := momentData0287
  roots := ![120113201316157998329,26445177078089511380455,22615288519906428210946,12378373348757374746425,1477767365027303879199]
  phase_lower := by decide +kernel
  phase_upper := by decide +kernel
  accepted := by decide +kernel

def leaf0917 : Leaf 80 where
  rectangle := ⟨(519/1600),(13/40),(341/512),(171/256)⟩
  data := momentData0288
  roots := ![123002629407815036445,26027239855199898966613,22873602826663232891954,12445196231843386003041,1498434383265836951762]
  phase_lower := by decide +kernel
  phase_upper := by decide +kernel
  accepted := by decide +kernel

def leaf0918 : Leaf 80 where
  rectangle := ⟨(519/1600),(13/40),(85/128),(341/512)⟩
  data := momentData0288
  roots := ![123002629407815036445,26027239855199898966613,22873602826663232891954,12445196231843386003041,1498434383265836951762]
  phase_lower := by decide +kernel
  phase_upper := by decide +kernel
  accepted := by decide +kernel

def leaf0919 : Leaf 80 where
  rectangle := ⟨(259/800),(519/1600),(341/512),(171/256)⟩
  data := momentData0288
  roots := ![121911101699945690267,25937631384748917666560,22743816792957579187859,12349905395970940793116,1484095629132831008200]
  phase_lower := by decide +kernel
  phase_upper := by decide +kernel
  accepted := by decide +kernel

def leaf0920 : Leaf 80 where
  rectangle := ⟨(259/800),(519/1600),(85/128),(341/512)⟩
  data := momentData0288
  roots := ![121911101699945690267,25937631384748917666560,22743816792957579187859,12349905395970940793116,1484095629132831008200]
  phase_lower := by decide +kernel
  phase_upper := by decide +kernel
  accepted := by decide +kernel

def leaf0921 : Leaf 80 where
  rectangle := ⟨(517/1600),(259/800),(343/512),(43/64)⟩
  data := momentData0289
  roots := ![123931296155439089952,30171088657876835001981,20754265557517867384476,12331725654340296394041,1550994346415183016446]
  phase_lower := by decide +kernel
  phase_upper := by decide +kernel
  accepted := by decide +kernel

def leaf0922 : Leaf 80 where
  rectangle := ⟨(517/1600),(259/800),(171/256),(343/512)⟩
  data := momentData0289
  roots := ![123931296155439089952,30171088657876835001981,20754265557517867384476,12331725654340296394041,1550994346415183016446]
  phase_lower := by decide +kernel
  phase_upper := by decide +kernel
  accepted := by decide +kernel

def leaf0923 : Leaf 80 where
  rectangle := ⟨(129/400),(517/1600),(343/512),(43/64)⟩
  data := momentData0289
  roots := ![122398267156651068316,30064535758679655459164,20636372079424328561299,12236892727605767463138,1536078793604050968819]
  phase_lower := by decide +kernel
  phase_upper := by decide +kernel
  accepted := by decide +kernel

def leaf0924 : Leaf 80 where
  rectangle := ⟨(129/400),(517/1600),(171/256),(343/512)⟩
  data := momentData0289
  roots := ![122398267156651068316,30064535758679655459164,20636372079424328561299,12236892727605767463138,1536078793604050968819]
  phase_lower := by decide +kernel
  phase_upper := by decide +kernel
  accepted := by decide +kernel

def leaf0925 : Leaf 80 where
  rectangle := ⟨(517/1600),(259/800),(341/512),(171/256)⟩
  data := momentData0290
  roots := ![121973116536955601761,25956142709142948748248,22596860833217502610905,12255817723102855360319,1468524854818470765641]
  phase_lower := by decide +kernel
  phase_upper := by decide +kernel
  accepted := by decide +kernel

def leaf0926 : Leaf 80 where
  rectangle := ⟨(517/1600),(259/800),(85/128),(341/512)⟩
  data := momentData0290
  roots := ![121973116536955601761,25956142709142948748248,22596860833217502610905,12255817723102855360319,1468524854818470765641]
  phase_lower := by decide +kernel
  phase_upper := by decide +kernel
  accepted := by decide +kernel

def leaf0927 : Leaf 80 where
  rectangle := ⟨(129/400),(517/1600),(341/512),(171/256)⟩
  data := momentData0290
  roots := ![120840245452475495013,25866272084865093885330,22468123877888875111130,12161611711679390347387,1454417973176332603331]
  phase_lower := by decide +kernel
  phase_upper := by decide +kernel
  accepted := by decide +kernel

def leaf0928 : Leaf 80 where
  rectangle := ⟨(129/400),(517/1600),(85/128),(341/512)⟩
  data := momentData0290
  roots := ![120840245452475495013,25866272084865093885330,22468123877888875111130,12161611711679390347387,1454417973176332603331]
  phase_lower := by decide +kernel
  phase_upper := by decide +kernel
  accepted := by decide +kernel

def leaf0929 : Leaf 80 where
  rectangle := ⟨(519/1600),(13/40),(339/512),(85/128)⟩
  data := momentData0292
  roots := ![110614881792519456785,14007932833283539601370,21955099127386107622147,14430379195303662967436,5488692100461599894691]
  phase_lower := by decide +kernel
  phase_upper := by decide +kernel
  accepted := by decide +kernel

def leaf0930 : Leaf 80 where
  rectangle := ⟨(519/1600),(13/40),(169/256),(339/512)⟩
  data := momentData0292
  roots := ![110614881792519456785,14007932833283539601370,21955099127386107622147,14430379195303662967436,5488692100461599894691]
  phase_lower := by decide +kernel
  phase_upper := by decide +kernel
  accepted := by decide +kernel

def leaf0931 : Leaf 80 where
  rectangle := ⟨(259/800),(519/1600),(339/512),(85/128)⟩
  data := momentData0292
  roots := ![110707376498936368092,13948403867759305130922,21816521220737488127745,14338208374931575086461,5475712894129550005175]
  phase_lower := by decide +kernel
  phase_upper := by decide +kernel
  accepted := by decide +kernel

def leaf0932 : Leaf 80 where
  rectangle := ⟨(259/800),(519/1600),(169/256),(339/512)⟩
  data := momentData0292
  roots := ![110707376498936368092,13948403867759305130922,21816521220737488127745,14338208374931575086461,5475712894129550005175]
  phase_lower := by decide +kernel
  phase_upper := by decide +kernel
  accepted := by decide +kernel

def leaf0933 : Leaf 80 where
  rectangle := ⟨(259/800),(13/40),(21/32),(169/256)⟩
  data := momentData0291
  roots := ![207175733166027805556,117185823580401830069,17342845607045962879689,21152446238956102678025,14287959519436950114150]
  phase_lower := by decide +kernel
  phase_upper := by decide +kernel
  accepted := by decide +kernel

def leaf0934 : Leaf 80 where
  rectangle := ⟨(517/1600),(259/800),(339/512),(85/128)⟩
  data := momentData0293
  roots := ![111855061272149163808,16684812665912674836658,20753751525152504279969,14518928720297589095373,5053351526170076541702]
  phase_lower := by decide +kernel
  phase_upper := by decide +kernel
  accepted := by decide +kernel

def leaf0935 : Leaf 80 where
  rectangle := ⟨(517/1600),(259/800),(169/256),(339/512)⟩
  data := momentData0293
  roots := ![111855061272149163808,16684812665912674836658,20753751525152504279969,14518928720297589095373,5053351526170076541702]
  phase_lower := by decide +kernel
  phase_upper := by decide +kernel
  accepted := by decide +kernel

def leaf0936 : Leaf 80 where
  rectangle := ⟨(129/400),(517/1600),(339/512),(85/128)⟩
  data := momentData0290
  roots := ![120840245452475495013,25866272084865093885330,22468123877888875111130,12161611711679390347387,1454417973176332603331]
  phase_lower := by decide +kernel
  phase_upper := by decide +kernel
  accepted := by decide +kernel

def leaf0937 : Leaf 80 where
  rectangle := ⟨(129/400),(517/1600),(169/256),(339/512)⟩
  data := momentData0290
  roots := ![120840245452475495013,25866272084865093885330,22468123877888875111130,12161611711679390347387,1454417973176332603331]
  phase_lower := by decide +kernel
  phase_upper := by decide +kernel
  accepted := by decide +kernel

def leaf0938 : Leaf 80 where
  rectangle := ⟨(129/400),(259/800),(21/32),(169/256)⟩
  data := momentData0294
  roots := ![152360436915308673810,79529332571375397183,15991910856447280953746,21882529398887653316175,14262692400047299772126]
  phase_lower := by decide +kernel
  phase_upper := by decide +kernel
  accepted := by decide +kernel

def leaf0939 : Leaf 80 where
  rectangle := ⟨(103/320),(129/400),(343/512),(43/64)⟩
  data := momentData0297
  roots := ![83788011663459448058,29966095601675906879317,20494323031163613764282,12117430061597909518318,1523286071864737465358]
  phase_lower := by decide +kernel
  phase_upper := by decide +kernel
  accepted := by decide +kernel

def leaf0940 : Leaf 80 where
  rectangle := ⟨(103/320),(129/400),(171/256),(343/512)⟩
  data := momentData0296
  roots := ![122934005191543674738,30011391688909398733215,20514612021006698993465,12144869596504189300121,1520362237291311131056]
  phase_lower := by decide +kernel
  phase_upper := by decide +kernel
  accepted := by decide +kernel

def leaf0941 : Leaf 80 where
  rectangle := ⟨(1029/3200),(103/320),(343/512),(43/64)⟩
  data := momentData0298
  roots := ![62430873457224564430,29878670826009343224912,20373101419845109290939,12024898278887747587159,1508046425694435639043]
  phase_lower := by decide +kernel
  phase_upper := by decide +kernel
  accepted := by decide +kernel

def leaf0942 : Leaf 80 where
  rectangle := ⟨(257/800),(1029/3200),(687/1024),(43/64)⟩
  data := momentData0298
  roots := ![61408713551315636243,29825523410769619585902,20314808985251290486860,11978326599229500032396,1500739677910923824050]
  phase_lower := by decide +kernel
  phase_upper := by decide +kernel
  accepted := by decide +kernel

def leaf0943 : Leaf 80 where
  rectangle := ⟨(257/800),(1029/3200),(343/512),(687/1024)⟩
  data := momentData0298
  roots := ![61408713551315636243,29825523410769619585902,20314808985251290486860,11978326599229500032396,1500739677910923824050]
  phase_lower := by decide +kernel
  phase_upper := by decide +kernel
  accepted := by decide +kernel

def leaf0944 : Leaf 80 where
  rectangle := ⟨(257/800),(103/320),(171/256),(343/512)⟩
  data := momentData0298
  roots := ![83184952713227882017,29886742358232355349539,20374963394482537044296,12025004586406140656523,1508047046383139662323]
  phase_lower := by decide +kernel
  phase_upper := by decide +kernel
  accepted := by decide +kernel

def leaf0945 : Leaf 80 where
  rectangle := ⟨(103/320),(129/400),(341/512),(171/256)⟩
  data := momentData0297
  roots := ![83788011663459448058,29966095601675906879317,20494323031163613764282,12117430061597909518318,1523286071864737465358]
  phase_lower := by decide +kernel
  phase_upper := by decide +kernel
  accepted := by decide +kernel

def leaf0946 : Leaf 80 where
  rectangle := ⟨(103/320),(129/400),(85/128),(341/512)⟩
  data := momentData0297
  roots := ![83788011663459448058,29966095601675906879317,20494323031163613764282,12117430061597909518318,1523286071864737465358]
  phase_lower := by decide +kernel
  phase_upper := by decide +kernel
  accepted := by decide +kernel

def leaf0947 : Leaf 80 where
  rectangle := ⟨(257/800),(103/320),(341/512),(171/256)⟩
  data := momentData0298
  roots := ![83184952713227882017,29886742358232355349539,20374963394482537044296,12025004586406140656523,1508047046383139662323]
  phase_lower := by decide +kernel
  phase_upper := by decide +kernel
  accepted := by decide +kernel

def leaf0948 : Leaf 80 where
  rectangle := ⟨(257/800),(103/320),(85/128),(341/512)⟩
  data := momentData0298
  roots := ![83184952713227882017,29886742358232355349539,20374963394482537044296,12025004586406140656523,1508047046383139662323]
  phase_lower := by decide +kernel
  phase_upper := by decide +kernel
  accepted := by decide +kernel

def leaf0949 : Leaf 80 where
  rectangle := ⟨(1027/3200),(257/800),(687/1024),(43/64)⟩
  data := momentData0301
  roots := ![62245693914124458910,29798848480164145138544,20254351552222000925311,11933018632615729036108,1492937647508320985850]
  phase_lower := by decide +kernel
  phase_upper := by decide +kernel
  accepted := by decide +kernel

def leaf0950 : Leaf 80 where
  rectangle := ⟨(1027/3200),(257/800),(343/512),(687/1024)⟩
  data := momentData0301
  roots := ![62245693914124458910,29798848480164145138544,20254351552222000925311,11933018632615729036108,1492937647508320985850]
  phase_lower := by decide +kernel
  phase_upper := by decide +kernel
  accepted := by decide +kernel

def leaf0951 : Leaf 80 where
  rectangle := ⟨(513/1600),(1027/3200),(687/1024),(43/64)⟩
  data := momentData0301
  roots := ![60979452428933187850,29745704408983724092115,20196280466954913364495,11886712263620953148625,1485690023686088089513]
  phase_lower := by decide +kernel
  phase_upper := by decide +kernel
  accepted := by decide +kernel

def leaf0952 : Leaf 80 where
  rectangle := ⟨(513/1600),(1027/3200),(343/512),(687/1024)⟩
  data := momentData0301
  roots := ![60979452428933187850,29745704408983724092115,20196280466954913364495,11886712263620953148625,1485690023686088089513]
  phase_lower := by decide +kernel
  phase_upper := by decide +kernel
  accepted := by decide +kernel

def leaf0953 : Leaf 80 where
  rectangle := ⟨(1027/3200),(257/800),(171/256),(343/512)⟩
  data := momentData0301
  roots := ![62245693914124458910,29798848480164145138544,20254351552222000925311,11933018632615729036108,1492937647508320985850]
  phase_lower := by decide +kernel
  phase_upper := by decide +kernel
  accepted := by decide +kernel

def leaf0954 : Leaf 80 where
  rectangle := ⟨(513/1600),(1027/3200),(685/1024),(343/512)⟩
  data := momentData0301
  roots := ![60979452428933187850,29745704408983724092115,20196280466954913364495,11886712263620953148625,1485690023686088089513]
  phase_lower := by decide +kernel
  phase_upper := by decide +kernel
  accepted := by decide +kernel

def leaf0955 : Leaf 80 where
  rectangle := ⟨(513/1600),(1027/3200),(171/256),(685/1024)⟩
  data := momentData0301
  roots := ![60979452428933187850,29745704408983724092115,20196280466954913364495,11886712263620953148625,1485690023686088089513]
  phase_lower := by decide +kernel
  phase_upper := by decide +kernel
  accepted := by decide +kernel

def leaf0956 : Leaf 80 where
  rectangle := ⟨(41/128),(513/1600),(687/1024),(43/64)⟩
  data := momentData0302
  roots := ![61455952701292537242,29735387669523299448042,20131924210858396588406,11841786832204742068259,1477847711044879199217]
  phase_lower := by decide +kernel
  phase_upper := by decide +kernel
  accepted := by decide +kernel

def leaf0957 : Leaf 80 where
  rectangle := ⟨(41/128),(513/1600),(343/512),(687/1024)⟩
  data := momentData0302
  roots := ![61455952701292537242,29735387669523299448042,20131924210858396588406,11841786832204742068259,1477847711044879199217]
  phase_lower := by decide +kernel
  phase_upper := by decide +kernel
  accepted := by decide +kernel

def leaf0958 : Leaf 80 where
  rectangle := ⟨(8/25),(41/128),(687/1024),(43/64)⟩
  data := momentData0302
  roots := ![61146261080464678198,29682215563269362547741,20074086316256965627456,11795744294185391544951,1470659343863403558617]
  phase_lower := by decide +kernel
  phase_upper := by decide +kernel
  accepted := by decide +kernel

def leaf0959 : Leaf 80 where
  rectangle := ⟨(8/25),(41/128),(343/512),(687/1024)⟩
  data := momentData0302
  roots := ![61146261080464678198,29682215563269362547741,20074086316256965627456,11795744294185391544951,1470659343863403558617]
  phase_lower := by decide +kernel
  phase_upper := by decide +kernel
  accepted := by decide +kernel

end Erdos513.Certificates.ArithmeticA2Data
