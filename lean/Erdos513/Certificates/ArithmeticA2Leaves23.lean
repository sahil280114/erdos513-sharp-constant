import Erdos513.Certificates.ArithmeticA2Moments17
import Erdos513.Certificates.ArithmeticA2Moments18
import Erdos513.Certificates.ArithmeticA2Moments19

/- Original A2 integer rows with proposed endpoint enclosures. All proof
fields below are checked in the Lean kernel; no external computation is trusted. -/
set_option maxHeartbeats 0
set_option maxRecDepth 300000
set_option Elab.async false

namespace Erdos513.Certificates.ArithmeticA2Data
open ArithmeticA2Certificate ArithmeticRows EndpointInterval

def leaf1472 : Leaf 80 where
  rectangle := ⟨(1/2),(51/100),(13/16),(7/8)⟩
  data := momentData0568
  roots := ![3671236439203580993651,58231679188008218933082,4343059284456611529544,75125424659594764324388,121951607475514416799099]
  phase_lower := by decide +kernel
  phase_upper := by decide +kernel
  accepted := by decide +kernel

def leaf1473 : Leaf 80 where
  rectangle := ⟨(1/2),(13/25),(3/4),(13/16)⟩
  data := momentData0566
  roots := ![6278930792157885462372,4868893915442374575810,37499220761765192784324,75275144893111951340371,129463289835198931605303]
  phase_lower := by decide +kernel
  phase_upper := by decide +kernel
  accepted := by decide +kernel

def leaf1474 : Leaf 80 where
  rectangle := ⟨(49/100),(1/2),(27/32),(7/8)⟩
  data := momentData0570
  roots := ![3840411282143872832474,78267318134062730883913,2894851907356941295746,78667089471348847087099,115532572799515913115560]
  phase_lower := by decide +kernel
  phase_upper := by decide +kernel
  accepted := by decide +kernel

def leaf1475 : Leaf 80 where
  rectangle := ⟨(49/100),(1/2),(13/16),(27/32)⟩
  data := momentData0570
  roots := ![3840411282143872832474,78267318134062730883913,2894851907356941295746,78667089471348847087099,115532572799515913115560]
  phase_lower := by decide +kernel
  phase_upper := by decide +kernel
  accepted := by decide +kernel

def leaf1476 : Leaf 80 where
  rectangle := ⟨(12/25),(49/100),(27/32),(7/8)⟩
  data := momentData0571
  roots := ![3891752736166108405732,91397900666442824686890,2755959708773611635226,73051130109411810895002,103812541313122228629688]
  phase_lower := by decide +kernel
  phase_upper := by decide +kernel
  accepted := by decide +kernel

def leaf1477 : Leaf 80 where
  rectangle := ⟨(12/25),(49/100),(13/16),(27/32)⟩
  data := momentData0571
  roots := ![3891752736166108405732,91397900666442824686890,2755959708773611635226,73051130109411810895002,103812541313122228629688]
  phase_lower := by decide +kernel
  phase_upper := by decide +kernel
  accepted := by decide +kernel

def leaf1478 : Leaf 80 where
  rectangle := ⟨(49/100),(1/2),(3/4),(13/16)⟩
  data := momentData0569
  roots := ![5597444904780617726087,24897608393462011621113,25825317693949910983306,64398724100543724535776,113383418557371305845841]
  phase_lower := by decide +kernel
  phase_upper := by decide +kernel
  accepted := by decide +kernel

def leaf1479 : Leaf 80 where
  rectangle := ⟨(12/25),(49/100),(3/4),(13/16)⟩
  data := momentData0572
  roots := ![2788801011516123117725,2067402589752335153082,35659699840406860971485,55981594496180176525008,102645027221714139041476]
  phase_lower := by decide +kernel
  phase_upper := by decide +kernel
  accepted := by decide +kernel

def leaf1480 : Leaf 80 where
  rectangle := ⟨(1/2),(13/25),(11/16),(3/4)⟩
  data := momentData0574
  roots := ![6154441620199360223234,3847926940778774165156,45734107586854575910003,71068804322662498820024,110629498811045184585177]
  phase_lower := by decide +kernel
  phase_upper := by decide +kernel
  accepted := by decide +kernel

def leaf1481 : Leaf 80 where
  rectangle := ⟨(1/2),(13/25),(5/8),(11/16)⟩
  data := momentData0574
  roots := ![6154441620199360223234,3847926940778774165156,45734107586854575910003,71068804322662498820024,110629498811045184585177]
  phase_lower := by decide +kernel
  phase_upper := by decide +kernel
  accepted := by decide +kernel

def leaf1482 : Leaf 80 where
  rectangle := ⟨(49/100),(1/2),(11/16),(3/4)⟩
  data := momentData0575
  roots := ![4789961549788250028336,3539615487314850380781,38365119535951459321834,64975959070061946512945,99898974160470756609082]
  phase_lower := by decide +kernel
  phase_upper := by decide +kernel
  accepted := by decide +kernel

def leaf1483 : Leaf 80 where
  rectangle := ⟨(12/25),(49/100),(11/16),(3/4)⟩
  data := momentData0575
  roots := ![4600346930864873091212,3413940200246754620156,31834279829412799562075,64508866124576827289243,97193924037046432574923]
  phase_lower := by decide +kernel
  phase_upper := by decide +kernel
  accepted := by decide +kernel

def leaf1484 : Leaf 80 where
  rectangle := ⟨(12/25),(1/2),(5/8),(11/16)⟩
  data := momentData0575
  roots := ![5686019038029875877697,3665580936263545662244,38365119535951459321834,65833406722894541440154,99947630340123206476230]
  phase_lower := by decide +kernel
  phase_upper := by decide +kernel
  accepted := by decide +kernel

def leaf1485 : Leaf 80 where
  rectangle := ⟨(1/2),(13/25),(9/16),(5/8)⟩
  data := momentData0576
  roots := ![5945768856390592650779,3163339244253270558655,84998489670383009878109,92727723544067912460398,79154138757686823349233]
  phase_lower := by decide +kernel
  phase_upper := by decide +kernel
  accepted := by decide +kernel

def leaf1486 : Leaf 80 where
  rectangle := ⟨(1/2),(13/25),(1/2),(9/16)⟩
  data := momentData0576
  roots := ![5945768856390592650779,3163339244253270558655,84998489670383009878109,92727723544067912460398,79154138757686823349233]
  phase_lower := by decide +kernel
  phase_upper := by decide +kernel
  accepted := by decide +kernel

def leaf1487 : Leaf 80 where
  rectangle := ⟨(12/25),(1/2),(9/16),(5/8)⟩
  data := momentData0577
  roots := ![4507840922228141422991,5483710524026914234612,191518876232789305951398,69598856089629687468479,61165772380433492009813]
  phase_lower := by decide +kernel
  phase_upper := by decide +kernel
  accepted := by decide +kernel

def leaf1488 : Leaf 80 where
  rectangle := ⟨(12/25),(1/2),(1/2),(9/16)⟩
  data := momentData0577
  roots := ![4507840922228141422991,5483710524026914234612,191518876232789305951398,69598856089629687468479,61165772380433492009813]
  phase_lower := by decide +kernel
  phase_upper := by decide +kernel
  accepted := by decide +kernel

def leaf1489 : Leaf 80 where
  rectangle := ⟨(1/2),(13/25),(3/8),(1/2)⟩
  data := momentData0578
  roots := ![7845895097632189323787,13403027529002336124491,265833113176143539374313,140239836357015627671056,133149449130531446959428]
  phase_lower := by decide +kernel
  phase_upper := by decide +kernel
  accepted := by decide +kernel

def leaf1490 : Leaf 80 where
  rectangle := ⟨(12/25),(1/2),(3/8),(1/2)⟩
  data := momentData0578
  roots := ![7584347637473759772702,12485685402297917152855,249610387104382370298244,137856792733459428842993,133625217226621655961653]
  phase_lower := by decide +kernel
  phase_upper := by decide +kernel
  accepted := by decide +kernel

def leaf1491 : Leaf 80 where
  rectangle := ⟨(12/25),(13/25),(1/4),(3/8)⟩
  data := momentData0578
  roots := ![9164615737953381443860,13416278630635610031655,265928529858296640364823,144388773800273011327061,134976519969541998376816]
  phase_lower := by decide +kernel
  phase_upper := by decide +kernel
  accepted := by decide +kernel

def leaf1492 : Leaf 80 where
  rectangle := ⟨(12/25),(13/25),0,(1/4)⟩
  data := momentData0579
  roots := ![295333547117961445249768,1491923344419634060594,16522028567957429199601,15464225431076969596140,36942749753507375152913]
  phase_lower := by decide +kernel
  phase_upper := by decide +kernel
  accepted := by decide +kernel

def leaf1493 : Leaf 80 where
  rectangle := ⟨(11/20),(14/25),(15/16),1⟩
  data := momentData0582
  roots := ![8347692909384546386338,78788356654510792052605,6255991769709456886364,83287353069847266562732,139179066766595823349321]
  phase_lower := by decide +kernel
  phase_upper := by decide +kernel
  accepted := by decide +kernel

def leaf1494 : Leaf 80 where
  rectangle := ⟨(27/50),(11/20),(15/16),1⟩
  data := momentData0582
  roots := ![8052979018463411323214,73102910033567159620394,6022491590699027490878,84957040676563371481779,136415172722717469295326]
  phase_lower := by decide +kernel
  phase_upper := by decide +kernel
  accepted := by decide +kernel

def leaf1495 : Leaf 80 where
  rectangle := ⟨(11/20),(14/25),(7/8),(15/16)⟩
  data := momentData0582
  roots := ![8347692909384546386338,78788356654510792052605,6255991769709456886364,83287353069847266562732,139179066766595823349321]
  phase_lower := by decide +kernel
  phase_upper := by decide +kernel
  accepted := by decide +kernel

def leaf1496 : Leaf 80 where
  rectangle := ⟨(27/50),(11/20),(7/8),(15/16)⟩
  data := momentData0582
  roots := ![8052979018463411323214,73102910033567159620394,6022491590699027490878,84957040676563371481779,136415172722717469295326]
  phase_lower := by decide +kernel
  phase_upper := by decide +kernel
  accepted := by decide +kernel

def leaf1497 : Leaf 80 where
  rectangle := ⟨(53/100),(27/50),(15/16),1⟩
  data := momentData0583
  roots := ![8699768493980106953454,124274916536582850284237,6526500831625896706092,106584257497897322464383,143950009136361686939925]
  phase_lower := by decide +kernel
  phase_upper := by decide +kernel
  accepted := by decide +kernel

def leaf1498 : Leaf 80 where
  rectangle := ⟨(13/25),(53/100),(15/16),1⟩
  data := momentData0583
  roots := ![8374256365788098929827,116575492527611469716416,6279822163261723284496,106670575121566704232037,140541543375731106835395]
  phase_lower := by decide +kernel
  phase_upper := by decide +kernel
  accepted := by decide +kernel

def leaf1499 : Leaf 80 where
  rectangle := ⟨(53/100),(27/50),(7/8),(15/16)⟩
  data := momentData0583
  roots := ![8699768493980106953454,124274916536582850284237,6526500831625896706092,106584257497897322464383,143950009136361686939925]
  phase_lower := by decide +kernel
  phase_upper := by decide +kernel
  accepted := by decide +kernel

def leaf1500 : Leaf 80 where
  rectangle := ⟨(13/25),(53/100),(7/8),(15/16)⟩
  data := momentData0583
  roots := ![8374256365788098929827,116575492527611469716416,6279822163261723284496,106670575121566704232037,140541543375731106835395]
  phase_lower := by decide +kernel
  phase_upper := by decide +kernel
  accepted := by decide +kernel

def leaf1501 : Leaf 80 where
  rectangle := ⟨(27/50),(14/25),(13/16),(7/8)⟩
  data := momentData0584
  roots := ![7469042325591323777051,5717764098307634168840,32606592547690582555843,111012596564275396831647,174829475912299858168101]
  phase_lower := by decide +kernel
  phase_upper := by decide +kernel
  accepted := by decide +kernel

def leaf1502 : Leaf 80 where
  rectangle := ⟨(27/50),(14/25),(3/4),(13/16)⟩
  data := momentData0584
  roots := ![7469042325591323777051,5717764098307634168840,32606592547690582555843,111012596564275396831647,174829475912299858168101]
  phase_lower := by decide +kernel
  phase_upper := by decide +kernel
  accepted := by decide +kernel

def leaf1503 : Leaf 80 where
  rectangle := ⟨(53/100),(27/50),(13/16),(7/8)⟩
  data := momentData0585
  roots := ![6112679992929436614942,4702362606160003293435,37522431574173697095942,83907292866880144286873,146770265225680829534648]
  phase_lower := by decide +kernel
  phase_upper := by decide +kernel
  accepted := by decide +kernel

def leaf1504 : Leaf 80 where
  rectangle := ⟨(13/25),(53/100),(13/16),(7/8)⟩
  data := momentData0586
  roots := ![3284883187898367537512,2645354294774359918011,37910513498170758562223,79889052244540840599272,140750645987266752065052]
  phase_lower := by decide +kernel
  phase_upper := by decide +kernel
  accepted := by decide +kernel

def leaf1505 : Leaf 80 where
  rectangle := ⟨(13/25),(27/50),(3/4),(13/16)⟩
  data := momentData0585
  roots := ![6819601703954725619044,5183212805729474242603,38885732230840014219888,85326073980221302084592,146844914147463187996874]
  phase_lower := by decide +kernel
  phase_upper := by decide +kernel
  accepted := by decide +kernel

def leaf1506 : Leaf 80 where
  rectangle := ⟨(27/50),(14/25),(11/16),(3/4)⟩
  data := momentData0588
  roots := ![7271158477927820793795,4603393969763811911062,47921084096225991207516,97818153074212369193009,152174350562096149361296]
  phase_lower := by decide +kernel
  phase_upper := by decide +kernel
  accepted := by decide +kernel

def leaf1507 : Leaf 80 where
  rectangle := ⟨(27/50),(14/25),(5/8),(11/16)⟩
  data := momentData0588
  roots := ![7271158477927820793795,4603393969763811911062,47921084096225991207516,97818153074212369193009,152174350562096149361296]
  phase_lower := by decide +kernel
  phase_upper := by decide +kernel
  accepted := by decide +kernel

def leaf1508 : Leaf 80 where
  rectangle := ⟨(13/25),(27/50),(11/16),(3/4)⟩
  data := momentData0589
  roots := ![6689146620373580784190,4113894693765800650434,51363046001601552219194,77817201363634343798340,125083234001905509653209]
  phase_lower := by decide +kernel
  phase_upper := by decide +kernel
  accepted := by decide +kernel

def leaf1509 : Leaf 80 where
  rectangle := ⟨(13/25),(27/50),(5/8),(11/16)⟩
  data := momentData0589
  roots := ![6689146620373580784190,4113894693765800650434,51363046001601552219194,77817201363634343798340,125083234001905509653209]
  phase_lower := by decide +kernel
  phase_upper := by decide +kernel
  accepted := by decide +kernel

def leaf1510 : Leaf 80 where
  rectangle := ⟨(27/50),(14/25),(9/16),(5/8)⟩
  data := momentData0590
  roots := ![6798152229356664787216,3659729402798129125725,72786099096875938165045,88712832039414572486501,106250898983349988968849]
  phase_lower := by decide +kernel
  phase_upper := by decide +kernel
  accepted := by decide +kernel

def leaf1511 : Leaf 80 where
  rectangle := ⟨(27/50),(14/25),(1/2),(9/16)⟩
  data := momentData0590
  roots := ![6798152229356664787216,3659729402798129125725,72786099096875938165045,88712832039414572486501,106250898983349988968849]
  phase_lower := by decide +kernel
  phase_upper := by decide +kernel
  accepted := by decide +kernel

def leaf1512 : Leaf 80 where
  rectangle := ⟨(13/25),(27/50),(9/16),(5/8)⟩
  data := momentData0591
  roots := ![6405956385249022452247,3508107152096733114186,85795855552671942458981,103331176055202978260270,100088455219834518707102]
  phase_lower := by decide +kernel
  phase_upper := by decide +kernel
  accepted := by decide +kernel

def leaf1513 : Leaf 80 where
  rectangle := ⟨(13/25),(27/50),(1/2),(9/16)⟩
  data := momentData0591
  roots := ![6405956385249022452247,3508107152096733114186,85795855552671942458981,103331176055202978260270,100088455219834518707102]
  phase_lower := by decide +kernel
  phase_upper := by decide +kernel
  accepted := by decide +kernel

def leaf1514 : Leaf 80 where
  rectangle := ⟨(13/25),(14/25),(3/8),(1/2)⟩
  data := momentData0592
  roots := ![9058261705358713201034,11267635864794200884532,174437149196119301630119,60243267010533303735366,21012641450616936522727]
  phase_lower := by decide +kernel
  phase_upper := by decide +kernel
  accepted := by decide +kernel

def leaf1515 : Leaf 80 where
  rectangle := ⟨(13/25),(14/25),(1/4),(3/8)⟩
  data := momentData0592
  roots := ![9058261705358713201034,11267635864794200884532,174437149196119301630119,60243267010533303735366,21012641450616936522727]
  phase_lower := by decide +kernel
  phase_upper := by decide +kernel
  accepted := by decide +kernel

def leaf1516 : Leaf 80 where
  rectangle := ⟨(13/25),(14/25),0,(1/4)⟩
  data := momentData0593
  roots := ![236465475177623324317325,1932831885606684726758,2617467151286809921379,71366447080008710801699,65629065302995275736349]
  phase_lower := by decide +kernel
  phase_upper := by decide +kernel
  accepted := by decide +kernel

def leaf1517 : Leaf 80 where
  rectangle := ⟨(29/50),(3/5),(7/8),1⟩
  data := momentData0596
  roots := ![9281676290422974316480,6503444068403346951175,5904114620159011831149,46101639467060649152496,122712279586963325022893]
  phase_lower := by decide +kernel
  phase_upper := by decide +kernel
  accepted := by decide +kernel

def leaf1518 : Leaf 80 where
  rectangle := ⟨(14/25),(29/50),(15/16),1⟩
  data := momentData0597
  roots := ![8820086337529290406525,19256977382270139135754,5733398612933531245329,55980596173708028216370,120264865107848859336240]
  phase_lower := by decide +kernel
  phase_upper := by decide +kernel
  accepted := by decide +kernel

def leaf1519 : Leaf 80 where
  rectangle := ⟨(14/25),(29/50),(7/8),(15/16)⟩
  data := momentData0597
  roots := ![8820086337529290406525,19256977382270139135754,5733398612933531245329,55980596173708028216370,120264865107848859336240]
  phase_lower := by decide +kernel
  phase_upper := by decide +kernel
  accepted := by decide +kernel

def leaf1520 : Leaf 80 where
  rectangle := ⟨(29/50),(3/5),(13/16),(7/8)⟩
  data := momentData0598
  roots := ![8571698211326539773870,6426825286707200914592,34924297420703948923649,138028889671967768904147,215618122147197136537879]
  phase_lower := by decide +kernel
  phase_upper := by decide +kernel
  accepted := by decide +kernel

def leaf1521 : Leaf 80 where
  rectangle := ⟨(29/50),(3/5),(3/4),(13/16)⟩
  data := momentData0598
  roots := ![8571698211326539773870,6426825286707200914592,34924297420703948923649,138028889671967768904147,215618122147197136537879]
  phase_lower := by decide +kernel
  phase_upper := by decide +kernel
  accepted := by decide +kernel

def leaf1522 : Leaf 80 where
  rectangle := ⟨(14/25),(29/50),(13/16),(7/8)⟩
  data := momentData0599
  roots := ![8015803216075985239751,6130802949877004310982,27789953081427586073546,130871940794681275737207,196295598578813296190316]
  phase_lower := by decide +kernel
  phase_upper := by decide +kernel
  accepted := by decide +kernel

def leaf1523 : Leaf 80 where
  rectangle := ⟨(14/25),(29/50),(3/4),(13/16)⟩
  data := momentData0599
  roots := ![8015803216075985239751,6130802949877004310982,27789953081427586073546,130871940794681275737207,196295598578813296190316]
  phase_lower := by decide +kernel
  phase_upper := by decide +kernel
  accepted := by decide +kernel

def leaf1524 : Leaf 80 where
  rectangle := ⟨(29/50),(3/5),(11/16),(3/4)⟩
  data := momentData0601
  roots := ![8475249162634745214451,4991493945122735731844,65251823508059366789969,107024705224752634987583,182985494405953482680710]
  phase_lower := by decide +kernel
  phase_upper := by decide +kernel
  accepted := by decide +kernel

def leaf1525 : Leaf 80 where
  rectangle := ⟨(29/50),(3/5),(5/8),(11/16)⟩
  data := momentData0601
  roots := ![8475249162634745214451,4991493945122735731844,65251823508059366789969,107024705224752634987583,182985494405953482680710]
  phase_lower := by decide +kernel
  phase_upper := by decide +kernel
  accepted := by decide +kernel

def leaf1526 : Leaf 80 where
  rectangle := ⟨(14/25),(29/50),(11/16),(3/4)⟩
  data := momentData0602
  roots := ![7797180754391908241856,4838914478368111297471,55646203579085523289103,105159557931461882613894,168589814889384671348529]
  phase_lower := by decide +kernel
  phase_upper := by decide +kernel
  accepted := by decide +kernel

def leaf1527 : Leaf 80 where
  rectangle := ⟨(14/25),(29/50),(5/8),(11/16)⟩
  data := momentData0602
  roots := ![7797180754391908241856,4838914478368111297471,55646203579085523289103,105159557931461882613894,168589814889384671348529]
  phase_lower := by decide +kernel
  phase_upper := by decide +kernel
  accepted := by decide +kernel

def leaf1528 : Leaf 80 where
  rectangle := ⟨(29/50),(3/5),(9/16),(5/8)⟩
  data := momentData0603
  roots := ![7213819741656404468158,3518962408946618465672,43978294033058170264601,26393607738422872275113,83566592834809735334567]
  phase_lower := by decide +kernel
  phase_upper := by decide +kernel
  accepted := by decide +kernel

def leaf1529 : Leaf 80 where
  rectangle := ⟨(29/50),(3/5),(1/2),(9/16)⟩
  data := momentData0603
  roots := ![7213819741656404468158,3518962408946618465672,43978294033058170264601,26393607738422872275113,83566592834809735334567]
  phase_lower := by decide +kernel
  phase_upper := by decide +kernel
  accepted := by decide +kernel

def leaf1530 : Leaf 80 where
  rectangle := ⟨(14/25),(29/50),(9/16),(5/8)⟩
  data := momentData0604
  roots := ![7050961140401298854543,3474450433146501376076,57801985071423712403305,45093138970518632498539,89611062298741628714724]
  phase_lower := by decide +kernel
  phase_upper := by decide +kernel
  accepted := by decide +kernel

def leaf1531 : Leaf 80 where
  rectangle := ⟨(14/25),(29/50),(1/2),(9/16)⟩
  data := momentData0604
  roots := ![7050961140401298854543,3474450433146501376076,57801985071423712403305,45093138970518632498539,89611062298741628714724]
  phase_lower := by decide +kernel
  phase_upper := by decide +kernel
  accepted := by decide +kernel

def leaf1532 : Leaf 80 where
  rectangle := ⟨(14/25),(3/5),(3/8),(1/2)⟩
  data := momentData0605
  roots := ![6999606148374971507041,8212855097622424328031,53393709200635208942639,126684571648405483485515,45601089905981561846764]
  phase_lower := by decide +kernel
  phase_upper := by decide +kernel
  accepted := by decide +kernel

def leaf1533 : Leaf 80 where
  rectangle := ⟨(14/25),(3/5),(1/4),(3/8)⟩
  data := momentData0605
  roots := ![6999606148374971507041,8212855097622424328031,53393709200635208942639,126684571648405483485515,45601089905981561846764]
  phase_lower := by decide +kernel
  phase_upper := by decide +kernel
  accepted := by decide +kernel

def leaf1534 : Leaf 80 where
  rectangle := ⟨(14/25),(3/5),0,(1/4)⟩
  data := momentData0606
  roots := ![4074461372078189227318,5968629322954211997835,8223073135710420736805,199707002178749715217326,41007582465514918567541]
  phase_lower := by decide +kernel
  phase_upper := by decide +kernel
  accepted := by decide +kernel

def leaf1535 : Leaf 80 where
  rectangle := ⟨(31/50),(16/25),(7/8),1⟩
  data := momentData0609
  roots := ![11142925425311828291868,7088016606285644521279,5885609096033197855358,9669437055698449197059,109767555723533562609595]
  phase_lower := by decide +kernel
  phase_upper := by decide +kernel
  accepted := by decide +kernel

end Erdos513.Certificates.ArithmeticA2Data
