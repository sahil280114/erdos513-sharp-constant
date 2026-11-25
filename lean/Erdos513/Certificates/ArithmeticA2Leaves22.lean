import Erdos513.Certificates.ArithmeticA2Moments16
import Erdos513.Certificates.ArithmeticA2Moments17

/- Original A2 integer rows with proposed endpoint enclosures. All proof
fields below are checked in the Lean kernel; no external computation is trusted. -/
set_option maxHeartbeats 0
set_option maxRecDepth 300000
set_option Elab.async false

namespace Erdos513.Certificates.ArithmeticA2Data
open ArithmeticA2Certificate ArithmeticRows EndpointInterval

def leaf1408 : Leaf 80 where
  rectangle := ⟨(41/100),(21/50),(21/32),(11/16)⟩
  data := momentData0526
  roots := ![1906177756973427544599,791661944239345082189,46198922602296519632352,25678989912386244495797,30462787697085416382353]
  phase_lower := by decide +kernel
  phase_upper := by decide +kernel
  accepted := by decide +kernel

def leaf1409 : Leaf 80 where
  rectangle := ⟨(41/100),(21/50),(5/8),(21/32)⟩
  data := momentData0526
  roots := ![1906177756973427544599,791661944239345082189,46198922602296519632352,25678989912386244495797,30462787697085416382353]
  phase_lower := by decide +kernel
  phase_upper := by decide +kernel
  accepted := by decide +kernel

def leaf1410 : Leaf 80 where
  rectangle := ⟨(2/5),(41/100),(21/32),(11/16)⟩
  data := momentData0527
  roots := ![1783831321776456163825,701917967290636620915,45345164714350225802046,25097138162944279824999,25632044233949116609670]
  phase_lower := by decide +kernel
  phase_upper := by decide +kernel
  accepted := by decide +kernel

def leaf1411 : Leaf 80 where
  rectangle := ⟨(2/5),(41/100),(5/8),(21/32)⟩
  data := momentData0527
  roots := ![1783831321776456163825,701917967290636620915,45345164714350225802046,25097138162944279824999,25632044233949116609670]
  phase_lower := by decide +kernel
  phase_upper := by decide +kernel
  accepted := by decide +kernel

def leaf1412 : Leaf 80 where
  rectangle := ⟨(43/100),(11/25),(9/16),(5/8)⟩
  data := momentData0529
  roots := ![1784938417741115855680,2662067764252270227960,166242351626738673460311,76941848798801976734972,55063065793294575985899]
  phase_lower := by decide +kernel
  phase_upper := by decide +kernel
  accepted := by decide +kernel

def leaf1413 : Leaf 80 where
  rectangle := ⟨(21/50),(43/100),(9/16),(5/8)⟩
  data := momentData0530
  roots := ![1729219993699275969766,2609149255274241291507,158965802535579600136938,74908692157672149889455,54630379111522732537779]
  phase_lower := by decide +kernel
  phase_upper := by decide +kernel
  accepted := by decide +kernel

def leaf1414 : Leaf 80 where
  rectangle := ⟨(21/50),(11/25),(1/2),(9/16)⟩
  data := momentData0528
  roots := ![3463346333044483331864,5361487486802932379326,174517190177621381522042,91890066422493890189380,83061603517019420979786]
  phase_lower := by decide +kernel
  phase_upper := by decide +kernel
  accepted := by decide +kernel

def leaf1415 : Leaf 80 where
  rectangle := ⟨(41/100),(21/50),(19/32),(5/8)⟩
  data := momentData0532
  roots := ![1660460741096328209686,2524568067929979239733,152177727077558610717870,71510788279417746280186,58551821671559468335543]
  phase_lower := by decide +kernel
  phase_upper := by decide +kernel
  accepted := by decide +kernel

def leaf1416 : Leaf 80 where
  rectangle := ⟨(41/100),(21/50),(9/16),(19/32)⟩
  data := momentData0532
  roots := ![1660460741096328209686,2524568067929979239733,152177727077558610717870,71510788279417746280186,58551821671559468335543]
  phase_lower := by decide +kernel
  phase_upper := by decide +kernel
  accepted := by decide +kernel

def leaf1417 : Leaf 80 where
  rectangle := ⟨(2/5),(41/100),(19/32),(5/8)⟩
  data := momentData0533
  roots := ![1632646970897939270894,2443517617490054638610,138829243917788790489747,54935666557702528324839,42407176106682939826804]
  phase_lower := by decide +kernel
  phase_upper := by decide +kernel
  accepted := by decide +kernel

def leaf1418 : Leaf 80 where
  rectangle := ⟨(2/5),(41/100),(9/16),(19/32)⟩
  data := momentData0533
  roots := ![1632646970897939270894,2443517617490054638610,138829243917788790489747,54935666557702528324839,42407176106682939826804]
  phase_lower := by decide +kernel
  phase_upper := by decide +kernel
  accepted := by decide +kernel

def leaf1419 : Leaf 80 where
  rectangle := ⟨(2/5),(21/50),(1/2),(9/16)⟩
  data := momentData0531
  roots := ![3223078741553897524385,5197152094692930395196,163034053702900451280547,95681395638276026354540,93883792145670785964116]
  phase_lower := by decide +kernel
  phase_upper := by decide +kernel
  accepted := by decide +kernel

def leaf1420 : Leaf 80 where
  rectangle := ⟨(2/5),(11/25),(3/8),(1/2)⟩
  data := momentData0534
  roots := ![6786830166036731475336,11225391975779101017399,184011970567543868629289,100537065239432204582816,102696654478874031512602]
  phase_lower := by decide +kernel
  phase_upper := by decide +kernel
  accepted := by decide +kernel

def leaf1421 : Leaf 80 where
  rectangle := ⟨(2/5),(11/25),(1/4),(3/8)⟩
  data := momentData0534
  roots := ![6786830166036731475336,11225391975779101017399,184011970567543868629289,100537065239432204582816,102696654478874031512602]
  phase_lower := by decide +kernel
  phase_upper := by decide +kernel
  accepted := by decide +kernel

def leaf1422 : Leaf 80 where
  rectangle := ⟨(2/5),(11/25),0,(1/4)⟩
  data := momentData0535
  roots := ![281642015941307547661721,1995056896008380791820,52266559532800613930916,57005387446243112049061,16688927587921429347269]
  phase_lower := by decide +kernel
  phase_upper := by decide +kernel
  accepted := by decide +kernel

def leaf1423 : Leaf 80 where
  rectangle := ⟨(47/100),(12/25),(15/16),1⟩
  data := momentData0538
  roots := ![7600673183246207048281,141047212070040622558039,5707025992101551093513,101370171920732534844316,111724617836663470982749]
  phase_lower := by decide +kernel
  phase_upper := by decide +kernel
  accepted := by decide +kernel

def leaf1424 : Leaf 80 where
  rectangle := ⟨(23/50),(47/100),(15/16),1⟩
  data := momentData0538
  roots := ![7286615044885086308615,132298508253025345430633,5468408523398431044983,100015908527055268271520,108881369452344606976161]
  phase_lower := by decide +kernel
  phase_upper := by decide +kernel
  accepted := by decide +kernel

def leaf1425 : Leaf 80 where
  rectangle := ⟨(47/100),(12/25),(7/8),(15/16)⟩
  data := momentData0538
  roots := ![7600673183246207048281,141047212070040622558039,5707025992101551093513,101370171920732534844316,111724617836663470982749]
  phase_lower := by decide +kernel
  phase_upper := by decide +kernel
  accepted := by decide +kernel

def leaf1426 : Leaf 80 where
  rectangle := ⟨(23/50),(47/100),(7/8),(15/16)⟩
  data := momentData0538
  roots := ![7286615044885086308615,132298508253025345430633,5468408523398431044983,100015908527055268271520,108881369452344606976161]
  phase_lower := by decide +kernel
  phase_upper := by decide +kernel
  accepted := by decide +kernel

def leaf1427 : Leaf 80 where
  rectangle := ⟨(11/25),(23/50),(15/16),1⟩
  data := momentData0539
  roots := ![7745641412098500393733,134928867267584774325675,5726864817579596263601,89916164921654574438663,97543876746605831845298]
  phase_lower := by decide +kernel
  phase_upper := by decide +kernel
  accepted := by decide +kernel

def leaf1428 : Leaf 80 where
  rectangle := ⟨(9/20),(23/50),(7/8),(15/16)⟩
  data := momentData0539
  roots := ![7035009391567127466907,134151348195208487230599,5279313129708616780005,89773785109212635990885,97543080518688943012785]
  phase_lower := by decide +kernel
  phase_upper := by decide +kernel
  accepted := by decide +kernel

def leaf1429 : Leaf 80 where
  rectangle := ⟨(11/25),(9/20),(7/8),(15/16)⟩
  data := momentData0539
  roots := ![6732884802456862694392,125636570692590786263219,5048943395166399627930,88553237419257347843402,95128861194753119202802]
  phase_lower := by decide +kernel
  phase_upper := by decide +kernel
  accepted := by decide +kernel

def leaf1430 : Leaf 80 where
  rectangle := ⟨(47/100),(12/25),(27/32),(7/8)⟩
  data := momentData0541
  roots := ![3807102082518952258432,94894323579243265998337,2642592085599491419454,69477438413150064407128,95946503723529839985179]
  phase_lower := by decide +kernel
  phase_upper := by decide +kernel
  accepted := by decide +kernel

def leaf1431 : Leaf 80 where
  rectangle := ⟨(47/100),(12/25),(13/16),(27/32)⟩
  data := momentData0541
  roots := ![3807102082518952258432,94894323579243265998337,2642592085599491419454,69477438413150064407128,95946503723529839985179]
  phase_lower := by decide +kernel
  phase_upper := by decide +kernel
  accepted := by decide +kernel

def leaf1432 : Leaf 80 where
  rectangle := ⟨(23/50),(47/100),(27/32),(7/8)⟩
  data := momentData0542
  roots := ![3787841723248593226370,104665194731577072648592,2551790952824195187438,68983498399189146143432,88299318456501960913462]
  phase_lower := by decide +kernel
  phase_upper := by decide +kernel
  accepted := by decide +kernel

def leaf1433 : Leaf 80 where
  rectangle := ⟨(23/50),(47/100),(13/16),(27/32)⟩
  data := momentData0542
  roots := ![3787841723248593226370,104665194731577072648592,2551790952824195187438,68983498399189146143432,88299318456501960913462]
  phase_lower := by decide +kernel
  phase_upper := by decide +kernel
  accepted := by decide +kernel

def leaf1434 : Leaf 80 where
  rectangle := ⟨(47/100),(12/25),(25/32),(13/16)⟩
  data := momentData0543
  roots := ![2643830423719964709257,1938957151892600619362,38014695302192447704123,49033128826541748278211,93376011256816826220675]
  phase_lower := by decide +kernel
  phase_upper := by decide +kernel
  accepted := by decide +kernel

def leaf1435 : Leaf 80 where
  rectangle := ⟨(47/100),(12/25),(3/4),(25/32)⟩
  data := momentData0543
  roots := ![2643830423719964709257,1938957151892600619362,38014695302192447704123,49033128826541748278211,93376011256816826220675]
  phase_lower := by decide +kernel
  phase_upper := by decide +kernel
  accepted := by decide +kernel

def leaf1436 : Leaf 80 where
  rectangle := ⟨(23/50),(47/100),(25/32),(13/16)⟩
  data := momentData0544
  roots := ![2672604557117694190527,19127311553835212594462,26054460189776668420998,49501944167595719355925,89286489625242138581415]
  phase_lower := by decide +kernel
  phase_upper := by decide +kernel
  accepted := by decide +kernel

def leaf1437 : Leaf 80 where
  rectangle := ⟨(23/50),(47/100),(3/4),(25/32)⟩
  data := momentData0544
  roots := ![2672604557117694190527,19127311553835212594462,26054460189776668420998,49501944167595719355925,89286489625242138581415]
  phase_lower := by decide +kernel
  phase_upper := by decide +kernel
  accepted := by decide +kernel

def leaf1438 : Leaf 80 where
  rectangle := ⟨(9/20),(23/50),(27/32),(7/8)⟩
  data := momentData0546
  roots := ![3690203035676284641289,107457393915396779326093,2478342529801073742432,68102123519446329559215,83129938081799639098597]
  phase_lower := by decide +kernel
  phase_upper := by decide +kernel
  accepted := by decide +kernel

def leaf1439 : Leaf 80 where
  rectangle := ⟨(9/20),(23/50),(13/16),(27/32)⟩
  data := momentData0546
  roots := ![3690203035676284641289,107457393915396779326093,2478342529801073742432,68102123519446329559215,83129938081799639098597]
  phase_lower := by decide +kernel
  phase_upper := by decide +kernel
  accepted := by decide +kernel

def leaf1440 : Leaf 80 where
  rectangle := ⟨(11/25),(9/20),(27/32),(7/8)⟩
  data := momentData0547
  roots := ![3571906437333498642365,108184932411814091851303,2372944339795334583266,65523292823153288708869,77343399948441873165174]
  phase_lower := by decide +kernel
  phase_upper := by decide +kernel
  accepted := by decide +kernel

def leaf1441 : Leaf 80 where
  rectangle := ⟨(11/25),(9/20),(13/16),(27/32)⟩
  data := momentData0547
  roots := ![3571906437333498642365,108184932411814091851303,2372944339795334583266,65523292823153288708869,77343399948441873165174]
  phase_lower := by decide +kernel
  phase_upper := by decide +kernel
  accepted := by decide +kernel

def leaf1442 : Leaf 80 where
  rectangle := ⟨(9/20),(23/50),(25/32),(13/16)⟩
  data := momentData0548
  roots := ![2896152878221940700886,46562832558383602040925,11919814766102968104504,44920004569197020322669,79774622510565644335826]
  phase_lower := by decide +kernel
  phase_upper := by decide +kernel
  accepted := by decide +kernel

def leaf1443 : Leaf 80 where
  rectangle := ⟨(9/20),(23/50),(3/4),(25/32)⟩
  data := momentData0548
  roots := ![2896152878221940700886,46562832558383602040925,11919814766102968104504,44920004569197020322669,79774622510565644335826]
  phase_lower := by decide +kernel
  phase_upper := by decide +kernel
  accepted := by decide +kernel

def leaf1444 : Leaf 80 where
  rectangle := ⟨(11/25),(9/20),(25/32),(13/16)⟩
  data := momentData0549
  roots := ![2890929355889111329320,57242385058641073250843,2554220875713508432210,45115555976030059944607,75037487113464773656334]
  phase_lower := by decide +kernel
  phase_upper := by decide +kernel
  accepted := by decide +kernel

def leaf1445 : Leaf 80 where
  rectangle := ⟨(11/25),(9/20),(3/4),(25/32)⟩
  data := momentData0549
  roots := ![2890929355889111329320,57242385058641073250843,2554220875713508432210,45115555976030059944607,75037487113464773656334]
  phase_lower := by decide +kernel
  phase_upper := by decide +kernel
  accepted := by decide +kernel

def leaf1446 : Leaf 80 where
  rectangle := ⟨(47/100),(12/25),(11/16),(3/4)⟩
  data := momentData0552
  roots := ![2616874815260299330744,1736473048842377555305,34638763032631102146490,48311627006185651341529,87499261667862279120994]
  phase_lower := by decide +kernel
  phase_upper := by decide +kernel
  accepted := by decide +kernel

def leaf1447 : Leaf 80 where
  rectangle := ⟨(23/50),(47/100),(11/16),(3/4)⟩
  data := momentData0553
  roots := ![2502116291314826791481,1659580385489504163836,32852256846794280941696,45694566226935043342629,81280037412256019976982]
  phase_lower := by decide +kernel
  phase_upper := by decide +kernel
  accepted := by decide +kernel

def leaf1448 : Leaf 80 where
  rectangle := ⟨(23/50),(12/25),(5/8),(11/16)⟩
  data := momentData0551
  roots := ![5147518293044592638557,3042600542775050281761,43839085524570419375317,47064695997495294357955,76208182388042129181321]
  phase_lower := by decide +kernel
  phase_upper := by decide +kernel
  accepted := by decide +kernel

def leaf1449 : Leaf 80 where
  rectangle := ⟨(9/20),(23/50),(23/32),(3/4)⟩
  data := momentData0555
  roots := ![2373449437574262723662,1459865193267006010419,38241697851829431749352,32498845621511952220152,67936231171377838506644]
  phase_lower := by decide +kernel
  phase_upper := by decide +kernel
  accepted := by decide +kernel

def leaf1450 : Leaf 80 where
  rectangle := ⟨(9/20),(23/50),(11/16),(23/32)⟩
  data := momentData0555
  roots := ![2373449437574262723662,1459865193267006010419,38241697851829431749352,32498845621511952220152,67936231171377838506644]
  phase_lower := by decide +kernel
  phase_upper := by decide +kernel
  accepted := by decide +kernel

def leaf1451 : Leaf 80 where
  rectangle := ⟨(11/25),(9/20),(23/32),(3/4)⟩
  data := momentData0556
  roots := ![2259618178236150247405,1405015922529617717763,36277168180973746638579,30411578384526869595724,63176061400374934338156]
  phase_lower := by decide +kernel
  phase_upper := by decide +kernel
  accepted := by decide +kernel

def leaf1452 : Leaf 80 where
  rectangle := ⟨(11/25),(9/20),(11/16),(23/32)⟩
  data := momentData0556
  roots := ![2259618178236150247405,1405015922529617717763,36277168180973746638579,30411578384526869595724,63176061400374934338156]
  phase_lower := by decide +kernel
  phase_upper := by decide +kernel
  accepted := by decide +kernel

def leaf1453 : Leaf 80 where
  rectangle := ⟨(9/20),(23/50),(5/8),(11/16)⟩
  data := momentData0554
  roots := ![3890519459449776125760,2445506961959523664129,46049240929844317478536,34001594324228868102076,57524457805459907140728]
  phase_lower := by decide +kernel
  phase_upper := by decide +kernel
  accepted := by decide +kernel

def leaf1454 : Leaf 80 where
  rectangle := ⟨(11/25),(9/20),(5/8),(11/16)⟩
  data := momentData0557
  roots := ![2254132454827878811035,1184748575743493522180,42511063187807049874953,38546759934080834647994,55027069644228577414422]
  phase_lower := by decide +kernel
  phase_upper := by decide +kernel
  accepted := by decide +kernel

def leaf1455 : Leaf 80 where
  rectangle := ⟨(23/50),(12/25),(9/16),(5/8)⟩
  data := momentData0558
  roots := ![4075181963689101580870,5691680704045723094368,193548815165948064283741,79163142566139626477422,62086498884328602453807]
  phase_lower := by decide +kernel
  phase_upper := by decide +kernel
  accepted := by decide +kernel

def leaf1456 : Leaf 80 where
  rectangle := ⟨(23/50),(12/25),(1/2),(9/16)⟩
  data := momentData0558
  roots := ![4075181963689101580870,5691680704045723094368,193548815165948064283741,79163142566139626477422,62086498884328602453807]
  phase_lower := by decide +kernel
  phase_upper := by decide +kernel
  accepted := by decide +kernel

def leaf1457 : Leaf 80 where
  rectangle := ⟨(9/20),(23/50),(9/16),(5/8)⟩
  data := momentData0557
  roots := ![5256244116746465527036,3616662605461442627260,48192103134358737007541,39619091507962744954459,56696856157065978299432]
  phase_lower := by decide +kernel
  phase_upper := by decide +kernel
  accepted := by decide +kernel

def leaf1458 : Leaf 80 where
  rectangle := ⟨(11/25),(9/20),(9/16),(5/8)⟩
  data := momentData0557
  roots := ![2254132454827878811035,1184748575743493522180,42511063187807049874953,38546759934080834647994,55027069644228577414422]
  phase_lower := by decide +kernel
  phase_upper := by decide +kernel
  accepted := by decide +kernel

def leaf1459 : Leaf 80 where
  rectangle := ⟨(11/25),(23/50),(1/2),(9/16)⟩
  data := momentData0559
  roots := ![3818516235196533970307,5490285772551158593115,182027963550777506031265,82868077380609834571480,67156062975135199201506]
  phase_lower := by decide +kernel
  phase_upper := by decide +kernel
  accepted := by decide +kernel

def leaf1460 : Leaf 80 where
  rectangle := ⟨(11/25),(12/25),(3/8),(1/2)⟩
  data := momentData0560
  roots := ![7874274053171056822609,12271884968796999066421,222509315659512759749373,120684407541523508464246,118422196304656280955155]
  phase_lower := by decide +kernel
  phase_upper := by decide +kernel
  accepted := by decide +kernel

def leaf1461 : Leaf 80 where
  rectangle := ⟨(11/25),(12/25),(1/4),(3/8)⟩
  data := momentData0560
  roots := ![7874274053171056822609,12271884968796999066421,222509315659512759749373,120684407541523508464246,118422196304656280955155]
  phase_lower := by decide +kernel
  phase_upper := by decide +kernel
  accepted := by decide +kernel

def leaf1462 : Leaf 80 where
  rectangle := ⟨(11/25),(12/25),0,(1/4)⟩
  data := momentData0561
  roots := ![322747753698743152776311,1496748309669081429667,64896402932760901461978,69498574860237681559458,26036611817057283455750]
  phase_lower := by decide +kernel
  phase_upper := by decide +kernel
  accepted := by decide +kernel

def leaf1463 : Leaf 80 where
  rectangle := ⟨(51/100),(13/25),(15/16),1⟩
  data := momentData0564
  roots := ![8439334370057089249094,136877763193939230182419,6231109297297644059689,108322159938663892679325,131355164560503487442047]
  phase_lower := by decide +kernel
  phase_upper := by decide +kernel
  accepted := by decide +kernel

def leaf1464 : Leaf 80 where
  rectangle := ⟨(1/2),(51/100),(15/16),1⟩
  data := momentData0564
  roots := ![8116912967565650569203,128581898590852600998806,5988796704271362820253,107662209480530692255625,128209987833655183901134]
  phase_lower := by decide +kernel
  phase_upper := by decide +kernel
  accepted := by decide +kernel

def leaf1465 : Leaf 80 where
  rectangle := ⟨(51/100),(13/25),(7/8),(15/16)⟩
  data := momentData0564
  roots := ![8439334370057089249094,136877763193939230182419,6231109297297644059689,108322159938663892679325,131355164560503487442047]
  phase_lower := by decide +kernel
  phase_upper := by decide +kernel
  accepted := by decide +kernel

def leaf1466 : Leaf 80 where
  rectangle := ⟨(1/2),(51/100),(7/8),(15/16)⟩
  data := momentData0564
  roots := ![8116912967565650569203,128581898590852600998806,5988796704271362820253,107662209480530692255625,128209987833655183901134]
  phase_lower := by decide +kernel
  phase_upper := by decide +kernel
  accepted := by decide +kernel

def leaf1467 : Leaf 80 where
  rectangle := ⟨(49/100),(1/2),(15/16),1⟩
  data := momentData0565
  roots := ![8132952394347825412388,144590276478737429504263,6100086030731737546567,111029676050668036788296,125418447064521661207216]
  phase_lower := by decide +kernel
  phase_upper := by decide +kernel
  accepted := by decide +kernel

def leaf1468 : Leaf 80 where
  rectangle := ⟨(12/25),(49/100),(15/16),1⟩
  data := momentData0565
  roots := ![7811503387289733819915,135786653598460970189873,5854896497092752284436,109706090946520375369462,122220109919763815092569]
  phase_lower := by decide +kernel
  phase_upper := by decide +kernel
  accepted := by decide +kernel

def leaf1469 : Leaf 80 where
  rectangle := ⟨(49/100),(1/2),(7/8),(15/16)⟩
  data := momentData0565
  roots := ![8132952394347825412388,144590276478737429504263,6100086030731737546567,111029676050668036788296,125418447064521661207216]
  phase_lower := by decide +kernel
  phase_upper := by decide +kernel
  accepted := by decide +kernel

def leaf1470 : Leaf 80 where
  rectangle := ⟨(12/25),(49/100),(7/8),(15/16)⟩
  data := momentData0565
  roots := ![7811503387289733819915,135786653598460970189873,5854896497092752284436,109706090946520375369462,122220109919763815092569]
  phase_lower := by decide +kernel
  phase_upper := by decide +kernel
  accepted := by decide +kernel

def leaf1471 : Leaf 80 where
  rectangle := ⟨(51/100),(13/25),(13/16),(7/8)⟩
  data := momentData0567
  roots := ![3336265712684195650386,22194803630179668849738,24116326026928820710445,82317857917417406593519,136565579367748035145520]
  phase_lower := by decide +kernel
  phase_upper := by decide +kernel
  accepted := by decide +kernel

end Erdos513.Certificates.ArithmeticA2Data
