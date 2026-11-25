import Erdos513.Certificates.ArithmeticA8Moments13

/- Original A8 rows, Howe--Huffman--Kohlmeyer--Kruer, Hexagon 2611.00583v1.
AI-assisted certificate generation. Every proof field is kernel checked;
the external arithmetic only proposes witnesses. -/
set_option maxHeartbeats 0
set_option maxRecDepth 300000
set_option Elab.async false

namespace Erdos513.Certificates.ArithmeticA8Data
open ArithmeticA6Certificate ArithmeticRows EndpointInterval
open ArithmeticGroupedMoments

def leaf1472 : Leaf 80 where
  rectangle := ⟨(993/3200),(497/1600),(4133/6400),(2069/3200)⟩
  data := momentData0110
  roots := ![272341804175887505442,370259507748685672,1448594213358838310456,5148255584518279409,6533635143321244667]
  phase_lower := by decide +kernel
  phase_upper := by decide +kernel
  accepted := by decide +kernel

def leaf1473 : Leaf 80 where
  rectangle := ⟨(993/3200),(497/1600),(129/200),(4133/6400)⟩
  data := momentData0110
  roots := ![284015261057348120974,365290294454157916,1448604291701015096503,5148255584518279409,6533635143321244667]
  phase_lower := by decide +kernel
  phase_upper := by decide +kernel
  accepted := by decide +kernel

def leaf1474 : Leaf 80 where
  rectangle := ⟨(31/100),(993/3200),(4133/6400),(2069/3200)⟩
  data := momentData0110
  roots := ![265628457169404212463,1560667326894215802,1448562310315568884920,5148313116162385364,6533634980643085801]
  phase_lower := by decide +kernel
  phase_upper := by decide +kernel
  accepted := by decide +kernel

def leaf1475 : Leaf 80 where
  rectangle := ⟨(31/100),(993/3200),(129/200),(4133/6400)⟩
  data := momentData0110
  roots := ![277224793744864692793,1561790098285878045,1448572387800928501343,5148313116162385364,6533634980643085801]
  phase_lower := by decide +kernel
  phase_upper := by decide +kernel
  accepted := by decide +kernel

def leaf1476 : Leaf 80 where
  rectangle := ⟨(51/160),(8/25),(1027/1600),(129/200)⟩
  data := momentData0110
  roots := ![657353930697453610170,5873205146528482402,1474066399809706477264,5146625315594787654,6533640430674819432]
  phase_lower := by decide +kernel
  phase_upper := by decide +kernel
  accepted := by decide +kernel

def leaf1477 : Leaf 80 where
  rectangle := ⟨(51/160),(8/25),(511/800),(1027/1600)⟩
  data := momentData0110
  roots := ![715640528320090423424,5207703720809539413,1474213826637929789441,5146625315594787654,6533640430674819432]
  phase_lower := by decide +kernel
  phase_upper := by decide +kernel
  accepted := by decide +kernel

def leaf1478 : Leaf 80 where
  rectangle := ⟨(127/400),(51/160),(1027/1600),(129/200)⟩
  data := momentData0110
  roots := ![627791254830719352157,5247484283509893262,1473924936414678999034,5146879792634597182,6533639680910047034]
  phase_lower := by decide +kernel
  phase_upper := by decide +kernel
  accepted := by decide +kernel

def leaf1479 : Leaf 80 where
  rectangle := ⟨(127/400),(51/160),(511/800),(1027/1600)⟩
  data := momentData0110
  roots := ![684804902273135339633,4670701057958464432,1474072305027570909588,5146879792634597182,6533639680910047034]
  phase_lower := by decide +kernel
  phase_upper := by decide +kernel
  accepted := by decide +kernel

def leaf1480 : Leaf 80 where
  rectangle := ⟨(51/160),(8/25),(1017/1600),(511/800)⟩
  data := momentData0110
  roots := ![775572082625834180921,4539432836590056903,1474348204153550986133,5146625315594787654,6533640430674819432]
  phase_lower := by decide +kernel
  phase_upper := by decide +kernel
  accepted := by decide +kernel

def leaf1481 : Leaf 80 where
  rectangle := ⟨(51/160),(8/25),(253/400),(1017/1600)⟩
  data := momentData0110
  roots := ![837156554498818690579,3868502539396122711,1474469208778998088577,5146625315594787654,6533640430674819432]
  phase_lower := by decide +kernel
  phase_upper := by decide +kernel
  accepted := by decide +kernel

def leaf1482 : Leaf 80 where
  rectangle := ⟨(127/400),(51/160),(1017/1600),(511/800)⟩
  data := momentData0110
  roots := ![743462263153975076241,4091489551718423448,1474206625083237621542,5146879792634597182,6533639680910047034]
  phase_lower := by decide +kernel
  phase_upper := by decide +kernel
  accepted := by decide +kernel

def leaf1483 : Leaf 80 where
  rectangle := ⟨(127/400),(51/160),(253/400),(1017/1600)⟩
  data := momentData0110
  roots := ![803771416726930010092,3509944906362678403,1474327573063591285323,5146879792634597182,6533639680910047034]
  phase_lower := by decide +kernel
  phase_upper := by decide +kernel
  accepted := by decide +kernel

def leaf1484 : Leaf 80 where
  rectangle := ⟨(253/800),(127/400),(1027/1600),(129/200)⟩
  data := momentData0110
  roots := ![598343323172676001113,4626611527359049049,1473785134146450180714,5147130296666701476,6533638945702410888]
  phase_lower := by decide +kernel
  phase_upper := by decide +kernel
  accepted := by decide +kernel

def leaf1485 : Leaf 80 where
  rectangle := ⟨(253/800),(127/400),(511/800),(1027/1600)⟩
  data := momentData0110
  roots := ![654089011391945889688,4137853262879336353,1473932445215293998958,5147130296666701476,6533638945702410888]
  phase_lower := by decide +kernel
  phase_upper := by decide +kernel
  accepted := by decide +kernel

def leaf1486 : Leaf 80 where
  rectangle := ⟨(101/320),(253/800),(1027/1600),(129/200)⟩
  data := momentData0110
  roots := ![538042595582899190261,3364241469916384583,1473646144091027766894,5147245656544011886,6533638218323262447]
  phase_lower := by decide +kernel
  phase_upper := by decide +kernel
  accepted := by decide +kernel

def leaf1487 : Leaf 80 where
  rectangle := ⟨(63/200),(101/320),(2059/3200),(129/200)⟩
  data := momentData0110
  roots := ![455871190941345905373,3036810393055333517,1457270898538563726255,5147368524043188488,6533637863252218755]
  phase_lower := by decide +kernel
  phase_upper := by decide +kernel
  accepted := by decide +kernel

def leaf1488 : Leaf 80 where
  rectangle := ⟨(63/200),(101/320),(1027/1600),(2059/3200)⟩
  data := momentData0110
  roots := ![482343060241785518685,2856656552347748241,1457309018577466395747,5147368524043188488,6533637863252218755]
  phase_lower := by decide +kernel
  phase_upper := by decide +kernel
  accepted := by decide +kernel

def leaf1489 : Leaf 80 where
  rectangle := ⟨(101/320),(253/800),(511/800),(1027/1600)⟩
  data := momentData0110
  roots := ![592807753854002502037,2960706170027475225,1473793303589627788752,5147245656544011886,6533638218323262447]
  phase_lower := by decide +kernel
  phase_upper := by decide +kernel
  accepted := by decide +kernel

def leaf1490 : Leaf 80 where
  rectangle := ⟨(63/200),(101/320),(2049/3200),(1027/1600)⟩
  data := momentData0110
  roots := ![509224362822889703156,2676123630899943241,1457345522997282031041,5147368524043188488,6533637863252218755]
  phase_lower := by decide +kernel
  phase_upper := by decide +kernel
  accepted := by decide +kernel

def leaf1491 : Leaf 80 where
  rectangle := ⟨(63/200),(101/320),(511/800),(2049/3200)⟩
  data := momentData0110
  roots := ![536516170267053816244,2495218975391400333,1457380391035479925992,5147368524043188488,6533637863252218755]
  phase_lower := by decide +kernel
  phase_upper := by decide +kernel
  accepted := by decide +kernel

def leaf1492 : Leaf 80 where
  rectangle := ⟨(253/800),(127/400),(1017/1600),(511/800)⟩
  data := momentData0110
  roots := ![711477174770937331877,3647005236927632694,1474066708474041244987,5147130296666701476,6533638945702410888]
  phase_lower := by decide +kernel
  phase_upper := by decide +kernel
  accepted := by decide +kernel

def leaf1493 : Leaf 80 where
  rectangle := ⟨(507/1600),(127/400),(253/400),(1017/1600)⟩
  data := momentData0110
  roots := ![740286088504319057036,2496634938735480806,1474186483545190945776,5146996987140673127,6533638939071084481]
  phase_lower := by decide +kernel
  phase_upper := by decide +kernel
  accepted := by decide +kernel

def leaf1494 : Leaf 80 where
  rectangle := ⟨(253/800),(507/1600),(253/400),(1017/1600)⟩
  data := momentData0110
  roots := ![723766718646133398209,2322361989237475700,1474117123440312387302,5147121812840944635,6533638576920237989]
  phase_lower := by decide +kernel
  phase_upper := by decide +kernel
  accepted := by decide +kernel

def leaf1495 : Leaf 80 where
  rectangle := ⟨(101/320),(253/800),(2039/3200),(511/800)⟩
  data := momentData0110
  roots := ![579670048115628206115,2527408675386301685,1457481286587892952665,5147245656544011886,6533638218323262447]
  phase_lower := by decide +kernel
  phase_upper := by decide +kernel
  accepted := by decide +kernel

def leaf1496 : Leaf 80 where
  rectangle := ⟨(101/320),(253/800),(1017/1600),(2039/3200)⟩
  data := momentData0110
  roots := ![608101000823452878300,2323893672625385435,1457512827153499151601,5147245656544011886,6533638218323262447]
  phase_lower := by decide +kernel
  phase_upper := by decide +kernel
  accepted := by decide +kernel

def leaf1497 : Leaf 80 where
  rectangle := ⟨(63/200),(101/320),(2039/3200),(511/800)⟩
  data := momentData0110
  roots := ![564219545076705382722,2313950006804750505,1457413602084771169873,5147368524043188488,6533637863252218755]
  phase_lower := by decide +kernel
  phase_upper := by decide +kernel
  accepted := by decide +kernel

def leaf1498 : Leaf 80 where
  rectangle := ⟨(63/200),(101/320),(1017/1600),(2039/3200)⟩
  data := momentData0110
  roots := ![592335540539573293240,2132324220449967570,1457445135700833687393,5147368524043188488,6533637863252218755]
  phase_lower := by decide +kernel
  phase_upper := by decide +kernel
  accepted := by decide +kernel

def leaf1499 : Leaf 80 where
  rectangle := ⟨(101/320),(253/800),(2029/3200),(1017/1600)⟩
  data := momentData0110
  roots := ![636945755305172451299,2119990254784126136,1457542669961611198851,5147245656544011886,6533638218323262447]
  phase_lower := by decide +kernel
  phase_upper := by decide +kernel
  accepted := by decide +kernel

def leaf1500 : Leaf 80 where
  rectangle := ⟨(101/320),(253/800),(253/400),(2029/3200)⟩
  data := momentData0110
  roots := ![666205338605616141285,1915706999398799236,1457570794915392945268,5147245656544011886,6533638218323262447]
  phase_lower := by decide +kernel
  phase_upper := by decide +kernel
  accepted := by decide +kernel

def leaf1501 : Leaf 80 where
  rectangle := ⟨(63/200),(101/320),(2029/3200),(1017/1600)⟩
  data := momentData0110
  roots := ![620865200593352446486,1950349185980638024,1457474971610094171815,5147368524043188488,6533637863252218755]
  phase_lower := by decide +kernel
  phase_upper := by decide +kernel
  accepted := by decide +kernel

def leaf1502 : Leaf 80 where
  rectangle := ⟨(63/200),(101/320),(253/400),(2029/3200)⟩
  data := momentData0110
  roots := ![649809559689770795871,1768032547402207302,1457503089717564889451,5147368524043188488,6533637863252218755]
  phase_lower := by decide +kernel
  phase_upper := by decide +kernel
  accepted := by decide +kernel

def leaf1503 : Leaf 80 where
  rectangle := ⟨(51/160),(8/25),(1007/1600),(253/400)⟩
  data := momentData0110
  roots := ![900401747851323400486,3195025075463137982,1474576522313171379425,5146625315594787654,6533640430674819432]
  phase_lower := by decide +kernel
  phase_upper := by decide +kernel
  accepted := by decide +kernel

def leaf1504 : Leaf 80 where
  rectangle := ⟨(51/160),(8/25),(501/800),(1007/1600)⟩
  data := momentData0110
  roots := ![965315305260950176362,2519114892074482871,1474669832416553217145,5146625315594787654,6533640430674819432]
  phase_lower := by decide +kernel
  phase_upper := by decide +kernel
  accepted := by decide +kernel

def leaf1505 : Leaf 80 where
  rectangle := ⟨(127/400),(51/160),(1007/1600),(253/400)⟩
  data := momentData0110
  roots := ![865740287000651022331,2926164175023294413,1474434830827336465656,5146879792634597182,6533639680910047034]
  phase_lower := by decide +kernel
  phase_upper := by decide +kernel
  accepted := by decide +kernel

def leaf1506 : Leaf 80 where
  rectangle := ⟨(127/400),(51/160),(501/800),(2009/3200)⟩
  data := momentData0110
  roots := ![888158848530866246885,2004340574749536881,1457942042690380042480,5146879792634597182,6533639680910047034]
  phase_lower := by decide +kernel
  phase_upper := by decide +kernel
  accepted := by decide +kernel

def leaf1507 : Leaf 80 where
  rectangle := ⟨(127/400),(51/160),(2009/3200),(1007/1600)⟩
  data := momentData0110
  roots := ![856110197641252586185,2298550770570786605,1457920924571405056200,5146879792634597182,6533639680910047034]
  phase_lower := by decide +kernel
  phase_upper := by decide +kernel
  accepted := by decide +kernel

def leaf1508 : Leaf 80 where
  rectangle := ⟨(51/160),(8/25),(997/1600),(501/800)⟩
  data := momentData0110
  roots := ![1031904703572874624814,1840888636928143279,1474748833102603470460,5146625315594787654,6533640430674819432]
  phase_lower := by decide +kernel
  phase_upper := by decide +kernel
  accepted := by decide +kernel

def leaf1509 : Leaf 80 where
  rectangle := ⟨(511/1600),(8/25),(31/50),(997/1600)⟩
  data := momentData0110
  roots := ![1070910438027157367071,485946277138867284,1474811793633099871692,5146487747701271227,6533640423777419999]
  phase_lower := by decide +kernel
  phase_upper := by decide +kernel
  accepted := by decide +kernel

def leaf1510 : Leaf 80 where
  rectangle := ⟨(51/160),(511/1600),(1989/3200),(997/1600)⟩
  data := momentData0110
  roots := ![976298954092081440188,439915946101899353,1458062780070147557858,5146616559780094077,6533640047128460880]
  phase_lower := by decide +kernel
  phase_upper := by decide +kernel
  accepted := by decide +kernel

def leaf1511 : Leaf 80 where
  rectangle := ⟨(51/160),(511/1600),(31/50),(1989/3200)⟩
  data := momentData0110
  roots := ![1010502283763738653490,120399062283587000,1458076495119199797107,5146616559780094077,6533640047128460880]
  phase_lower := by decide +kernel
  phase_upper := by decide +kernel
  accepted := by decide +kernel

def leaf1512 : Leaf 80 where
  rectangle := ⟨(509/1600),(51/160),(997/1600),(501/800)⟩
  data := momentData0110
  roots := ![965231775681622001381,1084504358377644042,1474605680187383899787,5146744366460535183,6533639674146794278]
  phase_lower := by decide +kernel
  phase_upper := by decide +kernel
  accepted := by decide +kernel

def leaf1513 : Leaf 80 where
  rectangle := ⟨(127/400),(509/1600),(1999/3200),(501/800)⟩
  data := momentData0110
  roots := ![872894344736478159224,1001659025372418800,1457890610698231753333,5146871173626800060,6533639304803741015]
  phase_lower := by decide +kernel
  phase_upper := by decide +kernel
  accepted := by decide +kernel

def leaf1514 : Leaf 80 where
  rectangle := ⟨(127/400),(509/1600),(997/1600),(1999/3200)⟩
  data := momentData0110
  roots := ![905615202813004043288,728226095944901900,1457908037199420358578,5146871173626800060,6533639304803741015]
  phase_lower := by decide +kernel
  phase_upper := by decide +kernel
  accepted := by decide +kernel

def leaf1515 : Leaf 80 where
  rectangle := ⟨(509/1600),(51/160),(1989/3200),(997/1600)⟩
  data := momentData0110
  roots := ![957510146455371358217,447165046222293792,1457992989852500416377,5146744366460535183,6533639674146794278]
  phase_lower := by decide +kernel
  phase_upper := by decide +kernel
  accepted := by decide +kernel

def leaf1516 : Leaf 80 where
  rectangle := ⟨(509/1600),(51/160),(31/50),(1989/3200)⟩
  data := momentData0110
  roots := ![991394358286400441122,150328098455142470,1458006698353662753564,5146744366460535183,6533639674146794278]
  phase_lower := by decide +kernel
  phase_upper := by decide +kernel
  accepted := by decide +kernel

def leaf1517 : Leaf 80 where
  rectangle := ⟨(127/400),(509/1600),(1989/3200),(997/1600)⟩
  data := momentData0110
  roots := ![938758030607868540770,454380599861785241,1457923610638610440068,5146871173626800060,6533639304803741015]
  phase_lower := by decide +kernel
  phase_upper := by decide +kernel
  accepted := by decide +kernel

def leaf1518 : Leaf 80 where
  rectangle := ⟨(127/400),(509/1600),(31/50),(1989/3200)⟩
  data := momentData0110
  roots := ![972323750294080486119,180134815959030723,1457937312629951311897,5146871173626800060,6533639304803741015]
  phase_lower := by decide +kernel
  phase_upper := by decide +kernel
  accepted := by decide +kernel

def leaf1519 : Leaf 80 where
  rectangle := ⟨(507/1600),(127/400),(1007/1600),(253/400)⟩
  data := momentData0110
  roots := ![801276904178923467445,2000057602497993026,1474293607017834325429,5146996987140673127,6533638939071084481]
  phase_lower := by decide +kernel
  phase_upper := by decide +kernel
  accepted := by decide +kernel

def leaf1520 : Leaf 80 where
  rectangle := ⟨(253/800),(507/1600),(2019/3200),(253/400)⟩
  data := momentData0110
  roots := ![712624834598544857371,1837215658670496527,1457665298354068816835,5147121812840944635,6533638576920237989]
  phase_lower := by decide +kernel
  phase_upper := by decide +kernel
  accepted := by decide +kernel

def leaf1521 : Leaf 80 where
  rectangle := ⟨(253/800),(507/1600),(1007/1600),(2019/3200)⟩
  data := momentData0110
  roots := ![743033203784911783914,1610071251121919325,1457689934837767052746,5147121812840944635,6533638576920237989]
  phase_lower := by decide +kernel
  phase_upper := by decide +kernel
  accepted := by decide +kernel

def leaf1522 : Leaf 80 where
  rectangle := ⟨(507/1600),(127/400),(2009/3200),(1007/1600)⟩
  data := momentData0110
  roots := ![791270068184214285193,1464728640710426965,1457781329971273699543,5146996987140673127,6533638939071084481]
  phase_lower := by decide +kernel
  phase_upper := by decide +kernel
  accepted := by decide +kernel

def leaf1523 : Leaf 80 where
  rectangle := ⟨(507/1600),(127/400),(501/800),(2009/3200)⟩
  data := momentData0110
  roots := ![822832253119203248623,1214530512508244624,1457802399740305860130,5146996987140673127,6533638939071084481]
  phase_lower := by decide +kernel
  phase_upper := by decide +kernel
  accepted := by decide +kernel

def leaf1524 : Leaf 80 where
  rectangle := ⟨(253/800),(507/1600),(2009/3200),(1007/1600)⟩
  data := momentData0110
  roots := ![773859531771031914696,1382537718167937294,1457712794268826850011,5147121812840944635,6533638576920237989]
  phase_lower := by decide +kernel
  phase_upper := by decide +kernel
  accepted := by decide +kernel

def leaf1525 : Leaf 80 where
  rectangle := ⟨(253/800),(507/1600),(501/800),(2009/3200)⟩
  data := momentData0110
  roots := ![805104798438002610025,1154624942809956121,1457733857342257172054,5147121812840944635,6533638576920237989]
  phase_lower := by decide +kernel
  phase_upper := by decide +kernel
  accepted := by decide +kernel

def leaf1526 : Leaf 80 where
  rectangle := ⟨(101/320),(253/800),(2019/3200),(253/400)⟩
  data := momentData0110
  roots := ![695880768093781542788,1711052567209393429,1457597182104478978758,5147245656544011886,6533638218323262447]
  phase_lower := by decide +kernel
  phase_upper := by decide +kernel
  accepted := by decide +kernel

def leaf1527 : Leaf 80 where
  rectangle := ⟨(101/320),(253/800),(1007/1600),(2019/3200)⟩
  data := momentData0110
  roots := ![725973051325714464422,1506035702148516044,1457621811812915376594,5147245656544011886,6533638218323262447]
  phase_lower := by decide +kernel
  phase_upper := by decide +kernel
  accepted := by decide +kernel

def leaf1528 : Leaf 80 where
  rectangle := ⟨(63/200),(101/320),(2019/3200),(253/400)⟩
  data := momentData0110
  roots := ![679169642658065927804,1585382023072102575,1457529470114733273939,5147368524043188488,6533637863252218755]
  phase_lower := by decide +kernel
  phase_upper := by decide +kernel
  accepted := by decide +kernel

def leaf1529 : Leaf 80 where
  rectangle := ⟨(63/200),(101/320),(1007/1600),(2019/3200)⟩
  data := momentData0110
  roots := ![708946464567878465909,1402405405691632186,1457554093087502168449,5147368524043188488,6533637863252218755]
  phase_lower := by decide +kernel
  phase_upper := by decide +kernel
  accepted := by decide +kernel

def leaf1530 : Leaf 80 where
  rectangle := ⟨(101/320),(253/800),(2009/3200),(1007/1600)⟩
  data := momentData0110
  roots := ![756483185906817074375,1300665231320963005,1457644664527148911235,5147245656544011886,6533638218323262447]
  phase_lower := by decide +kernel
  phase_upper := by decide +kernel
  accepted := by decide +kernel

def leaf1531 : Leaf 80 where
  rectangle := ⟨(101/320),(253/800),(501/800),(2009/3200)⟩
  data := momentData0110
  roots := ![787412159353592034478,1094950064973841700,1457665720944062446617,5147245656544011886,6533638218323262447]
  phase_lower := by decide +kernel
  phase_upper := by decide +kernel
  accepted := by decide +kernel

def leaf1532 : Leaf 80 where
  rectangle := ⟨(63/200),(101/320),(2009/3200),(1007/1600)⟩
  data := momentData0110
  roots := ![739141030591569764222,1219110562289561912,1457576939124178513517,5147368524043188488,6533637863252218755]
  phase_lower := by decide +kernel
  phase_upper := by decide +kernel
  accepted := by decide +kernel

def leaf1533 : Leaf 80 where
  rectangle := ⟨(63/200),(101/320),(501/800),(2009/3200)⟩
  data := momentData0110
  roots := ![769754335865971521979,1035505434197268204,1457597988923508217579,5147368524043188488,6533637863252218755]
  phase_lower := by decide +kernel
  phase_upper := by decide +kernel
  accepted := by decide +kernel

def leaf1534 : Leaf 80 where
  rectangle := ⟨(507/1600),(127/400),(1999/3200),(501/800)⟩
  data := momentData0110
  roots := ![854814438646281990426,963929419171116733,1457821654002696505582,5146996987140673127,6533638939071084481]
  phase_lower := by decide +kernel
  phase_upper := by decide +kernel
  accepted := by decide +kernel

def leaf1535 : Leaf 80 where
  rectangle := ⟨(507/1600),(127/400),(997/1600),(1999/3200)⟩
  data := momentData0110
  roots := ![887217576187169497225,712936421987781845,1457839073896712859102,5146996987140673127,6533638939071084481]
  phase_lower := by decide +kernel
  phase_upper := by decide +kernel
  accepted := by decide +kernel

end Erdos513.Certificates.ArithmeticA8Data
