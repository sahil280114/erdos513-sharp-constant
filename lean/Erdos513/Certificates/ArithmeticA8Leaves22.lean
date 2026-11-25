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

def leaf1408 : Leaf 80 where
  rectangle := ⟨(5/16),(501/1600),(2069/3200),(1037/1600)⟩
  data := momentData0110
  roots := ![350162325609764233294,2033787005445947543,1456923334208968352937,5147850347080766252,6533636477673298317]
  phase_lower := by decide +kernel
  phase_upper := by decide +kernel
  accepted := by decide +kernel

def leaf1409 : Leaf 80 where
  rectangle := ⟨(5/16),(501/1600),(129/200),(2069/3200)⟩
  data := momentData0110
  roots := ![374568869133969632947,1940099957206153173,1456964594174287981225,5147850347080766252,6533636477673298317]
  phase_lower := by decide +kernel
  phase_upper := by decide +kernel
  accepted := by decide +kernel

def leaf1410 : Leaf 80 where
  rectangle := ⟨(499/1600),(5/16),(2099/3200),(263/400)⟩
  data := momentData0110
  roots := ![200627476981148304023,2127684319447024635,1456578320997222916750,5147968419673065987,6533636139818007801]
  phase_lower := by decide +kernel
  phase_upper := by decide +kernel
  accepted := by decide +kernel

def leaf1411 : Leaf 80 where
  rectangle := ⟨(499/1600),(5/16),(1047/1600),(2099/3200)⟩
  data := momentData0110
  roots := ![222309027520171330650,2056304203234460838,1456628565974290560684,5147968419673065987,6533636139818007801]
  phase_lower := by decide +kernel
  phase_upper := by decide +kernel
  accepted := by decide +kernel

def leaf1412 : Leaf 80 where
  rectangle := ⟨(249/800),(499/1600),(2099/3200),(263/400)⟩
  data := momentData0110
  roots := ![189081065949081382261,1666063966423176110,1456513110914061030921,5148085550349220582,6533635805324344840]
  phase_lower := by decide +kernel
  phase_upper := by decide +kernel
  accepted := by decide +kernel

def leaf1413 : Leaf 80 where
  rectangle := ⟨(249/800),(499/1600),(1047/1600),(2099/3200)⟩
  data := momentData0110
  roots := ![210453579136857449315,1615529601102596734,1456563348731769454297,5148085550349220582,6533635805324344840]
  phase_lower := by decide +kernel
  phase_upper := by decide +kernel
  accepted := by decide +kernel

def leaf1414 : Leaf 80 where
  rectangle := ⟨(499/1600),(5/16),(2089/3200),(1047/1600)⟩
  data := momentData0110
  roots := ![244390024820367486899,1984734363413398147,1456677366257318262455,5147968419673065987,6533636139818007801]
  phase_lower := by decide +kernel
  phase_upper := by decide +kernel
  accepted := by decide +kernel

def leaf1415 : Leaf 80 where
  rectangle := ⟨(499/1600),(5/16),(521/800),(2089/3200)⟩
  data := momentData0110
  roots := ![266871641973735485246,1912977465830915306,1456724700121136012494,5147968419673065987,6533636139818007801]
  phase_lower := by decide +kernel
  phase_upper := by decide +kernel
  accepted := by decide +kernel

def leaf1416 : Leaf 80 where
  rectangle := ⟨(249/800),(499/1600),(2089/3200),(1047/1600)⟩
  data := momentData0110
  roots := ![232225319823405182366,1564854020186366849,1456612141883541386976,5148085550349220582,6533635805324344840]
  phase_lower := by decide +kernel
  phase_upper := by decide +kernel
  accepted := by decide +kernel

def leaf1417 : Leaf 80 where
  rectangle := ⟨(249/800),(499/1600),(521/800),(2089/3200)⟩
  data := momentData0110
  roots := ![254397467789642415036,1514039081626499439,1456659468645905045203,5148085550349220582,6533635805324344840]
  phase_lower := by decide +kernel
  phase_upper := by decide +kernel
  accepted := by decide +kernel

def leaf1418 : Leaf 80 where
  rectangle := ⟨(199/640),(249/800),(4203/6400),(263/400)⟩
  data := momentData0110
  roots := ![130792910097171108351,894364497914496968,1448497119179838016546,5148139824485856666,6533635471141702048]
  phase_lower := by decide +kernel
  phase_upper := by decide +kernel
  accepted := by decide +kernel

def leaf1419 : Leaf 80 where
  rectangle := ⟨(199/640),(249/800),(2099/3200),(4203/6400)⟩
  data := momentData0110
  roots := ![141212596972377774907,879162306522440609,1448509834188621754957,5148139824485856666,6533635471141702048]
  phase_lower := by decide +kernel
  phase_upper := by decide +kernel
  accepted := by decide +kernel

def leaf1420 : Leaf 80 where
  rectangle := ⟨(497/1600),(199/640),(4203/6400),(263/400)⟩
  data := momentData0110
  roots := ![125145377718848432725,666458501324590345,1448465034631963123611,5148197820859424663,6533635306819642411]
  phase_lower := by decide +kernel
  phase_upper := by decide +kernel
  accepted := by decide +kernel

def leaf1421 : Leaf 80 where
  rectangle := ⟨(497/1600),(199/640),(2099/3200),(4203/6400)⟩
  data := momentData0110
  roots := ![135488143231894186726,656432958233837058,1448477748750736145960,5148197820859424663,6533635306819642411]
  phase_lower := by decide +kernel
  phase_upper := by decide +kernel
  accepted := by decide +kernel

def leaf1422 : Leaf 80 where
  rectangle := ⟨(199/640),(249/800),(1047/1600),(2099/3200)⟩
  data := momentData0110
  roots := ![182814653943075543718,865648146085276869,1456498296231245642872,5148139824485856666,6533635471141702048]
  phase_lower := by decide +kernel
  phase_upper := by decide +kernel
  accepted := by decide +kernel

def leaf1423 : Leaf 80 where
  rectangle := ⟨(497/1600),(199/640),(4193/6400),(2099/3200)⟩
  data := momentData0110
  roots := ![145930509325824718643,646393217109955447,1448490283499864910631,5148197820859424663,6533635306819642411]
  phase_lower := by decide +kernel
  phase_upper := by decide +kernel
  accepted := by decide +kernel

def leaf1424 : Leaf 80 where
  rectangle := ⟨(497/1600),(199/640),(1047/1600),(4193/6400)⟩
  data := momentData0110
  roots := ![156472626055329435102,636339369089377351,1448502637507225287159,5148197820859424663,6533635306819642411]
  phase_lower := by decide +kernel
  phase_upper := by decide +kernel
  accepted := by decide +kernel

def leaf1425 : Leaf 80 where
  rectangle := ⟨(993/3200),(497/1600),(4203/6400),(263/400)⟩
  data := momentData0110
  roots := ![119503502333240150315,439013849033607775,1448433047043596338861,5148255584518279409,6533635143321244667]
  phase_lower := by decide +kernel
  phase_upper := by decide +kernel
  accepted := by decide +kernel

def leaf1426 : Leaf 80 where
  rectangle := ⟨(993/3200),(497/1600),(2099/3200),(4203/6400)⟩
  data := momentData0110
  roots := ![129769423786290930335,434154563582562144,1448445760274992055711,5148255584518279409,6533635143321244667]
  phase_lower := by decide +kernel
  phase_upper := by decide +kernel
  accepted := by decide +kernel

def leaf1427 : Leaf 80 where
  rectangle := ⟨(31/100),(993/3200),(4203/6400),(263/400)⟩
  data := momentData0110
  roots := ![113867283940346261121,1543266936438136142,1448401156217380515780,5148313116162385364,6533634980643085801]
  phase_lower := by decide +kernel
  phase_upper := by decide +kernel
  accepted := by decide +kernel

def leaf1428 : Leaf 80 where
  rectangle := ⟨(31/100),(993/3200),(2099/3200),(4203/6400)⟩
  data := momentData0110
  roots := ![124056438635568005735,1544612428556166546,1448413868564027160642,5148313116162385364,6533634980643085801]
  phase_lower := by decide +kernel
  phase_upper := by decide +kernel
  accepted := by decide +kernel

def leaf1429 : Leaf 80 where
  rectangle := ⟨(993/3200),(497/1600),(4193/6400),(2099/3200)⟩
  data := momentData0110
  roots := ![140134917818478118889,429287149289176733,1448458294138398637544,5148255584518279409,6533635143321244667]
  phase_lower := by decide +kernel
  phase_upper := by decide +kernel
  accepted := by decide +kernel

def leaf1430 : Leaf 80 where
  rectangle := ⟨(993/3200),(497/1600),(1047/1600),(4193/6400)⟩
  data := momentData0110
  roots := ![150600134896883374447,424411647657272135,1448470647261744509646,5148255584518279409,6533635143321244667]
  phase_lower := by decide +kernel
  phase_upper := by decide +kernel
  accepted := by decide +kernel

def leaf1431 : Leaf 80 where
  rectangle := ⟨(31/100),(993/3200),(4193/6400),(2099/3200)⟩
  data := momentData0110
  roots := ![134345137936434803999,1545942332733743751,1448426401544335291757,5148313116162385364,6533634980643085801]
  phase_lower := by decide +kernel
  phase_upper := by decide +kernel
  accepted := by decide +kernel

def leaf1432 : Leaf 80 where
  rectangle := ⟨(31/100),(993/3200),(1047/1600),(4193/6400)⟩
  data := momentData0110
  roots := ![144733532722005904931,1547256599306984275,1448438753786285736259,5148313116162385364,6533634980643085801]
  phase_lower := by decide +kernel
  phase_upper := by decide +kernel
  accepted := by decide +kernel

def leaf1433 : Leaf 80 where
  rectangle := ⟨(199/640),(249/800),(2089/3200),(1047/1600)⟩
  data := momentData0110
  roots := ![204343977386731415961,835164262485782066,1456547055054606996819,5148139824485856666,6533635471141702048]
  phase_lower := by decide +kernel
  phase_upper := by decide +kernel
  accepted := by decide +kernel

def leaf1434 : Leaf 80 where
  rectangle := ⟨(497/1600),(199/640),(4183/6400),(1047/1600)⟩
  data := momentData0110
  roots := ![167114643008779456658,626271505846270621,1448514809403458754579,5148197820859424663,6533635306819642411]
  phase_lower := by decide +kernel
  phase_upper := by decide +kernel
  accepted := by decide +kernel

def leaf1435 : Leaf 80 where
  rectangle := ⟨(497/1600),(199/640),(2089/3200),(4183/6400)⟩
  data := momentData0110
  roots := ![177856709304217726694,616189719593016035,1448526797822085534568,5148197820859424663,6533635306819642411]
  phase_lower := by decide +kernel
  phase_upper := by decide +kernel
  accepted := by decide +kernel

def leaf1436 : Leaf 80 where
  rectangle := ⟨(199/640),(249/800),(521/800),(2089/3200)⟩
  data := momentData0110
  roots := ![226273893302149213002,804601146794543869,1456594348083973853299,5148139824485856666,6533635471141702048]
  phase_lower := by decide +kernel
  phase_upper := by decide +kernel
  accepted := by decide +kernel

def leaf1437 : Leaf 80 where
  rectangle := ⟨(497/1600),(199/640),(521/800),(4173/6400)⟩
  data := momentData0110
  roots := ![199641584017454943878,595984749599428407,1448550218775676543157,5148197820859424663,6533635306819642411]
  phase_lower := by decide +kernel
  phase_upper := by decide +kernel
  accepted := by decide +kernel

def leaf1438 : Leaf 80 where
  rectangle := ⟨(497/1600),(199/640),(4173/6400),(2089/3200)⟩
  data := momentData0110
  roots := ![188698973585338313381,606094103080672200,1448538601399618312896,5148197820859424663,6533635306819642411]
  phase_lower := by decide +kernel
  phase_upper := by decide +kernel
  accepted := by decide +kernel

def leaf1439 : Leaf 80 where
  rectangle := ⟨(993/3200),(497/1600),(4183/6400),(1047/1600)⟩
  data := momentData0110
  roots := ![161165225023892092118,419528100462035512,1448482818275723865875,5148255584518279409,6533635143321244667]
  phase_lower := by decide +kernel
  phase_upper := by decide +kernel
  accepted := by decide +kernel

def leaf1440 : Leaf 80 where
  rectangle := ⟨(993/3200),(497/1600),(2089/3200),(4183/6400)⟩
  data := momentData0110
  roots := ![171830337733184490041,414636549750355666,1448494805813909798791,5148255584518279409,6533635143321244667]
  phase_lower := by decide +kernel
  phase_upper := by decide +kernel
  accepted := by decide +kernel

def leaf1441 : Leaf 80 where
  rectangle := ⟨(31/100),(993/3200),(4183/6400),(1047/1600)⟩
  data := momentData0110
  roots := ![155221773408264684964,1548555178690162255,1448450923920625248430,5148313116162385364,6533634980643085801]
  phase_lower := by decide +kernel
  phase_upper := by decide +kernel
  accepted := by decide +kernel

def leaf1442 : Leaf 80 where
  rectangle := ⟨(31/100),(993/3200),(2089/3200),(4183/6400)⟩
  data := momentData0110
  roots := ![165810009944110710864,1549838021377101424,1448462910580979636809,5148313116162385364,6533634980643085801]
  phase_lower := by decide +kernel
  phase_upper := by decide +kernel
  accepted := by decide +kernel

def leaf1443 : Leaf 80 where
  rectangle := ⟨(993/3200),(497/1600),(4173/6400),(2089/3200)⟩
  data := momentData0110
  roots := ![182595622085715862802,409737037841152562,1448506608512868018042,5148255584518279409,6533635143321244667]
  phase_lower := by decide +kernel
  phase_upper := by decide +kernel
  accepted := by decide +kernel

def leaf1444 : Leaf 80 where
  rectangle := ⟨(993/3200),(497/1600),(521/800),(4173/6400)⟩
  data := momentData0110
  roots := ![193461226665686040862,404829607325701261,1448518225012271151004,5148255584518279409,6533635143321244667]
  phase_lower := by decide +kernel
  phase_upper := by decide +kernel
  accepted := by decide +kernel

def leaf1445 : Leaf 80 where
  rectangle := ⟨(31/100),(993/3200),(4173/6400),(2089/3200)⟩
  data := momentData0110
  roots := ![176498391807340943626,1551105077942572440,1448474712403967479540,5148313116162385364,6533634980643085801]
  phase_lower := by decide +kernel
  phase_upper := by decide +kernel
  accepted := by decide +kernel

def leaf1446 : Leaf 80 where
  rectangle := ⟨(31/100),(993/3200),(521/800),(4173/6400)⟩
  data := momentData0110
  roots := ![187287068000620122209,1552356299043695519,1448486328029314421925,5148313116162385364,6533634980643085801]
  phase_lower := by decide +kernel
  phase_upper := by decide +kernel
  accepted := by decide +kernel

def leaf1447 : Leaf 80 where
  rectangle := ⟨(499/1600),(5/16),(2079/3200),(521/800)⟩
  data := momentData0110
  roots := ![289755044310443675706,1841036206626332085,1456770545936335117437,5147968419673065987,6533636139818007801]
  phase_lower := by decide +kernel
  phase_upper := by decide +kernel
  accepted := by decide +kernel

def leaf1448 : Leaf 80 where
  rectangle := ⟨(499/1600),(5/16),(1037/1600),(2079/3200)⟩
  data := momentData0110
  roots := ![313041389269456254635,1768913312274557287,1456814882176470392011,5147968419673065987,6533636139818007801]
  phase_lower := by decide +kernel
  phase_upper := by decide +kernel
  accepted := by decide +kernel

def leaf1449 : Leaf 80 where
  rectangle := ⟨(249/800),(499/1600),(2079/3200),(521/800)⟩
  data := momentData0110
  roots := ![276971195106909735579,1463086665062169079,1456705307391159507087,5148085550349220582,6533635805324344840]
  phase_lower := by decide +kernel
  phase_upper := by decide +kernel
  accepted := by decide +kernel

def leaf1450 : Leaf 80 where
  rectangle := ⟨(249/800),(499/1600),(1037/1600),(2079/3200)⟩
  data := momentData0110
  roots := ![299947666007654246255,1411998671855026123,1456749636594576507586,5148085550349220582,6533635805324344840]
  phase_lower := by decide +kernel
  phase_upper := by decide +kernel
  accepted := by decide +kernel

def leaf1451 : Leaf 80 where
  rectangle := ⟨(499/1600),(5/16),(2069/3200),(1037/1600)⟩
  data := momentData0110
  roots := ![336731826268487797003,1696611539626606827,1456857687425333254155,5147968419673065987,6533636139818007801]
  phase_lower := by decide +kernel
  phase_upper := by decide +kernel
  accepted := by decide +kernel

def leaf1452 : Leaf 80 where
  rectangle := ⟨(499/1600),(5/16),(129/200),(2069/3200)⟩
  data := momentData0110
  roots := ![360827496573291565128,1624133675947251237,1456898940384294169840,5147968419673065987,6533636139818007801]
  phase_lower := by decide +kernel
  phase_upper := by decide +kernel
  accepted := by decide +kernel

def leaf1453 : Leaf 80 where
  rectangle := ⟨(249/800),(499/1600),(2069/3200),(1037/1600)⟩
  data := momentData0110
  roots := ![323328036755438213756,1360777025122530375,1456792434841673128482,5148085550349220582,6533635805324344840]
  phase_lower := by decide +kernel
  phase_upper := by decide +kernel
  accepted := by decide +kernel

def leaf1454 : Leaf 80 where
  rectangle := ⟨(249/800),(499/1600),(129/200),(2069/3200)⟩
  data := momentData0110
  roots := ![347113455514278019103,1309423669769275149,1456833680835553829819,5148085550349220582,6533635805324344840]
  phase_lower := by decide +kernel
  phase_upper := by decide +kernel
  accepted := by decide +kernel

def leaf1455 : Leaf 80 where
  rectangle := ⟨(199/640),(249/800),(2079/3200),(521/800)⟩
  data := momentData0110
  roots := ![248605580547070403179,773959949262121206,1456640153703905771597,5148139824485856666,6533635471141702048]
  phase_lower := by decide +kernel
  phase_upper := by decide +kernel
  accepted := by decide +kernel

def leaf1456 : Leaf 80 where
  rectangle := ⟨(497/1600),(199/640),(2079/3200),(521/800)⟩
  data := momentData0110
  roots := ![242251633658227779283,586931161457889548,1456607878322366014357,5148197820859424663,6533635306819642411]
  phase_lower := by decide +kernel
  phase_upper := by decide +kernel
  accepted := by decide +kernel

def leaf1457 : Leaf 80 where
  rectangle := ⟨(497/1600),(249/800),(1037/1600),(2079/3200)⟩
  data := momentData0110
  roots := ![286880031274802451196,1056506640545329271,1456684783575333212247,5148201744744975733,6533635474165480437]
  phase_lower := by decide +kernel
  phase_upper := by decide +kernel
  accepted := by decide +kernel

def leaf1458 : Leaf 80 where
  rectangle := ⟨(993/3200),(497/1600),(4163/6400),(521/800)⟩
  data := momentData0110
  roots := ![204427299576498095639,399914301067950229,1448529653955013619541,5148255584518279409,6533635143321244667]
  phase_lower := by decide +kernel
  phase_upper := by decide +kernel
  accepted := by decide +kernel

def leaf1459 : Leaf 80 where
  rectangle := ⟨(993/3200),(497/1600),(2079/3200),(4163/6400)⟩
  data := momentData0110
  roots := ![215493988436706330435,394991162204833953,1448540893987327086627,5148255584518279409,6533635143321244667]
  phase_lower := by decide +kernel
  phase_upper := by decide +kernel
  accepted := by decide +kernel

def leaf1460 : Leaf 80 where
  rectangle := ⟨(31/100),(993/3200),(4163/6400),(521/800)⟩
  data := momentData0110
  roots := ![198176187047440366567,1553591635421348350,1448497756099968050064,5148313116162385364,6533634980643085801]
  phase_lower := by decide +kernel
  phase_upper := by decide +kernel
  accepted := by decide +kernel

def leaf1461 : Leaf 80 where
  rectangle := ⟨(31/100),(993/3200),(2079/3200),(4163/6400)⟩
  data := momentData0110
  roots := ![209165896988070039975,1554811037901579314,1448508995262213334334,5148313116162385364,6533634980643085801]
  phase_lower := by decide +kernel
  phase_upper := by decide +kernel
  accepted := by decide +kernel

def leaf1462 : Leaf 80 where
  rectangle := ⟨(993/3200),(497/1600),(4153/6400),(2079/3200)⟩
  data := momentData0110
  roots := ![226661440375953598031,390060234146579846,1448551943758896466482,5148255584518279409,6533635143321244667]
  phase_lower := by decide +kernel
  phase_upper := by decide +kernel
  accepted := by decide +kernel

def leaf1463 : Leaf 80 where
  rectangle := ⟨(993/3200),(497/1600),(1037/1600),(4153/6400)⟩
  data := momentData0110
  roots := ![237929802030897986351,385121560577009375,1448562801922976491739,5148255584518279409,6533635143321244667]
  phase_lower := by decide +kernel
  phase_upper := by decide +kernel
  accepted := by decide +kernel

def leaf1464 : Leaf 80 where
  rectangle := ⟨(31/100),(993/3200),(4153/6400),(2079/3200)⟩
  data := momentData0110
  roots := ![220256345375491911333,1556014457397025954,1448520044165788636349,5148313116162385364,6533634980643085801]
  phase_lower := by decide +kernel
  phase_upper := by decide +kernel
  accepted := by decide +kernel

def leaf1465 : Leaf 80 where
  rectangle := ⟨(31/100),(993/3200),(1037/1600),(4153/6400)⟩
  data := momentData0110
  roots := ![231447679271330658662,1557201844908338696,1448530901464002272895,5148313116162385364,6533634980643085801]
  phase_lower := by decide +kernel
  phase_upper := by decide +kernel
  accepted := by decide +kernel

def leaf1466 : Leaf 80 where
  rectangle := ⟨(497/1600),(249/800),(2069/3200),(1037/1600)⟩
  data := momentData0110
  roots := ![309950957070615483555,1026280790185124166,1456727574861983087720,5148201744744975733,6533635474165480437]
  phase_lower := by decide +kernel
  phase_upper := by decide +kernel
  accepted := by decide +kernel

def leaf1467 : Leaf 80 where
  rectangle := ⟨(497/1600),(249/800),(129/200),(2069/3200)⟩
  data := momentData0110
  roots := ![333426745956928994873,995967436294058441,1456768813931900207521,5148201744744975733,6533635474165480437]
  phase_lower := by decide +kernel
  phase_upper := by decide +kernel
  accepted := by decide +kernel

def leaf1468 : Leaf 80 where
  rectangle := ⟨(993/3200),(497/1600),(4143/6400),(1037/1600)⟩
  data := momentData0110
  roots := ![249299219541128914232,380175185453833368,1448573467136508831010,5148255584518279409,6533635143321244667]
  phase_lower := by decide +kernel
  phase_upper := by decide +kernel
  accepted := by decide +kernel

def leaf1469 : Leaf 80 where
  rectangle := ⟨(993/3200),(497/1600),(2069/3200),(4143/6400)⟩
  data := momentData0110
  roots := ![260769838545072679908,375221153008941468,1448583938060239750167,5148255584518279409,6533635143321244667]
  phase_lower := by decide +kernel
  phase_upper := by decide +kernel
  accepted := by decide +kernel

def leaf1470 : Leaf 80 where
  rectangle := ⟨(31/100),(993/3200),(4143/6400),(1037/1600)⟩
  data := momentData0110
  roots := ![242740045241769755651,1558373151525609817,1448541565813849630263,5148313116162385364,6533634980643085801]
  phase_lower := by decide +kernel
  phase_upper := by decide +kernel
  accepted := by decide +kernel

def leaf1471 : Leaf 80 where
  rectangle := ⟨(31/100),(993/3200),(2069/3200),(4143/6400)⟩
  data := momentData0110
  roots := ![254133589353457783689,1559528328429807618,1448552035876130822243,5148313116162385364,6533634980643085801]
  phase_lower := by decide +kernel
  phase_upper := by decide +kernel
  accepted := by decide +kernel

end Erdos513.Certificates.ArithmeticA8Data
