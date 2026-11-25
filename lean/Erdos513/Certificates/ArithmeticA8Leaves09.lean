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

def leaf0576 : Leaf 80 where
  rectangle := ⟨(343/1600),(699/3200),(73/100),(37/50)⟩
  data := momentData0004
  roots := ![2225488256087212380075,113876093245944956476,223876114532844062791,1221733258557946711165,53298846670828275664]
  phase_lower := by decide +kernel
  phase_upper := by decide +kernel
  accepted := by decide +kernel

def leaf0577 : Leaf 80 where
  rectangle := ⟨(277/1280),(699/3200),(29/40),(73/100)⟩
  data := momentData0004
  roots := ![848999801208129396216,103002779672048617901,218864288945061435367,1221733057356907386239,53298846535205150478]
  phase_lower := by decide +kernel
  phase_upper := by decide +kernel
  accepted := by decide +kernel

def leaf0578 : Leaf 80 where
  rectangle := ⟨(277/1280),(699/3200),(18/25),(29/40)⟩
  data := momentData0004
  roots := ![554335059179195652793,102924735623346248662,219133404663722406304,1221733057356907386239,53298846535205150478]
  phase_lower := by decide +kernel
  phase_upper := by decide +kernel
  accepted := by decide +kernel

def leaf0579 : Leaf 80 where
  rectangle := ⟨(343/1600),(277/1280),(29/40),(73/100)⟩
  data := momentData0004
  roots := ![804566659762839847167,111672890592808656352,218842263643762178413,1221733211185845127404,53298846642278455044]
  phase_lower := by decide +kernel
  phase_upper := by decide +kernel
  accepted := by decide +kernel

def leaf0580 : Leaf 80 where
  rectangle := ⟨(343/1600),(277/1280),(18/25),(29/40)⟩
  data := momentData0004
  roots := ![506011926213436026740,111595330250291213997,219111075812345728022,1221733211185845127404,53298846642278455044]
  phase_lower := by decide +kernel
  phase_upper := by decide +kernel
  accepted := by decide +kernel

def leaf0581 : Leaf 80 where
  rectangle := ⟨(673/3200),(343/1600),(3/4),(19/25)⟩
  data := momentData0004
  roots := ![3533515745859842649288,131356548448013750643,220180167024471105793,1221733545723545451336,53298846867692246438]
  phase_lower := by decide +kernel
  phase_upper := by decide +kernel
  accepted := by decide +kernel

def leaf0582 : Leaf 80 where
  rectangle := ⟨(673/3200),(343/1600),(37/50),(3/4)⟩
  data := momentData0004
  roots := ![2814505676725365662334,131153128150171584272,222278034918614594560,1221733545723545451336,53298846867692246438]
  phase_lower := by decide +kernel
  phase_upper := by decide +kernel
  accepted := by decide +kernel

def leaf0583 : Leaf 80 where
  rectangle := ⟨(33/160),(673/3200),(3/4),(19/25)⟩
  data := momentData0004
  roots := ![3483623501437116649533,147751449115397289528,220141469021206837181,1221733811411844857142,53298847046340780635]
  phase_lower := by decide +kernel
  phase_upper := by decide +kernel
  accepted := by decide +kernel

def leaf0584 : Leaf 80 where
  rectangle := ⟨(33/160),(673/3200),(37/50),(3/4)⟩
  data := momentData0004
  roots := ![2749671736619213178663,147553246241013197669,222237971397382961470,1221733811411844857142,53298847046340780635]
  phase_lower := by decide +kernel
  phase_upper := by decide +kernel
  accepted := by decide +kernel

def leaf0585 : Leaf 80 where
  rectangle := ⟨(673/3200),(343/1600),(73/100),(37/50)⟩
  data := momentData0004
  roots := ![2144210530235727657876,130916677207668199054,223832361611397466136,1221733545723545451336,53298846867692246438]
  phase_lower := by decide +kernel
  phase_upper := by decide +kernel
  accepted := by decide +kernel

def leaf0586 : Leaf 80 where
  rectangle := ⟨(1359/6400),(343/1600),(29/40),(73/100)⟩
  data := momentData0004
  roots := ![760533135361279041422,120181358441822723476,218820849186686533268,1221733359277529130429,53298846744385314357]
  phase_lower := by decide +kernel
  phase_upper := by decide +kernel
  accepted := by decide +kernel

def leaf0587 : Leaf 80 where
  rectangle := ⟨(1359/6400),(343/1600),(18/25),(29/40)⟩
  data := momentData0004
  roots := ![458124902832133425291,120104322986386246808,219089366293261859149,1221733359277529130429,53298846744385314357]
  phase_lower := by decide +kernel
  phase_upper := by decide +kernel
  accepted := by decide +kernel

def leaf0588 : Leaf 80 where
  rectangle := ⟨(673/3200),(1359/6400),(29/40),(73/100)⟩
  data := momentData0004
  roots := ![716899228003446978984,128529442621574723873,218800034174178739830,1221733501793953185872,53298846841711766420]
  phase_lower := by decide +kernel
  phase_upper := by decide +kernel
  accepted := by decide +kernel

def leaf0589 : Leaf 80 where
  rectangle := ⟨(673/3200),(1359/6400),(18/25),(29/40)⟩
  data := momentData0004
  roots := ![410673989035287848449,128452963653837836170,219068264547085147445,1221733501793953185872,53298846841711766420]
  phase_lower := by decide +kernel
  phase_upper := by decide +kernel
  accepted := by decide +kernel

def leaf0590 : Leaf 80 where
  rectangle := ⟨(33/160),(673/3200),(73/100),(37/50)⟩
  data := momentData0004
  roots := ![2064332856923227533568,147321381209718610106,223791020803301224925,1221733811411844857142,53298847046340780635]
  phase_lower := by decide +kernel
  phase_upper := by decide +kernel
  accepted := by decide +kernel

def leaf0591 : Leaf 80 where
  rectangle := ⟨(1333/6400),(673/3200),(29/40),(73/100)⟩
  data := momentData0004
  roots := ![673664937689343659854,136718480205365610409,218779807313958479010,1221733638894032944234,53298846934438552981]
  phase_lower := by decide +kernel
  phase_upper := by decide +kernel
  accepted := by decide +kernel

def leaf0592 : Leaf 80 where
  rectangle := ⟨(1333/6400),(673/3200),(18/25),(29/40)⟩
  data := momentData0004
  roots := ![363659184822899296217,136642582371053988396,219047759123322650537,1221733638894032944234,53298846934438552981]
  phase_lower := by decide +kernel
  phase_upper := by decide +kernel
  accepted := by decide +kernel

def leaf0593 : Leaf 80 where
  rectangle := ⟨(33/160),(1333/6400),(29/40),(73/100)⟩
  data := momentData0004
  roots := ![630830264418969084028,144749861153973781886,218760157421120872726,1221733770733635431800,53298847022741244286]
  phase_lower := by decide +kernel
  phase_upper := by decide +kernel
  accepted := by decide +kernel

def leaf0594 : Leaf 80 where
  rectangle := ⟨(33/160),(1333/6400),(18/25),(29/40)⟩
  data := momentData0004
  roots := ![317080490194967768590,144674548416552682263,219027838680374135920,1221733770733635431800,53298847022741244286]
  phase_lower := by decide +kernel
  phase_upper := by decide +kernel
  accepted := by decide +kernel

def leaf0595 : Leaf 80 where
  rectangle := ⟨(647/3200),(33/160),(3/4),(19/25)⟩
  data := momentData0004
  roots := ![3434553088318236227126,163517953829191922452,220104942304076917377,1221734056850554707913,53298847208147785438]
  phase_lower := by decide +kernel
  phase_upper := by decide +kernel
  accepted := by decide +kernel

def leaf0596 : Leaf 80 where
  rectangle := ⟨(647/3200),(33/160),(37/50),(3/4)⟩
  data := momentData0004
  roots := ![2685947707908142323179,163325421003884988360,222200156885455677225,1221734056850554707913,53298847208147785438]
  phase_lower := by decide +kernel
  phase_upper := by decide +kernel
  accepted := by decide +kernel

def leaf0597 : Leaf 80 where
  rectangle := ⟨(317/1600),(647/3200),(3/4),(19/25)⟩
  data := momentData0004
  roots := ![3386304506503201382069,178666516495083019742,220070504100878171404,1221734283219689849215,53298847354407894315]
  phase_lower := by decide +kernel
  phase_upper := by decide +kernel
  accepted := by decide +kernel

def leaf0598 : Leaf 80 where
  rectangle := ⟨(317/1600),(647/3200),(37/50),(3/4)⟩
  data := momentData0004
  roots := ![2623333590592153095878,178479923128117862392,222164505603594629602,1221734283219689849215,53298847354407894315]
  phase_lower := by decide +kernel
  phase_upper := by decide +kernel
  accepted := by decide +kernel

def leaf0599 : Leaf 80 where
  rectangle := ⟨(647/3200),(33/160),(73/100),(37/50)⟩
  data := momentData0004
  roots := ![1985855236149712007157,163098631975286274807,223752001786771146013,1221734056850554707913,53298847208147785438]
  phase_lower := by decide +kernel
  phase_upper := by decide +kernel
  accepted := by decide +kernel

def leaf0600 : Leaf 80 where
  rectangle := ⟨(1307/6400),(33/160),(29/40),(73/100)⟩
  data := momentData0004
  roots := ![588395208192323251511,152625012450983065079,218741073418136483904,1221733897465608558623,53298847106790341143]
  phase_lower := by decide +kernel
  phase_upper := by decide +kernel
  accepted := by decide +kernel

def leaf0601 : Leaf 80 where
  rectangle := ⟨(1307/6400),(33/160),(18/25),(29/40)⟩
  data := momentData0004
  roots := ![270937905151493265571,152549967673456094061,219008491985532080952,1221733897465608558623,53298847106790341143]
  phase_lower := by decide +kernel
  phase_upper := by decide +kernel
  accepted := by decide +kernel

def leaf0602 : Leaf 80 where
  rectangle := ⟨(647/3200),(1307/6400),(29/40),(73/100)⟩
  data := momentData0004
  roots := ![546359769009406162300,160345387624759966812,218722544334851316484,1221734019239810639465,53298847186751331631]
  phase_lower := by decide +kernel
  phase_upper := by decide +kernel
  accepted := by decide +kernel

def leaf0603 : Leaf 80 where
  rectangle := ⟨(647/3200),(1307/6400),(18/25),(29/40)⟩
  data := momentData0004
  roots := ![225231429692475787159,160270231870276317682,218989707914981672863,1221734019239810639465,53298847186751331631]
  phase_lower := by decide +kernel
  phase_upper := by decide +kernel
  accepted := by decide +kernel

def leaf0604 : Leaf 80 where
  rectangle := ⟨(317/1600),(647/3200),(73/100),(37/50)⟩
  data := momentData0004
  roots := ![1908777667915181078637,178258516186189466092,223715215963504703037,1221734283219689849215,53298847354407894315]
  phase_lower := by decide +kernel
  phase_upper := by decide +kernel
  accepted := by decide +kernel

def leaf0605 : Leaf 80 where
  rectangle := ⟨(1281/6400),(647/3200),(29/40),(73/100)⟩
  data := momentData0004
  roots := ![504723946870217816393,167912459637846650647,218704559308486815414,1221734136203139903454,53298847262784883898]
  phase_lower := by decide +kernel
  phase_upper := by decide +kernel
  accepted := by decide +kernel

def leaf0606 : Leaf 80 where
  rectangle := ⟨(1281/6400),(647/3200),(18/25),(29/40)⟩
  data := momentData0004
  roots := ![179961063817915333353,167836884628138845850,218971475453800808750,1221734136203139903454,53298847262784883898]
  phase_lower := by decide +kernel
  phase_upper := by decide +kernel
  accepted := by decide +kernel

def leaf0607 : Leaf 80 where
  rectangle := ⟨(317/1600),(1281/6400),(18/25),(29/40)⟩
  data := momentData0004
  roots := ![135126807527811904153,175251469568169171287,218953783695960095576,1221734248499564012762,53298847335046846157]
  phase_lower := by decide +kernel
  phase_upper := by decide +kernel
  accepted := by decide +kernel

def leaf0608 : Leaf 80 where
  rectangle := ⟨(317/1600),(1281/6400),(29/40),(73/100)⟩
  data := momentData0004
  roots := ![463487741774758213794,175327715945523200333,218687107583639866652,1221734248499564012762,53298847335046846157]
  phase_lower := by decide +kernel
  phase_upper := by decide +kernel
  accepted := by decide +kernel

def leaf0609 : Leaf 80 where
  rectangle := ⟨(621/3200),(317/1600),(3/4),(19/25)⟩
  data := momentData0004
  roots := ![3338877755992012114361,193208352147054000200,220038073247869351407,1221734491652514679966,53298847486339687877]
  phase_lower := by decide +kernel
  phase_upper := by decide +kernel
  accepted := by decide +kernel

def leaf0610 : Leaf 80 where
  rectangle := ⟨(621/3200),(317/1600),(37/50),(3/4)⟩
  data := momentData0004
  roots := ![2561829384671245496763,193027852412470073812,222130933440355960739,1221734491652514679966,53298847486339687877]
  phase_lower := by decide +kernel
  phase_upper := by decide +kernel
  accepted := by decide +kernel

def leaf0611 : Leaf 80 where
  rectangle := ⟨(19/100),(621/3200),(3/4),(19/25)⟩
  data := momentData0004
  roots := ![3292272836784668424001,207155117163535995630,220007570189771136648,1221734683236487682847,53298847605088642538]
  phase_lower := by decide +kernel
  phase_upper := by decide +kernel
  accepted := by decide +kernel

def leaf0612 : Leaf 80 where
  rectangle := ⟨(19/100),(621/3200),(37/50),(3/4)⟩
  data := momentData0004
  roots := ![2501435090145419525831,206980789100261015355,222099357952090067122,1221734683236487682847,53298847605088642538]
  phase_lower := by decide +kernel
  phase_upper := by decide +kernel
  accepted := by decide +kernel

def leaf0613 : Leaf 80 where
  rectangle := ⟨(621/3200),(317/1600),(73/100),(37/50)⟩
  data := momentData0004
  roots := ![1833100152219634748013,192812017741817500285,223680576458681036418,1221734491652514679966,53298847486339687877]
  phase_lower := by decide +kernel
  phase_upper := by decide +kernel
  accepted := by decide +kernel

def leaf0614 : Leaf 80 where
  rectangle := ⟨(251/1280),(317/1600),(18/25),(29/40)⟩
  data := momentData0004
  roots := ![90728660822165499564,182515530311492786723,218936621844322850171,1221734356270149576475,53298847403688394126]
  phase_lower := by decide +kernel
  phase_upper := by decide +kernel
  accepted := by decide +kernel

def leaf0615 : Leaf 80 where
  rectangle := ⟨(251/1280),(317/1600),(29/40),(73/100)⟩
  data := momentData0004
  roots := ![422651153723027354503,182592654988957780963,218670178512282797169,1221734356270149576475,53298847403688394126]
  phase_lower := by decide +kernel
  phase_upper := by decide +kernel
  accepted := by decide +kernel

def leaf0616 : Leaf 80 where
  rectangle := ⟨(621/3200),(251/1280),(18/25),(29/40)⟩
  data := momentData0004
  roots := ![46766623700976119581,189630610479235184878,218919979210645099234,1221734459653091671523,53298847468856099067]
  phase_lower := by decide +kernel
  phase_upper := by decide +kernel
  accepted := by decide +kernel

def leaf0617 : Leaf 80 where
  rectangle := ⟨(621/3200),(251/1280),(29/40),(73/100)⟩
  data := momentData0004
  roots := ![382214182715025238516,189708783659517121979,218653761553763374938,1221734459653091671523,53298847468856099067]
  phase_lower := by decide +kernel
  phase_upper := by decide +kernel
  accepted := by decide +kernel

def leaf0618 : Leaf 80 where
  rectangle := ⟨(19/100),(621/3200),(73/100),(37/50)⟩
  data := momentData0004
  roots := ![1758822689063073015280,206770640065915577061,223647998120960953361,1221734683236487682847,53298847605088642538]
  phase_lower := by decide +kernel
  phase_upper := by decide +kernel
  accepted := by decide +kernel

def leaf0619 : Leaf 80 where
  rectangle := ⟨(1229/6400),(621/3200),(18/25),(73/100)⟩
  data := momentData0004
  roots := ![912035291664446438702,199383092788709013875,224631672178038005451,1221734558783743356856,53298847530692063882]
  phase_lower := by decide +kernel
  phase_upper := by decide +kernel
  accepted := by decide +kernel

def leaf0620 : Leaf 80 where
  rectangle := ⟨(19/100),(1229/6400),(18/25),(73/100)⟩
  data := momentData0004
  roots := ![870190143029759718839,206299909432069567468,224615741896543353189,1221734653794645194706,53298847589333957137]
  phase_lower := by decide +kernel
  phase_upper := by decide +kernel
  accepted := by decide +kernel

def leaf0621 : Leaf 80 where
  rectangle := ⟨(63/200),(8/25),(283/400),(18/25)⟩
  data := momentData0006
  roots := ![1929070979893521472123,4912941099736308412,276269838124652417,175010128542532371411,29566507955667595573]
  phase_lower := by decide +kernel
  phase_upper := by decide +kernel
  accepted := by decide +kernel

def leaf0622 : Leaf 80 where
  rectangle := ⟨(127/400),(8/25),(561/800),(283/400)⟩
  data := momentData0006
  roots := ![1100532451346200328805,-912817176087112297,195524853150782731,175009374501663260256,29566507955667595573]
  phase_lower := by decide +kernel
  phase_upper := by decide +kernel
  accepted := by decide +kernel

def leaf0623 : Leaf 80 where
  rectangle := ⟨(127/400),(8/25),(139/200),(561/800)⟩
  data := momentData0006
  roots := ![1368604939706591085066,-949975875860516227,201894484915617927,175009374501663260256,29566507955667595573]
  phase_lower := by decide +kernel
  phase_upper := by decide +kernel
  accepted := by decide +kernel

def leaf0624 : Leaf 80 where
  rectangle := ⟨(63/200),(127/400),(561/800),(283/400)⟩
  data := momentData0006
  roots := ![1043118354483065151764,2304275830882618496,152218682392106878,175009956226714864654,29566506943144954254]
  phase_lower := by decide +kernel
  phase_upper := by decide +kernel
  accepted := by decide +kernel

def leaf0625 : Leaf 80 where
  rectangle := ⟨(63/200),(127/400),(139/200),(561/800)⟩
  data := momentData0006
  roots := ![1302103114039841931019,2209346385352808392,152652928246934267,175009956226714864654,29566506943144954254]
  phase_lower := by decide +kernel
  phase_upper := by decide +kernel
  accepted := by decide +kernel

def leaf0626 : Leaf 80 where
  rectangle := ⟨(31/100),(63/200),(283/400),(18/25)⟩
  data := momentData0006
  roots := ![2289914265728879324296,35015284709764309513,398274815307610348,175011227217898195192,29566505969710279013]
  phase_lower := by decide +kernel
  phase_upper := by decide +kernel
  accepted := by decide +kernel

def leaf0627 : Leaf 80 where
  rectangle := ⟨(5/16),(63/200),(561/800),(283/400)⟩
  data := momentData0006
  roots := ![989257900160914862480,17293153202695142795,195839776935371191,175010519737127325030,29566505969710279013]
  phase_lower := by decide +kernel
  phase_upper := by decide +kernel
  accepted := by decide +kernel

def leaf0628 : Leaf 80 where
  rectangle := ⟨(5/16),(63/200),(139/200),(561/800)⟩
  data := momentData0006
  roots := ![1236108677806687023113,17261590149913831808,194522459025344067,175010519737127325030,29566505969710279013]
  phase_lower := by decide +kernel
  phase_upper := by decide +kernel
  accepted := by decide +kernel

def leaf0629 : Leaf 80 where
  rectangle := ⟨(31/100),(5/16),(561/800),(283/400)⟩
  data := momentData0006
  roots := ![1099599829580599373935,32810175728500270309,371702063041595812,175011065463826502740,29566505034147001976]
  phase_lower := by decide +kernel
  phase_upper := by decide +kernel
  accepted := by decide +kernel

def leaf0630 : Leaf 80 where
  rectangle := ⟨(249/800),(5/16),(1117/1600),(561/800)⟩
  data := momentData0006
  roots := ![674466465929328760357,24070736591592629870,273751037682236709,175010714564023752576,29566505034147001976]
  phase_lower := by decide +kernel
  phase_upper := by decide +kernel
  accepted := by decide +kernel

def leaf0631 : Leaf 80 where
  rectangle := ⟨(249/800),(5/16),(139/200),(1117/1600)⟩
  data := momentData0006
  roots := ![797949915996568657158,24064702339109891156,273433717973820005,175010714564023752576,29566505034147001976]
  phase_lower := by decide +kernel
  phase_upper := by decide +kernel
  accepted := by decide +kernel

def leaf0632 : Leaf 80 where
  rectangle := ⟨(31/100),(249/800),(1117/1600),(561/800)⟩
  data := momentData0006
  roots := ![644813138244840304526,31740674653405444788,359481657801808419,175010986504779175698,29566504580194766082]
  phase_lower := by decide +kernel
  phase_upper := by decide +kernel
  accepted := by decide +kernel

def leaf0633 : Leaf 80 where
  rectangle := ⟨(31/100),(249/800),(139/200),(1117/1600)⟩
  data := momentData0006
  roots := ![766073914770619733609,31735636897954845651,359165419321631136,175010986504779175698,29566504580194766082]
  phase_lower := by decide +kernel
  phase_upper := by decide +kernel
  accepted := by decide +kernel

def leaf0634 : Leaf 80 where
  rectangle := ⟨(51/160),(8/25),(1107/1600),(139/200)⟩
  data := momentData0006
  roots := ![1133517945649496645563,-1714471014377459350,167010388949381211,175008988470382259494,29566507955667595573]
  phase_lower := by decide +kernel
  phase_upper := by decide +kernel
  accepted := by decide +kernel

def leaf0635 : Leaf 80 where
  rectangle := ⟨(51/160),(8/25),(551/800),(1107/1600)⟩
  data := momentData0006
  roots := ![1279873267619606719977,-1737120763206414098,171382271487180012,175008988470382259494,29566507955667595573]
  phase_lower := by decide +kernel
  phase_upper := by decide +kernel
  accepted := by decide +kernel

def leaf0636 : Leaf 80 where
  rectangle := ⟨(127/400),(51/160),(1107/1600),(139/200)⟩
  data := momentData0006
  roots := ![1098605612636430888711,-1100585925047812922,141427807996984680,175009287667623401586,29566507444443107744]
  phase_lower := by decide +kernel
  phase_upper := by decide +kernel
  accepted := by decide +kernel

def leaf0637 : Leaf 80 where
  rectangle := ⟨(127/400),(51/160),(551/800),(1107/1600)⟩
  data := momentData0006
  roots := ![1242676001078802882221,-1116518209422403798,144305029518547654,175009287667623401586,29566507444443107744]
  phase_lower := by decide +kernel
  phase_upper := by decide +kernel
  accepted := by decide +kernel

def leaf0638 : Leaf 80 where
  rectangle := ⟨(51/160),(8/25),(1097/1600),(551/800)⟩
  data := momentData0005
  roots := ![333994564969357023249,4481387657608991605,637610730901930059006,22382585041600640403,12091143965787024661]
  phase_lower := by decide +kernel
  phase_upper := by decide +kernel
  accepted := by decide +kernel

def leaf0639 : Leaf 80 where
  rectangle := ⟨(51/160),(8/25),(273/400),(1097/1600)⟩
  data := momentData0005
  roots := ![279958708585926020020,4170694737218575578,637728817815473159098,22382585041600640403,12091143965787024661]
  phase_lower := by decide +kernel
  phase_upper := by decide +kernel
  accepted := by decide +kernel

end Erdos513.Certificates.ArithmeticA8Data
