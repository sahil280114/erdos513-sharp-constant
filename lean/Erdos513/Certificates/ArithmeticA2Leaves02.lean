import Erdos513.Certificates.ArithmeticA2Moments01
import Erdos513.Certificates.ArithmeticA2Moments02

/- Original A2 integer rows with proposed endpoint enclosures. All proof
fields below are checked in the Lean kernel; no external computation is trusted. -/
set_option maxHeartbeats 0
set_option maxRecDepth 300000
set_option Elab.async false

namespace Erdos513.Certificates.ArithmeticA2Data
open ArithmeticA2Certificate ArithmeticRows EndpointInterval

def leaf0128 : Leaf 80 where
  rectangle := ⟨(33/100),(529/1600),(89/128),(357/512)⟩
  data := momentData0056
  roots := ![165010845158200012718,51718941927334612081211,20958655148621689063459,11357175864345651197423,1178706875210688246359]
  phase_lower := by decide +kernel
  phase_upper := by decide +kernel
  accepted := by decide +kernel

def leaf0129 : Leaf 80 where
  rectangle := ⟨(531/1600),(133/400),(355/512),(89/128)⟩
  data := momentData0058
  roots := ![161568866223842954953,48995654181060631751743,20952773719072323136684,12132140904499128251634,1380838489729061417865]
  phase_lower := by decide +kernel
  phase_upper := by decide +kernel
  accepted := by decide +kernel

def leaf0130 : Leaf 80 where
  rectangle := ⟨(531/1600),(133/400),(177/256),(355/512)⟩
  data := momentData0058
  roots := ![161568866223842954953,48995654181060631751743,20952773719072323136684,12132140904499128251634,1380838489729061417865]
  phase_lower := by decide +kernel
  phase_upper := by decide +kernel
  accepted := by decide +kernel

def leaf0131 : Leaf 80 where
  rectangle := ⟨(53/160),(531/1600),(355/512),(89/128)⟩
  data := momentData0057
  roots := ![155102377110802629332,45561656299057601669216,19803921963680663063867,12606671194127750236511,1620550837473377858040]
  phase_lower := by decide +kernel
  phase_upper := by decide +kernel
  accepted := by decide +kernel

def leaf0132 : Leaf 80 where
  rectangle := ⟨(53/160),(531/1600),(177/256),(355/512)⟩
  data := momentData0057
  roots := ![155102377110802629332,45561656299057601669216,19803921963680663063867,12606671194127750236511,1620550837473377858040]
  phase_lower := by decide +kernel
  phase_upper := by decide +kernel
  accepted := by decide +kernel

def leaf0133 : Leaf 80 where
  rectangle := ⟨(531/1600),(133/400),(11/16),(177/256)⟩
  data := momentData0059
  roots := ![149571636840649240617,40970663685226980449356,21269884760417021719876,12948443721172240915084,1613994513599041621792]
  phase_lower := by decide +kernel
  phase_upper := by decide +kernel
  accepted := by decide +kernel

def leaf0134 : Leaf 80 where
  rectangle := ⟨(53/160),(531/1600),(353/512),(177/256)⟩
  data := momentData0059
  roots := ![148640451683818512550,40827621895099615591876,21152009515806702848668,12851500605118418100735,1598884575655460135162]
  phase_lower := by decide +kernel
  phase_upper := by decide +kernel
  accepted := by decide +kernel

def leaf0135 : Leaf 80 where
  rectangle := ⟨(53/160),(531/1600),(11/16),(353/512)⟩
  data := momentData0059
  roots := ![148640451683818512550,40827621895099615591876,21152009515806702848668,12851500605118418100735,1598884575655460135162]
  phase_lower := by decide +kernel
  phase_upper := by decide +kernel
  accepted := by decide +kernel

def leaf0136 : Leaf 80 where
  rectangle := ⟨(529/1600),(53/160),(355/512),(89/128)⟩
  data := momentData0057
  roots := ![153238074555458888785,45400802966552086915664,19694062846614582928870,12512075080655453857526,1605334987560301151159]
  phase_lower := by decide +kernel
  phase_upper := by decide +kernel
  accepted := by decide +kernel

def leaf0137 : Leaf 80 where
  rectangle := ⟨(529/1600),(53/160),(177/256),(355/512)⟩
  data := momentData0057
  roots := ![153238074555458888785,45400802966552086915664,19694062846614582928870,12512075080655453857526,1605334987560301151159]
  phase_lower := by decide +kernel
  phase_upper := by decide +kernel
  accepted := by decide +kernel

def leaf0138 : Leaf 80 where
  rectangle := ⟨(33/100),(529/1600),(355/512),(89/128)⟩
  data := momentData0060
  roots := ![160316398509997890057,48562366186922636555820,20614319981438695149422,11856829422650834317065,1339214080578416879646]
  phase_lower := by decide +kernel
  phase_upper := by decide +kernel
  accepted := by decide +kernel

def leaf0139 : Leaf 80 where
  rectangle := ⟨(33/100),(529/1600),(177/256),(355/512)⟩
  data := momentData0060
  roots := ![160316398509997890057,48562366186922636555820,20614319981438695149422,11856829422650834317065,1339214080578416879646]
  phase_lower := by decide +kernel
  phase_upper := by decide +kernel
  accepted := by decide +kernel

def leaf0140 : Leaf 80 where
  rectangle := ⟨(529/1600),(53/160),(353/512),(177/256)⟩
  data := momentData0061
  roots := ![148738096735011198615,40797556078461460387208,21045659514870631473954,12748532475134227001079,1579700612469933185345]
  phase_lower := by decide +kernel
  phase_upper := by decide +kernel
  accepted := by decide +kernel

def leaf0141 : Leaf 80 where
  rectangle := ⟨(529/1600),(53/160),(11/16),(353/512)⟩
  data := momentData0061
  roots := ![148738096735011198615,40797556078461460387208,21045659514870631473954,12748532475134227001079,1579700612469933185345]
  phase_lower := by decide +kernel
  phase_upper := by decide +kernel
  accepted := by decide +kernel

def leaf0142 : Leaf 80 where
  rectangle := ⟨(33/100),(529/1600),(353/512),(177/256)⟩
  data := momentData0061
  roots := ![146990358167379914380,40654422561061807948866,20928559365611528866933,12652723980593830594198,1564856163516637109626]
  phase_lower := by decide +kernel
  phase_upper := by decide +kernel
  accepted := by decide +kernel

def leaf0143 : Leaf 80 where
  rectangle := ⟨(33/100),(529/1600),(11/16),(353/512)⟩
  data := momentData0061
  roots := ![146990358167379914380,40654422561061807948866,20928559365611528866933,12652723980593830594198,1564856163516637109626]
  phase_lower := by decide +kernel
  phase_upper := by decide +kernel
  accepted := by decide +kernel

def leaf0144 : Leaf 80 where
  rectangle := ⟨(131/400),(33/100),(95/128),(3/4)⟩
  data := momentData0063
  roots := ![856620583449534329831,91335804189738230095715,28021339425338327434852,5130721044092798405841,2262984516048765316911]
  phase_lower := by decide +kernel
  phase_upper := by decide +kernel
  accepted := by decide +kernel

def leaf0145 : Leaf 80 where
  rectangle := ⟨(131/400),(33/100),(47/64),(95/128)⟩
  data := momentData0063
  roots := ![856620583449534329831,91335804189738230095715,28021339425338327434852,5130721044092798405841,2262984516048765316911]
  phase_lower := by decide +kernel
  phase_upper := by decide +kernel
  accepted := by decide +kernel

def leaf0146 : Leaf 80 where
  rectangle := ⟨(13/40),(131/400),(95/128),(3/4)⟩
  data := momentData0063
  roots := ![844900813937411234871,90012976898032304388470,27391649285484237445516,4976403420543629664303,2178426663256663609683]
  phase_lower := by decide +kernel
  phase_upper := by decide +kernel
  accepted := by decide +kernel

def leaf0147 : Leaf 80 where
  rectangle := ⟨(13/40),(131/400),(47/64),(95/128)⟩
  data := momentData0063
  roots := ![844900813937411234871,90012976898032304388470,27391649285484237445516,4976403420543629664303,2178426663256663609683]
  phase_lower := by decide +kernel
  phase_upper := by decide +kernel
  accepted := by decide +kernel

def leaf0148 : Leaf 80 where
  rectangle := ⟨(263/800),(33/100),(93/128),(47/64)⟩
  data := momentData0065
  roots := ![406292673158224101409,81793213983101695319033,24448328193980429517858,7091069245991373984687,1313400365106145639049]
  phase_lower := by decide +kernel
  phase_upper := by decide +kernel
  accepted := by decide +kernel

def leaf0149 : Leaf 80 where
  rectangle := ⟨(131/400),(263/800),(93/128),(47/64)⟩
  data := momentData0065
  roots := ![404922772348713457453,81201667702410737779274,24172731294222137728131,6984075549514761835237,1288621541168631528878]
  phase_lower := by decide +kernel
  phase_upper := by decide +kernel
  accepted := by decide +kernel

def leaf0150 : Leaf 80 where
  rectangle := ⟨(263/800),(33/100),(185/256),(93/128)⟩
  data := momentData0066
  roots := ![391918981604254893992,76406631656957731204162,22571012165712312715162,8101521162727213134192,1048628456356257251593]
  phase_lower := by decide +kernel
  phase_upper := by decide +kernel
  accepted := by decide +kernel

def leaf0151 : Leaf 80 where
  rectangle := ⟨(263/800),(33/100),(23/32),(185/256)⟩
  data := momentData0066
  roots := ![391918981604254893992,76406631656957731204162,22571012165712312715162,8101521162727213134192,1048628456356257251593]
  phase_lower := by decide +kernel
  phase_upper := by decide +kernel
  accepted := by decide +kernel

def leaf0152 : Leaf 80 where
  rectangle := ⟨(131/400),(263/800),(185/256),(93/128)⟩
  data := momentData0066
  roots := ![390597647569101392787,75854505296571436520601,22316845450736661602101,7979385782810690030572,1028818879811468429170]
  phase_lower := by decide +kernel
  phase_upper := by decide +kernel
  accepted := by decide +kernel

def leaf0153 : Leaf 80 where
  rectangle := ⟨(131/400),(263/800),(23/32),(185/256)⟩
  data := momentData0066
  roots := ![390597647569101392787,75854505296571436520601,22316845450736661602101,7979385782810690030572,1028818879811468429170]
  phase_lower := by decide +kernel
  phase_upper := by decide +kernel
  accepted := by decide +kernel

def leaf0154 : Leaf 80 where
  rectangle := ⟨(261/800),(131/400),(93/128),(47/64)⟩
  data := momentData0067
  roots := ![406814657361258561356,83293461779818598336439,24476770639175797421479,6432286087555463543424,1553228599649114715863]
  phase_lower := by decide +kernel
  phase_upper := by decide +kernel
  accepted := by decide +kernel

def leaf0155 : Leaf 80 where
  rectangle := ⟨(13/40),(261/800),(93/128),(47/64)⟩
  data := momentData0067
  roots := ![403623562790650942224,82685279953411304771608,24198734702130214624018,6334454168176287381766,1523735183719537068149]
  phase_lower := by decide +kernel
  phase_upper := by decide +kernel
  accepted := by decide +kernel

def leaf0156 : Leaf 80 where
  rectangle := ⟨(261/800),(131/400),(185/256),(93/128)⟩
  data := momentData0064
  roots := ![402828825394191299491,80475093976313145402989,23809175016763921132547,6890397598650816743681,1251714901791686744672]
  phase_lower := by decide +kernel
  phase_upper := by decide +kernel
  accepted := by decide +kernel

def leaf0157 : Leaf 80 where
  rectangle := ⟨(261/800),(131/400),(23/32),(185/256)⟩
  data := momentData0064
  roots := ![402828825394191299491,80475093976313145402989,23809175016763921132547,6890397598650816743681,1251714901791686744672]
  phase_lower := by decide +kernel
  phase_upper := by decide +kernel
  accepted := by decide +kernel

def leaf0158 : Leaf 80 where
  rectangle := ⟨(13/40),(261/800),(185/256),(93/128)⟩
  data := momentData0067
  roots := ![403623562790650942224,82685279953411304771608,24198734702130214624018,6334454168176287381766,1523735183719537068149]
  phase_lower := by decide +kernel
  phase_upper := by decide +kernel
  accepted := by decide +kernel

def leaf0159 : Leaf 80 where
  rectangle := ⟨(13/40),(261/800),(23/32),(185/256)⟩
  data := momentData0067
  roots := ![403623562790650942224,82685279953411304771608,24198734702130214624018,6334454168176287381766,1523735183719537068149]
  phase_lower := by decide +kernel
  phase_upper := by decide +kernel
  accepted := by decide +kernel

def leaf0160 : Leaf 80 where
  rectangle := ⟨(129/400),(13/40),(95/128),(3/4)⟩
  data := momentData0068
  roots := ![866096858882152976182,95369941126329370621799,30515846466650371300257,3111607132536010690241,2743962597944973692768]
  phase_lower := by decide +kernel
  phase_upper := by decide +kernel
  accepted := by decide +kernel

def leaf0161 : Leaf 80 where
  rectangle := ⟨(129/400),(13/40),(47/64),(95/128)⟩
  data := momentData0068
  roots := ![866096858882152976182,95369941126329370621799,30515846466650371300257,3111607132536010690241,2743962597944973692768]
  phase_lower := by decide +kernel
  phase_upper := by decide +kernel
  accepted := by decide +kernel

def leaf0162 : Leaf 80 where
  rectangle := ⟨(8/25),(129/400),(95/128),(3/4)⟩
  data := momentData0068
  roots := ![853861538688607977606,93964070630536721182469,29819420245011345717613,3016261461716618845512,2639943137074417776606]
  phase_lower := by decide +kernel
  phase_upper := by decide +kernel
  accepted := by decide +kernel

def leaf0163 : Leaf 80 where
  rectangle := ⟨(8/25),(129/400),(47/64),(95/128)⟩
  data := momentData0068
  roots := ![853861538688607977606,93964070630536721182469,29819420245011345717613,3016261461716618845512,2639943137074417776606]
  phase_lower := by decide +kernel
  phase_upper := by decide +kernel
  accepted := by decide +kernel

def leaf0164 : Leaf 80 where
  rectangle := ⟨(259/800),(13/40),(93/128),(47/64)⟩
  data := momentData0070
  roots := ![404803920813263823342,84561141058210421205373,24616759274170426320886,5797500450829810795070,1763353827940530221141]
  phase_lower := by decide +kernel
  phase_upper := by decide +kernel
  accepted := by decide +kernel

def leaf0165 : Leaf 80 where
  rectangle := ⟨(129/400),(259/800),(93/128),(47/64)⟩
  data := momentData0070
  roots := ![404060012365297952087,83937898096415480541825,24334960834687670257032,5708612880457729457405,1729638918526499140456]
  phase_lower := by decide +kernel
  phase_upper := by decide +kernel
  accepted := by decide +kernel

def leaf0166 : Leaf 80 where
  rectangle := ⟨(259/800),(13/40),(185/256),(93/128)⟩
  data := momentData0070
  roots := ![404803920813263823342,84561141058210421205373,24616759274170426320886,5797500450829810795070,1763353827940530221141]
  phase_lower := by decide +kernel
  phase_upper := by decide +kernel
  accepted := by decide +kernel

def leaf0167 : Leaf 80 where
  rectangle := ⟨(259/800),(13/40),(23/32),(185/256)⟩
  data := momentData0070
  roots := ![404803920813263823342,84561141058210421205373,24616759274170426320886,5797500450829810795070,1763353827940530221141]
  phase_lower := by decide +kernel
  phase_upper := by decide +kernel
  accepted := by decide +kernel

def leaf0168 : Leaf 80 where
  rectangle := ⟨(129/400),(259/800),(185/256),(93/128)⟩
  data := momentData0070
  roots := ![404060012365297952087,83937898096415480541825,24334960834687670257032,5708612880457729457405,1729638918526499140456]
  phase_lower := by decide +kernel
  phase_upper := by decide +kernel
  accepted := by decide +kernel

def leaf0169 : Leaf 80 where
  rectangle := ⟨(129/400),(259/800),(23/32),(185/256)⟩
  data := momentData0070
  roots := ![404060012365297952087,83937898096415480541825,24334960834687670257032,5708612880457729457405,1729638918526499140456]
  phase_lower := by decide +kernel
  phase_upper := by decide +kernel
  accepted := by decide +kernel

def leaf0170 : Leaf 80 where
  rectangle := ⟨(257/800),(129/400),(93/128),(47/64)⟩
  data := momentData0071
  roots := ![399346629517496430570,83530956397183693590735,24084066770573899061726,5596296773558137984156,1709126637420591490446]
  phase_lower := by decide +kernel
  phase_upper := by decide +kernel
  accepted := by decide +kernel

def leaf0171 : Leaf 80 where
  rectangle := ⟨(8/25),(257/800),(93/128),(47/64)⟩
  data := momentData0071
  roots := ![396789670076668754654,82909924267679308998766,23806186590040115815157,5509836812009163637773,1676200881878839473905]
  phase_lower := by decide +kernel
  phase_upper := by decide +kernel
  accepted := by decide +kernel

def leaf0172 : Leaf 80 where
  rectangle := ⟨(257/800),(129/400),(185/256),(93/128)⟩
  data := momentData0069
  roots := ![398922252731219556778,82191939781352586900299,24170620133609579604776,5721422585906964987869,1451582647117811683854]
  phase_lower := by decide +kernel
  phase_upper := by decide +kernel
  accepted := by decide +kernel

def leaf0173 : Leaf 80 where
  rectangle := ⟨(257/800),(129/400),(23/32),(185/256)⟩
  data := momentData0069
  roots := ![398922252731219556778,82191939781352586900299,24170620133609579604776,5721422585906964987869,1451582647117811683854]
  phase_lower := by decide +kernel
  phase_upper := by decide +kernel
  accepted := by decide +kernel

def leaf0174 : Leaf 80 where
  rectangle := ⟨(8/25),(257/800),(185/256),(93/128)⟩
  data := momentData0071
  roots := ![396789670076668754654,82909924267679308998766,23806186590040115815157,5509836812009163637773,1676200881878839473905]
  phase_lower := by decide +kernel
  phase_upper := by decide +kernel
  accepted := by decide +kernel

def leaf0175 : Leaf 80 where
  rectangle := ⟨(8/25),(257/800),(23/32),(185/256)⟩
  data := momentData0071
  roots := ![396789670076668754654,82909924267679308998766,23806186590040115815157,5509836812009163637773,1676200881878839473905]
  phase_lower := by decide +kernel
  phase_upper := by decide +kernel
  accepted := by decide +kernel

def leaf0176 : Leaf 80 where
  rectangle := ⟨(263/800),(33/100),(183/256),(23/32)⟩
  data := momentData0074
  roots := ![368401316216371571721,68408262774702482004040,20080052818657525205009,9527811031196045889951,1098580724440637012704]
  phase_lower := by decide +kernel
  phase_upper := by decide +kernel
  accepted := by decide +kernel

def leaf0177 : Leaf 80 where
  rectangle := ⟨(263/800),(33/100),(91/128),(183/256)⟩
  data := momentData0074
  roots := ![368401316216371571721,68408262774702482004040,20080052818657525205009,9527811031196045889951,1098580724440637012704]
  phase_lower := by decide +kernel
  phase_upper := by decide +kernel
  accepted := by decide +kernel

def leaf0178 : Leaf 80 where
  rectangle := ⟨(131/400),(263/800),(183/256),(23/32)⟩
  data := momentData0074
  roots := ![366844381083186391742,67914164377767379303410,19854711979731099752566,9384274273662894785165,1077835155382251463842]
  phase_lower := by decide +kernel
  phase_upper := by decide +kernel
  accepted := by decide +kernel

def leaf0179 : Leaf 80 where
  rectangle := ⟨(131/400),(263/800),(91/128),(183/256)⟩
  data := momentData0074
  roots := ![366844381083186391742,67914164377767379303410,19854711979731099752566,9384274273662894785165,1077835155382251463842]
  phase_lower := by decide +kernel
  phase_upper := by decide +kernel
  accepted := by decide +kernel

def leaf0180 : Leaf 80 where
  rectangle := ⟨(527/1600),(33/100),(181/256),(91/128)⟩
  data := momentData0076
  roots := ![181544583253702072902,65195143661718092610008,20582937414800848771585,9814103185015106322204,910084403052035146849]
  phase_lower := by decide +kernel
  phase_upper := by decide +kernel
  accepted := by decide +kernel

def leaf0181 : Leaf 80 where
  rectangle := ⟨(263/800),(527/1600),(181/256),(91/128)⟩
  data := momentData0076
  roots := ![181428434515054689491,64960209687473947520313,20467182661240625124306,9739994459820142169056,901461382890278832401]
  phase_lower := by decide +kernel
  phase_upper := by decide +kernel
  accepted := by decide +kernel

def leaf0182 : Leaf 80 where
  rectangle := ⟨(527/1600),(33/100),(361/512),(181/256)⟩
  data := momentData0077
  roots := ![178514209782254102301,61919934410310670502678,21173422813176031245426,10099632711310980090203,807173512979751201185]
  phase_lower := by decide +kernel
  phase_upper := by decide +kernel
  accepted := by decide +kernel

def leaf0183 : Leaf 80 where
  rectangle := ⟨(527/1600),(33/100),(45/64),(361/512)⟩
  data := momentData0077
  roots := ![178514209782254102301,61919934410310670502678,21173422813176031245426,10099632711310980090203,807173512979751201185]
  phase_lower := by decide +kernel
  phase_upper := by decide +kernel
  accepted := by decide +kernel

def leaf0184 : Leaf 80 where
  rectangle := ⟨(263/800),(527/1600),(361/512),(181/256)⟩
  data := momentData0077
  roots := ![177634572909908410123,61697414924342352796710,21054286283932376726014,10023392922986192851676,799542662184463920405]
  phase_lower := by decide +kernel
  phase_upper := by decide +kernel
  accepted := by decide +kernel

def leaf0185 : Leaf 80 where
  rectangle := ⟨(263/800),(527/1600),(45/64),(361/512)⟩
  data := momentData0077
  roots := ![177634572909908410123,61697414924342352796710,21054286283932376726014,10023392922986192851676,799542662184463920405]
  phase_lower := by decide +kernel
  phase_upper := by decide +kernel
  accepted := by decide +kernel

def leaf0186 : Leaf 80 where
  rectangle := ⟨(21/64),(263/800),(181/256),(91/128)⟩
  data := momentData0078
  roots := ![180296038358038755262,64795885977443481730340,20348065080738427885654,9665435942746735223847,891947641189633999637]
  phase_lower := by decide +kernel
  phase_upper := by decide +kernel
  accepted := by decide +kernel

def leaf0187 : Leaf 80 where
  rectangle := ⟨(131/400),(21/64),(181/256),(91/128)⟩
  data := momentData0078
  roots := ![179666164660911313885,64561351247673377153053,20233183906355435698564,9592172307378800979022,883465161212781502898]
  phase_lower := by decide +kernel
  phase_upper := by decide +kernel
  accepted := by decide +kernel

def leaf0188 : Leaf 80 where
  rectangle := ⟨(21/64),(263/800),(361/512),(181/256)⟩
  data := momentData0079
  roots := ![176873267651042242151,61554106873550960345273,20934329128262672154291,9945068471397342683625,790070974863449572362]
  phase_lower := by decide +kernel
  phase_upper := by decide +kernel
  accepted := by decide +kernel

def leaf0189 : Leaf 80 where
  rectangle := ⟨(21/64),(263/800),(45/64),(361/512)⟩
  data := momentData0079
  roots := ![176873267651042242151,61554106873550960345273,20934329128262672154291,9945068471397342683625,790070974863449572362]
  phase_lower := by decide +kernel
  phase_upper := by decide +kernel
  accepted := by decide +kernel

def leaf0190 : Leaf 80 where
  rectangle := ⟨(131/400),(21/64),(361/512),(181/256)⟩
  data := momentData0079
  roots := ![176328941877548930651,61331907470484485251216,20816078062141130760412,9869709585169967365850,782573761146100027153]
  phase_lower := by decide +kernel
  phase_upper := by decide +kernel
  accepted := by decide +kernel

def leaf0191 : Leaf 80 where
  rectangle := ⟨(131/400),(21/64),(45/64),(361/512)⟩
  data := momentData0079
  roots := ![176328941877548930651,61331907470484485251216,20816078062141130760412,9869709585169967365850,782573761146100027153]
  phase_lower := by decide +kernel
  phase_upper := by decide +kernel
  accepted := by decide +kernel

end Erdos513.Certificates.ArithmeticA2Data
