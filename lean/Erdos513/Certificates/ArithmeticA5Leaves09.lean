import Erdos513.Certificates.ArithmeticA5Moments10
import Erdos513.Certificates.ArithmeticA5Moments11
import Erdos513.Certificates.ArithmeticA5Moments12

/- Original A5 integer rows with proposed endpoint enclosures. All proof
fields below are checked in the Lean kernel; no external computation is trusted. -/
set_option maxHeartbeats 0
set_option maxRecDepth 300000
set_option Elab.async false

namespace Erdos513.Certificates.ArithmeticA5Data
open ArithmeticA5Certificate ArithmeticRows EndpointInterval
open ArithmeticGroupedMoments

def leaf0576 : Leaf 80 where
  rectangle := ⟨(19/100),(39/200),(161/200),(41/50)⟩
  data := momentData0174
  roots := ![3460620282040884845581,30580416936501562377,1053366090785312337067,1121684849062535744871,53699776013519691819]
  phase_lower := by decide +kernel
  phase_upper := by decide +kernel
  accepted := by decide +kernel

def leaf0577 : Leaf 80 where
  rectangle := ⟨(19/100),(39/200),(79/100),(161/200)⟩
  data := momentData0174
  roots := ![3538836678403411421814,91967119563107515443,1053366090785312337067,1121684849062535744871,53699776013519691819]
  phase_lower := by decide +kernel
  phase_upper := by decide +kernel
  accepted := by decide +kernel

def leaf0578 : Leaf 80 where
  rectangle := ⟨(79/400),(1/5),(313/400),(79/100)⟩
  data := momentData0176
  roots := ![1465127876805735144160,17178211311875499691,3439225420372126454111,748022350973877269066,46005975000577807057]
  phase_lower := by decide +kernel
  phase_upper := by decide +kernel
  accepted := by decide +kernel

def leaf0579 : Leaf 80 where
  rectangle := ⟨(79/400),(1/5),(31/40),(313/400)⟩
  data := momentData0176
  roots := ![1767042408340227290654,73722644097380816390,3439225420372126454111,748022350973877269066,46005975000577807057]
  phase_lower := by decide +kernel
  phase_upper := by decide +kernel
  accepted := by decide +kernel

def leaf0580 : Leaf 80 where
  rectangle := ⟨(39/200),(79/400),(313/400),(79/100)⟩
  data := momentData0177
  roots := ![1460673351251005575458,16765229820187009478,3471756825940008989860,743027035796687519947,45892178145628753127]
  phase_lower := by decide +kernel
  phase_upper := by decide +kernel
  accepted := by decide +kernel

def leaf0581 : Leaf 80 where
  rectangle := ⟨(39/200),(79/400),(31/40),(313/400)⟩
  data := momentData0177
  roots := ![1761919252150909448928,71862957087014806734,3471756825940008989860,743027035796687519947,45892178145628753127]
  phase_lower := by decide +kernel
  phase_upper := by decide +kernel
  accepted := by decide +kernel

def leaf0582 : Leaf 80 where
  rectangle := ⟨(79/400),(1/5),(307/400),(31/40)⟩
  data := momentData0178
  roots := ![1422040655186306344893,27965669214355525876,4962730319826993554213,473221334089381510922,38172176093898994467]
  phase_lower := by decide +kernel
  phase_upper := by decide +kernel
  accepted := by decide +kernel

def leaf0583 : Leaf 80 where
  rectangle := ⟨(159/800),(1/5),(19/25),(611/800)⟩
  data := momentData0178
  roots := ![1271270580680082856403,107902183701473744268,4962729587425576709478,473221245001547032256,38172176043121493910]
  phase_lower := by decide +kernel
  phase_upper := by decide +kernel
  accepted := by decide +kernel

def leaf0584 : Leaf 80 where
  rectangle := ⟨(159/800),(1/5),(611/800),(307/400)⟩
  data := momentData0178
  roots := ![887496281775917246687,60492711056992183305,4962729587425576709478,473221245001547032256,38172176043121493910]
  phase_lower := by decide +kernel
  phase_upper := by decide +kernel
  accepted := by decide +kernel

def leaf0585 : Leaf 80 where
  rectangle := ⟨(79/400),(159/800),(19/25),(307/400)⟩
  data := momentData0178
  roots := ![1567002870110163875811,121275407348013492787,4962723847395694209910,473221306558939906457,38172176079795621714]
  phase_lower := by decide +kernel
  phase_upper := by decide +kernel
  accepted := by decide +kernel

def leaf0586 : Leaf 80 where
  rectangle := ⟨(39/200),(79/400),(307/400),(31/40)⟩
  data := momentData0178
  roots := ![1583609460064483036075,31144002194419886995,4962718919609607048286,473221451248990795930,38172176162978373064]
  phase_lower := by decide +kernel
  phase_upper := by decide +kernel
  accepted := by decide +kernel

def leaf0587 : Leaf 80 where
  rectangle := ⟨(39/200),(79/400),(19/25),(611/800)⟩
  data := momentData0178
  roots := ![1192837206489962784309,114217979878289678071,4962718919609607048286,473221451248990795930,38172176162978373064]
  phase_lower := by decide +kernel
  phase_upper := by decide +kernel
  accepted := by decide +kernel

def leaf0588 : Leaf 80 where
  rectangle := ⟨(39/200),(79/400),(611/800),(307/400)⟩
  data := momentData0178
  roots := ![830088760652540852023,66960597265132399110,4962718919609607048286,473221451248990795930,38172176162978373064]
  phase_lower := by decide +kernel
  phase_upper := by decide +kernel
  accepted := by decide +kernel

def leaf0589 : Leaf 80 where
  rectangle := ⟨(77/400),(39/200),(313/400),(79/100)⟩
  data := momentData0180
  roots := ![1444420128706640755412,22324687220795671236,3601820278908296047520,714333335952907290125,45022763992080664065]
  phase_lower := by decide +kernel
  phase_upper := by decide +kernel
  accepted := by decide +kernel

def leaf0590 : Leaf 80 where
  rectangle := ⟨(77/400),(39/200),(31/40),(313/400)⟩
  data := momentData0180
  roots := ![1743067952076541090675,103092747807692279245,3601820278908296047520,714333335952907290125,45022763992080664065]
  phase_lower := by decide +kernel
  phase_upper := by decide +kernel
  accepted := by decide +kernel

def leaf0591 : Leaf 80 where
  rectangle := ⟨(19/100),(77/400),(313/400),(79/100)⟩
  data := momentData0180
  roots := ![1624215317073530624010,26196191543606246786,3601812331981456335801,714333404449701350147,45022764033893624605]
  phase_lower := by decide +kernel
  phase_upper := by decide +kernel
  accepted := by decide +kernel

def leaf0592 : Leaf 80 where
  rectangle := ⟨(19/100),(77/400),(31/40),(313/400)⟩
  data := momentData0180
  roots := ![1620831814278959708103,106758928904660501184,3601812331981456335801,714333404449701350147,45022764033893624605]
  phase_lower := by decide +kernel
  phase_upper := by decide +kernel
  accepted := by decide +kernel

def leaf0593 : Leaf 80 where
  rectangle := ⟨(77/400),(39/200),(307/400),(31/40)⟩
  data := momentData0178
  roots := ![1757032457712722548802,34240770514635815080,4962707943582825491090,473221562518565848813,38172176227747560708]
  phase_lower := by decide +kernel
  phase_upper := by decide +kernel
  accepted := by decide +kernel

def leaf0594 : Leaf 80 where
  rectangle := ⟨(77/400),(39/200),(19/25),(307/400)⟩
  data := momentData0178
  roots := ![1443642204839646615040,128894412100946915278,4962707943582825491090,473221562518565848813,38172176227747560708]
  phase_lower := by decide +kernel
  phase_upper := by decide +kernel
  accepted := by decide +kernel

def leaf0595 : Leaf 80 where
  rectangle := ⟨(19/100),(77/400),(307/400),(31/40)⟩
  data := momentData0178
  roots := ![1928205016633242360712,37257034042511439478,4962697381087875853721,473221668123007195223,38172176288424433528]
  phase_lower := by decide +kernel
  phase_upper := by decide +kernel
  accepted := by decide +kernel

def leaf0596 : Leaf 80 where
  rectangle := ⟨(19/100),(77/400),(19/25),(307/400)⟩
  data := momentData0178
  roots := ![1395738943137962721439,131687980847742592950,4962697381087875853721,473221668123007195223,38172176288424433528]
  phase_lower := by decide +kernel
  phase_upper := by decide +kernel
  accepted := by decide +kernel

def leaf0597 : Leaf 80 where
  rectangle := ⟨(23/100),(27/100),(22/25),1⟩
  data := momentData0181
  roots := ![21553335333515371458495,105719034954094727293,759554620498903617,1270475444182218742711,58911726606687107887]
  phase_lower := by decide +kernel
  phase_upper := by decide +kernel
  accepted := by decide +kernel

def leaf0598 : Leaf 80 where
  rectangle := ⟨(1/4),(27/100),(41/50),(22/25)⟩
  data := momentData0182
  roots := ![12261782573086284227833,59237478965160861371,415006959449470620,1091339406106692801125,55215385635035423519]
  phase_lower := by decide +kernel
  phase_upper := by decide +kernel
  accepted := by decide +kernel

def leaf0599 : Leaf 80 where
  rectangle := ⟨(13/50),(27/100),(79/100),(41/50)⟩
  data := momentData0183
  roots := ![6172059851018049627270,29596356277900180745,319685324893689105,552032807686675993172,49121116218033408850]
  phase_lower := by decide +kernel
  phase_upper := by decide +kernel
  accepted := by decide +kernel

def leaf0600 : Leaf 80 where
  rectangle := ⟨(53/200),(27/100),(31/40),(79/100)⟩
  data := momentData0184
  roots := ![3083514134072291700061,13998711594500864854,180722986039760880,302953844820495995906,44768357052079686081]
  phase_lower := by decide +kernel
  phase_upper := by decide +kernel
  accepted := by decide +kernel

def leaf0601 : Leaf 80 where
  rectangle := ⟨(53/200),(27/100),(19/25),(31/40)⟩
  data := momentData0184
  roots := ![3713194346973913677507,14026139177857126184,180722986039760880,302953844820495995906,44768357052079686081]
  phase_lower := by decide +kernel
  phase_upper := by decide +kernel
  accepted := by decide +kernel

def leaf0602 : Leaf 80 where
  rectangle := ⟨(13/50),(53/200),(31/40),(79/100)⟩
  data := momentData0185
  roots := ![3161235930745325848267,15378250404221046396,601557433877046563398,616852566378553062837,48197034093074238489]
  phase_lower := by decide +kernel
  phase_upper := by decide +kernel
  accepted := by decide +kernel

def leaf0603 : Leaf 80 where
  rectangle := ⟨(13/50),(53/200),(19/25),(31/40)⟩
  data := momentData0185
  roots := ![3819661698477889910388,15404499866604638472,601557433877046563398,616852566378553062837,48197034093074238489]
  phase_lower := by decide +kernel
  phase_upper := by decide +kernel
  accepted := by decide +kernel

def leaf0604 : Leaf 80 where
  rectangle := ⟨(1/4),(13/50),(79/100),(41/50)⟩
  data := momentData0186
  roots := ![6421542070404818196408,29659608691514514168,210055930681873856,1003592558914748374918,53283965363587725925]
  phase_lower := by decide +kernel
  phase_upper := by decide +kernel
  accepted := by decide +kernel

def leaf0605 : Leaf 80 where
  rectangle := ⟨(51/200),(13/50),(31/40),(79/100)⟩
  data := momentData0187
  roots := ![3124567982389072888891,14636966132565872409,1174091033372033768490,581008149404771127854,46809963669504927041]
  phase_lower := by decide +kernel
  phase_upper := by decide +kernel
  accepted := by decide +kernel

def leaf0606 : Leaf 80 where
  rectangle := ⟨(51/200),(13/50),(19/25),(31/40)⟩
  data := momentData0187
  roots := ![3776572407433758524462,14661308718356428841,1174091033372033768490,581008149404771127854,46809963669504927041]
  phase_lower := by decide +kernel
  phase_upper := by decide +kernel
  accepted := by decide +kernel

def leaf0607 : Leaf 80 where
  rectangle := ⟨(1/4),(51/200),(31/40),(79/100)⟩
  data := momentData0188
  roots := ![3178275365924149824220,15846192196758300187,1945838658655115374411,894944597874919674431,50061157502464205299]
  phase_lower := by decide +kernel
  phase_upper := by decide +kernel
  accepted := by decide +kernel

def leaf0608 : Leaf 80 where
  rectangle := ⟨(1/4),(51/200),(19/25),(307/400)⟩
  data := momentData0188
  roots := ![3043700515161581167696,15601045457045137622,1945838658655115374411,894944597874919674431,50061157502464205299]
  phase_lower := by decide +kernel
  phase_upper := by decide +kernel
  accepted := by decide +kernel

def leaf0609 : Leaf 80 where
  rectangle := ⟨(1/4),(51/200),(307/400),(31/40)⟩
  data := momentData0188
  roots := ![2166811119520888235617,15602728112382174205,1945838658655115374411,894944597874919674431,50061157502464205299]
  phase_lower := by decide +kernel
  phase_upper := by decide +kernel
  accepted := by decide +kernel

def leaf0610 : Leaf 80 where
  rectangle := ⟨(6/25),(1/4),(41/50),(17/20)⟩
  data := momentData0189
  roots := ![5708174728041811891217,39827545506689761917,285174015147939003,1271881304245315533951,56958708761007052803]
  phase_lower := by decide +kernel
  phase_upper := by decide +kernel
  accepted := by decide +kernel

def leaf0611 : Leaf 80 where
  rectangle := ⟨(6/25),(1/4),(17/20),(22/25)⟩
  data := momentData0189
  roots := ![9090557767636440970362,41756298274445727829,285174015147939003,1271881304245315533951,56958708761007052803]
  phase_lower := by decide +kernel
  phase_upper := by decide +kernel
  accepted := by decide +kernel

def leaf0612 : Leaf 80 where
  rectangle := ⟨(23/100),(6/25),(41/50),(17/20)⟩
  data := momentData0190
  roots := ![7592420742478858093524,25558073854843348724,205769645989798017,1272876773455417054910,57740065399217830145]
  phase_lower := by decide +kernel
  phase_upper := by decide +kernel
  accepted := by decide +kernel

def leaf0613 : Leaf 80 where
  rectangle := ⟨(23/100),(6/25),(17/20),(22/25)⟩
  data := momentData0190
  roots := ![5918735719918393431765,25079442048054340296,205769645989798017,1272876773455417054910,57740065399217830145]
  phase_lower := by decide +kernel
  phase_upper := by decide +kernel
  accepted := by decide +kernel

def leaf0614 : Leaf 80 where
  rectangle := ⟨(6/25),(1/4),(79/100),(41/50)⟩
  data := momentData0191
  roots := ![6321692582981482566944,30238697687045611773,1323952015246633449760,1078917011370603946082,53031414145603443330]
  phase_lower := by decide +kernel
  phase_upper := by decide +kernel
  accepted := by decide +kernel

def leaf0615 : Leaf 80 where
  rectangle := ⟨(49/200),(1/4),(31/40),(79/100)⟩
  data := momentData0188
  roots := ![3758164829296154024518,39653217283490494083,1945837046071409662373,894944173085286599520,50061157191320022532]
  phase_lower := by decide +kernel
  phase_upper := by decide +kernel
  accepted := by decide +kernel

def leaf0616 : Leaf 80 where
  rectangle := ⟨(99/400),(1/4),(19/25),(31/40)⟩
  data := momentData0188
  roots := ![3411596743570567012405,26254716900190777633,1945801144480316636069,894943977346909208049,50061157112892917748]
  phase_lower := by decide +kernel
  phase_upper := by decide +kernel
  accepted := by decide +kernel

def leaf0617 : Leaf 80 where
  rectangle := ⟨(49/200),(99/400),(19/25),(307/400)⟩
  data := momentData0188
  roots := ![2482575463227949300415,37624500980166935545,1945801427582587347363,894943784918870471158,50061156972356728232]
  phase_lower := by decide +kernel
  phase_upper := by decide +kernel
  accepted := by decide +kernel

def leaf0618 : Leaf 80 where
  rectangle := ⟨(49/200),(99/400),(307/400),(31/40)⟩
  data := momentData0188
  roots := ![1789293055172767303826,37633463763993985515,1945801427582587347363,894943784918870471158,50061156972356728232]
  phase_lower := by decide +kernel
  phase_upper := by decide +kernel
  accepted := by decide +kernel

def leaf0619 : Leaf 80 where
  rectangle := ⟨(6/25),(49/200),(31/40),(79/100)⟩
  data := momentData0192
  roots := ![3086451503251386163277,15280145323488242085,3330213609952938104966,760786055386907626851,46673067535849402208]
  phase_lower := by decide +kernel
  phase_upper := by decide +kernel
  accepted := by decide +kernel

def leaf0620 : Leaf 80 where
  rectangle := ⟨(97/400),(49/200),(19/25),(31/40)⟩
  data := momentData0193
  roots := ![2727243597397765785552,8210766623870925559,3655560196085276603609,709112540501308188195,45214984592291112703]
  phase_lower := by decide +kernel
  phase_upper := by decide +kernel
  accepted := by decide +kernel

def leaf0621 : Leaf 80 where
  rectangle := ⟨(6/25),(97/400),(19/25),(307/400)⟩
  data := momentData0193
  roots := ![1709710043184386402983,19404237243775566612,3655549163552571464755,709112506623107629830,45214984547758818322]
  phase_lower := by decide +kernel
  phase_upper := by decide +kernel
  accepted := by decide +kernel

def leaf0622 : Leaf 80 where
  rectangle := ⟨(6/25),(97/400),(307/400),(31/40)⟩
  data := momentData0193
  roots := ![1796003107845657110211,19428053786100560695,3655549163552571464755,709112506623107629830,45214984547758818322]
  phase_lower := by decide +kernel
  phase_upper := by decide +kernel
  accepted := by decide +kernel

def leaf0623 : Leaf 80 where
  rectangle := ⟨(47/200),(6/25),(79/100),(41/50)⟩
  data := momentData0194
  roots := ![5645998244148777108555,17938951424292298242,1227279663644330923902,1093442859322323725742,53561863011361266246]
  phase_lower := by decide +kernel
  phase_upper := by decide +kernel
  accepted := by decide +kernel

def leaf0624 : Leaf 80 where
  rectangle := ⟨(23/100),(47/200),(79/100),(41/50)⟩
  data := momentData0195
  roots := ![5721438890048634778909,14238538457002200983,283856288665099130634,1234396468786635528448,55858987646354995092]
  phase_lower := by decide +kernel
  phase_upper := by decide +kernel
  accepted := by decide +kernel

def leaf0625 : Leaf 80 where
  rectangle := ⟨(47/200),(6/25),(31/40),(79/100)⟩
  data := momentData0196
  roots := ![3063944090687604766691,15536160306684368882,3387621972258614562082,755761164371807007985,46475035550573037000]
  phase_lower := by decide +kernel
  phase_upper := by decide +kernel
  accepted := by decide +kernel

def leaf0626 : Leaf 80 where
  rectangle := ⟨(19/80),(6/25),(307/400),(31/40)⟩
  data := momentData0197
  roots := ![1533624744325582317393,7740913250262755002,3737720343193640920211,693700584650414176844,44764775569752418378]
  phase_lower := by decide +kernel
  phase_upper := by decide +kernel
  accepted := by decide +kernel

def leaf0627 : Leaf 80 where
  rectangle := ⟨(19/80),(6/25),(19/25),(307/400)⟩
  data := momentData0197
  roots := ![1835043942035899910004,7741159705274839021,3737720343193640920211,693700584650414176844,44764775569752418378]
  phase_lower := by decide +kernel
  phase_upper := by decide +kernel
  accepted := by decide +kernel

def leaf0628 : Leaf 80 where
  rectangle := ⟨(47/200),(19/80),(307/400),(31/40)⟩
  data := momentData0197
  roots := ![1779872467754553987310,18907874803693628811,3737709982730695878913,693700541405436875761,44764775524156512064]
  phase_lower := by decide +kernel
  phase_upper := by decide +kernel
  accepted := by decide +kernel

def leaf0629 : Leaf 80 where
  rectangle := ⟨(47/200),(19/80),(19/25),(307/400)⟩
  data := momentData0197
  roots := ![1701359477850599019674,18886176794404010276,3737709982730695878913,693700541405436875761,44764775524156512064]
  phase_lower := by decide +kernel
  phase_upper := by decide +kernel
  accepted := by decide +kernel

def leaf0630 : Leaf 80 where
  rectangle := ⟨(23/100),(47/200),(31/40),(79/100)⟩
  data := momentData0198
  roots := ![3090408066006476606134,14932033750099241311,3117266264057377429962,800744097609195036206,47637110130973842084]
  phase_lower := by decide +kernel
  phase_upper := by decide +kernel
  accepted := by decide +kernel

def leaf0631 : Leaf 80 where
  rectangle := ⟨(93/400),(47/200),(307/400),(31/40)⟩
  data := momentData0199
  roots := ![1500468629756485337304,7562312629411685938,4440357340428563769383,575782301928039720627,41684516662706518910]
  phase_lower := by decide +kernel
  phase_upper := by decide +kernel
  accepted := by decide +kernel

def leaf0632 : Leaf 80 where
  rectangle := ⟨(93/400),(47/200),(19/25),(307/400)⟩
  data := momentData0199
  roots := ![1796502135358479884504,7564650402700603992,4440357340428563769383,575782301928039720627,41684516662706518910]
  phase_lower := by decide +kernel
  phase_upper := by decide +kernel
  accepted := by decide +kernel

def leaf0633 : Leaf 80 where
  rectangle := ⟨(23/100),(93/400),(307/400),(31/40)⟩
  data := momentData0200
  roots := ![1500330080851080087306,7382972684078892073,4378800369073619335609,587382305270820911228,41992734302946004216]
  phase_lower := by decide +kernel
  phase_upper := by decide +kernel
  accepted := by decide +kernel

def leaf0634 : Leaf 80 where
  rectangle := ⟨(23/100),(93/400),(19/25),(307/400)⟩
  data := momentData0200
  roots := ![1796829580188911725275,7386257172092961214,4378800369073619335609,587382305270820911228,41992734302946004216]
  phase_lower := by decide +kernel
  phase_upper := by decide +kernel
  accepted := by decide +kernel

def leaf0635 : Leaf 80 where
  rectangle := ⟨(27/100),(8/25),(22/25),1⟩
  data := momentData0201
  roots := ![23104768262641313104132,163992802160098337554,1930239083386930746,1075197799705590948583,57742245575113863641]
  phase_lower := by decide +kernel
  phase_upper := by decide +kernel
  accepted := by decide +kernel

def leaf0636 : Leaf 80 where
  rectangle := ⟨(59/200),(8/25),(41/50),(22/25)⟩
  data := momentData0202
  roots := ![11531733965846555034728,78492439860402365971,1178872218417758419,7686861857464781,39800034197871751301]
  phase_lower := by decide +kernel
  phase_upper := by decide +kernel
  accepted := by decide +kernel

def leaf0637 : Leaf 80 where
  rectangle := ⟨(123/400),(8/25),(19/25),(79/100)⟩
  data := momentData0202
  roots := ![10925490218024250807652,56378670246688405342,1178872185404557849,6630368459781673,39800034197871751301]
  phase_lower := by decide +kernel
  phase_upper := by decide +kernel
  accepted := by decide +kernel

def leaf0638 : Leaf 80 where
  rectangle := ⟨(123/400),(8/25),(79/100),(41/50)⟩
  data := momentData0202
  roots := ![7107453702092986358673,60798208518007110203,1178872185404557849,6630368459781673,39800034197871751301]
  phase_lower := by decide +kernel
  phase_upper := by decide +kernel
  accepted := by decide +kernel

def leaf0639 : Leaf 80 where
  rectangle := ⟨(59/200),(123/400),(79/100),(41/50)⟩
  data := momentData0203
  roots := ![6115661890053304895677,37577669007190848506,521004833606415853,8987680363469858,39873401095110797169]
  phase_lower := by decide +kernel
  phase_upper := by decide +kernel
  accepted := by decide +kernel

end Erdos513.Certificates.ArithmeticA5Data
