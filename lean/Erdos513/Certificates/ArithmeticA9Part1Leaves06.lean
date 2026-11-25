import Erdos513.Certificates.ArithmeticA9Part1Moments

/- Original A9 rows, Howe--Huffman--Kohlmeyer--Kruer, Hexagon 2611.00583v1.
AI-assisted certificate generation. Every proof field is kernel checked;
the external arithmetic only proposes witnesses. -/
set_option maxHeartbeats 0
set_option maxRecDepth 300000
set_option Elab.async false

namespace Erdos513.Certificates.ArithmeticA9Part1Data
open ArithmeticWindowCertificate ArithmeticRows EndpointInterval
open ArithmeticGroupedMoments

def leaf0192 : Leaf 80 window where
  rectangle := ⟨(5941/25600),(149/640),(629/1000),(1261/2000)⟩
  data := momentData0001
  roots := ![-152907982269967922119,-6814799380020355687,527792121747754072,295396132978159557239,8313517743343450760,71333674414857999,204142329892053]
  phase_lower := by decide +kernel
  phase_upper := by decide +kernel
  accepted := by decide +kernel

def leaf0193 : Leaf 80 window where
  rectangle := ⟨(2961/12800),(5941/25600),(1261/2000),(79/125)⟩
  data := momentData0001
  roots := ![-174268607422299852937,-7372568619243347757,561595724479916816,295416201164581371439,8313517775692744607,71333674414857999,204142329892053]
  phase_lower := by decide +kernel
  phase_upper := by decide +kernel
  accepted := by decide +kernel

def leaf0194 : Leaf 80 window where
  rectangle := ⟨(2961/12800),(5941/25600),(629/1000),(1261/2000)⟩
  data := momentData0001
  roots := ![-167374644710895372481,-7306513201029165563,560453459709073950,295396105475025025561,8313517775692744607,71333674414857999,204142329892053]
  phase_lower := by decide +kernel
  phase_upper := by decide +kernel
  accepted := by decide +kernel

def leaf0195 : Leaf 80 window where
  rectangle := ⟨(2961/12800),(149/640),(313/500),(629/1000)⟩
  data := momentData0001
  roots := ![-106167970350111685002,-6665391341604491474,568828543889998388,298918179503581461173,8313517775692744607,71333674423331738,204142329892053]
  phase_lower := by decide +kernel
  phase_upper := by decide +kernel
  accepted := by decide +kernel

def leaf0196 : Leaf 80 window where
  rectangle := ⟨(5903/25600),(2961/12800),(1261/2000),(79/125)⟩
  data := momentData0001
  roots := ![-188768946969891110972,-7865557926085722582,594024925031006710,295416174011696492389,8313517807527189865,71333674423331738,204142329892053]
  phase_lower := by decide +kernel
  phase_upper := by decide +kernel
  accepted := by decide +kernel

def leaf0197 : Leaf 80 window where
  rectangle := ⟨(5903/25600),(2961/12800),(629/1000),(1261/2000)⟩
  data := momentData0001
  roots := ![-181795207335304415856,-7795091968919841159,592801822000797300,295396078321473930766,8313517807527189865,71333674423331738,204142329892053]
  phase_lower := by decide +kernel
  phase_upper := by decide +kernel
  accepted := by decide +kernel

def leaf0198 : Leaf 80 window where
  rectangle := ⟨(1471/6400),(5903/25600),(1261/2000),(101/160)⟩
  data := momentData0001
  roots := ![-214950968379250037231,-8369922453944323433,622328752090513998,293627129968657293904,8313517838853403009,71333674423331738,204142329892053]
  phase_lower := by decide +kernel
  phase_upper := by decide +kernel
  accepted := by decide +kernel

def leaf0199 : Leaf 80 window where
  rectangle := ⟨(1471/6400),(5903/25600),(101/160),(79/125)⟩
  data := momentData0001
  roots := ![-218411102250730330755,-8407176666850851718,622973629405893780,293632132066926561251,8313517838853403009,71333674423331738,204142329892053]
  phase_lower := by decide +kernel
  phase_upper := by decide +kernel
  accepted := by decide +kernel

def leaf0200 : Leaf 80 window where
  rectangle := ⟨(1471/6400),(5903/25600),(629/1000),(1261/2000)⟩
  data := momentData0001
  roots := ![-196169670143195052244,-8280545709873776314,624839214418351027,295396051514163028750,8313517838853403009,71333674423331738,204142329892053]
  phase_lower := by decide +kernel
  phase_upper := by decide +kernel
  accepted := by decide +kernel

def leaf0201 : Leaf 80 window where
  rectangle := ⟨(1471/6400),(2961/12800),(313/500),(629/1000)⟩
  data := momentData0001
  roots := ![-134853627903575310388,-7624402651464056719,633633800477509314,298918123711615742861,8313517838853403009,71333674431805476,204142329892053]
  phase_lower := by decide +kernel
  phase_upper := by decide +kernel
  accepted := by decide +kernel

def leaf0202 : Leaf 80 window where
  rectangle := ⟨(2961/12800),(149/640),(623/1000),(313/500)⟩
  data := momentData0001
  roots := ![-91215682991703504522,-6539647037961797557,566624130303347341,298909652974387579574,8313517775692744607,71333674423331738,204142329892053]
  phase_lower := by decide +kernel
  phase_upper := by decide +kernel
  accepted := by decide +kernel

def leaf0203 : Leaf 80 window where
  rectangle := ⟨(2961/12800),(149/640),(31/50),(623/1000)⟩
  data := momentData0001
  roots := ![-75527001880281620144,-6412453517556290119,564247388023236654,299112648301448190643,8313517775692744607,71333674423331738,204142329892053]
  phase_lower := by decide +kernel
  phase_upper := by decide +kernel
  accepted := by decide +kernel

def leaf0204 : Leaf 80 window where
  rectangle := ⟨(1471/6400),(2961/12800),(623/1000),(313/500)⟩
  data := momentData0001
  roots := ![-119577437275480477657,-7480588399341045746,631076530161753269,298909598877560027890,8313517838853403009,71333674431805476,204142329892053]
  phase_lower := by decide +kernel
  phase_upper := by decide +kernel
  accepted := by decide +kernel

def leaf0205 : Leaf 80 window where
  rectangle := ⟨(1471/6400),(2961/12800),(31/50),(623/1000)⟩
  data := momentData0001
  roots := ![-103561860978183180820,-7335116475859312193,628327069947632435,299112594129020962404,8313517838853403009,71333674431805476,204142329892053]
  phase_lower := by decide +kernel
  phase_upper := by decide +kernel
  accepted := by decide +kernel

def leaf0206 : Leaf 80 window where
  rectangle := ⟨(11749/51200),(1471/6400),(1261/2000),(79/125)⟩
  data := momentData0001
  roots := ![-222083459368828948576,-8842687382616930310,640337809900978953,295416120609950553754,8313517854328012907,71333674431805476,204142329892053]
  phase_lower := by decide +kernel
  phase_upper := by decide +kernel
  accepted := by decide +kernel

def leaf0207 : Leaf 80 window where
  rectangle := ⟨(1173/5120),(11749/51200),(1261/2000),(79/125)⟩
  data := momentData0001
  roots := ![-229262683204816017908,-9084856406721768270,656211519487840641,295416107506483469279,8313517869677927803,71333674423331738,204142329892053]
  phase_lower := by decide +kernel
  phase_upper := by decide +kernel
  accepted := by decide +kernel

def leaf0208 : Leaf 80 window where
  rectangle := ⟨(1173/5120),(1471/6400),(629/1000),(1261/2000)⟩
  data := momentData0001
  roots := ![-210498033134567281643,-8762884450072364865,656567636309119595,295396025049770459760,8313517869677927803,71333674431805476,204142329892053]
  phase_lower := by decide +kernel
  phase_upper := by decide +kernel
  accepted := by decide +kernel

def leaf0209 : Leaf 80 window where
  rectangle := ⟨(11711/51200),(1173/5120),(1261/2000),(79/125)⟩
  data := momentData0001
  roots := ![-236430318120255173074,-9326243447651140261,672008266932976129,295416094487503250108,8313517884904092907,71333674431805476,204142329892053]
  phase_lower := by decide +kernel
  phase_upper := by decide +kernel
  accepted := by decide +kernel

def leaf0210 : Leaf 80 window where
  rectangle := ⟨(2923/12800),(11711/51200),(1261/2000),(79/125)⟩
  data := momentData0001
  roots := ![-243586364115146414076,-9566849769991016765,687728301401583532,295416081552600675752,8313517900007162596,71333674431805476,204142329892053]
  phase_lower := by decide +kernel
  phase_upper := by decide +kernel
  accepted := by decide +kernel

def leaf0211 : Leaf 80 window where
  rectangle := ⟨(2923/12800),(1173/5120),(629/1000),(1261/2000)⟩
  data := momentData0001
  roots := ![-224780296309421104055,-9242118215697000651,687989080572445016,295395998924995679750,8313517900007162596,71333674431805476,204142329892053]
  phase_lower := by decide +kernel
  phase_upper := by decide +kernel
  accepted := by decide +kernel

def leaf0212 : Leaf 80 window where
  rectangle := ⟨(2923/12800),(1471/6400),(313/500),(629/1000)⟩
  data := momentData0001
  roots := ![-163356547302224499364,-8571185313405441767,697194630770468701,298918069333372624050,8313517900007162596,71333674440279215,204142329892053]
  phase_lower := by decide +kernel
  phase_upper := by decide +kernel
  accepted := by decide +kernel

def leaf0213 : Leaf 80 window where
  rectangle := ⟨(11673/51200),(2923/12800),(1261/2000),(79/125)⟩
  data := momentData0001
  roots := ![-250730821189489740912,-9806676638327368262,703371871654870098,295416068701367849298,8313517914988154788,71333674431805476,204142329892053]
  phase_lower := by decide +kernel
  phase_upper := by decide +kernel
  accepted := by decide +kernel

def leaf0214 : Leaf 80 window where
  rectangle := ⟨(5827/25600),(11673/51200),(1261/2000),(79/125)⟩
  data := momentData0001
  roots := ![-257863689343285153582,-10045725317246165234,718939226050052207,295416055933398195269,8313517929847651152,71333674440279215,204142329892053]
  phase_lower := by decide +kernel
  phase_upper := by decide +kernel
  accepted := by decide +kernel

def leaf0215 : Leaf 80 window where
  rectangle := ⟨(5827/25600),(2923/12800),(629/1000),(1261/2000)⟩
  data := momentData0001
  roots := ![-239016459667756519480,-9718257032929077512,719105533659626864,295395973136559391776,8313517929847651152,71333674440279215,204142329892053]
  phase_lower := by decide +kernel
  phase_upper := by decide +kernel
  accepted := by decide +kernel

def leaf0216 : Leaf 80 window where
  rectangle := ⟨(2327/10240),(5827/25600),(1261/2000),(79/125)⟩
  data := momentData0001
  roots := ![-264984968576532652086,-10283997071333378162,734430612540355372,295416043248286457474,8313517944586451481,71333674431805476,204142329892053]
  phase_lower := by decide +kernel
  phase_upper := by decide +kernel
  accepted := by decide +kernel

def leaf0217 : Leaf 80 window where
  rectangle := ⟨(363/1600),(2327/10240),(1261/2000),(101/160)⟩
  data := momentData0001
  roots := ![-283764193309918507749,-10539778682935980267,745196097278256747,293627014623862390685,8313517959205428277,71333674440279215,204142329892053]
  phase_lower := by decide +kernel
  phase_upper := by decide +kernel
  accepted := by decide +kernel

def leaf0218 : Leaf 80 window where
  rectangle := ⟨(363/1600),(2327/10240),(101/160),(79/125)⟩
  data := momentData0001
  roots := ![-287393520479160671127,-10586683480813465146,746031274669681758,293632016710447254712,8313517959205428277,71333674440279215,204142329892053]
  phase_lower := by decide +kernel
  phase_upper := by decide +kernel
  accepted := by decide +kernel

def leaf0219 : Leaf 80 window where
  rectangle := ⟨(363/1600),(5827/25600),(629/1000),(1261/2000)⟩
  data := momentData0001
  roots := ![-253206523209573527915,-10191310927949989285,749918975573922258,295395947681203477358,8313517959205428277,71333674440279215,204142329892053]
  phase_lower := by decide +kernel
  phase_upper := by decide +kernel
  accepted := by decide +kernel

def leaf0220 : Leaf 80 window where
  rectangle := ⟨(363/1600),(2923/12800),(313/500),(629/1000)⟩
  data := momentData0001
  roots := ![-191676728546059251931,-9505817794392782304,759527068359797455,298918016341813183654,8313517959205428277,71333674448752954,204142329892053]
  phase_lower := by decide +kernel
  phase_upper := by decide +kernel
  accepted := by decide +kernel

def leaf0221 : Leaf 80 window where
  rectangle := ⟨(2923/12800),(1471/6400),(623/1000),(313/500)⟩
  data := momentData0001
  roots := ![-147758530228881643214,-8409531521322855126,694291201553688041,298909546151348125433,8313517900007162596,71333674440279215,204142329892053]
  phase_lower := by decide +kernel
  phase_upper := by decide +kernel
  accepted := by decide +kernel

def leaf0222 : Leaf 80 window where
  rectangle := ⟨(2923/12800),(1471/6400),(31/50),(623/1000)⟩
  data := momentData0001
  roots := ![-131418154664772003134,-8246014261337484245,691176102446250550,299112541328974547726,8313517900007162596,71333674440279215,204142329892053]
  phase_lower := by decide +kernel
  phase_upper := by decide +kernel
  accepted := by decide +kernel

def leaf0223 : Leaf 80 window where
  rectangle := ⟨(363/1600),(2923/12800),(623/1000),(313/500)⟩
  data := momentData0001
  roots := ![-175758961851907001194,-9326553392465473061,756284092775572122,298909494769540396743,8313517959205428277,71333674448752954,204142329892053]
  phase_lower := by decide +kernel
  phase_upper := by decide +kernel
  accepted := by decide +kernel

end Erdos513.Certificates.ArithmeticA9Part1Data
