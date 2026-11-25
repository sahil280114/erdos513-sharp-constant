import Erdos513.Certificates.ArithmeticA2Moments03

/- Original A2 integer rows with proposed endpoint enclosures. All proof
fields below are checked in the Lean kernel; no external computation is trusted. -/
set_option maxHeartbeats 0
set_option maxRecDepth 300000
set_option Elab.async false

namespace Erdos513.Certificates.ArithmeticA2Data
open ArithmeticA2Certificate ArithmeticRows EndpointInterval

def leaf0256 : Leaf 80 where
  rectangle := ⟨(13/40),(521/1600),(179/256),(359/512)⟩
  data := momentData0100
  roots := ![169997631526523318908,58751880966324169370805,19606825463366352892956,9922619188184712762755,932165221214157331997]
  phase_lower := by decide +kernel
  phase_upper := by decide +kernel
  accepted := by decide +kernel

def leaf0257 : Leaf 80 where
  rectangle := ⟨(521/1600),(261/800),(357/512),(179/256)⟩
  data := momentData0101
  roots := ![160078699178722724285,51913548976772138763197,18972715644004435609634,10929045383969025803920,1234920951816616828539]
  phase_lower := by decide +kernel
  phase_upper := by decide +kernel
  accepted := by decide +kernel

def leaf0258 : Leaf 80 where
  rectangle := ⟨(521/1600),(261/800),(89/128),(357/512)⟩
  data := momentData0101
  roots := ![160078699178722724285,51913548976772138763197,18972715644004435609634,10929045383969025803920,1234920951816616828539]
  phase_lower := by decide +kernel
  phase_upper := by decide +kernel
  accepted := by decide +kernel

def leaf0259 : Leaf 80 where
  rectangle := ⟨(13/40),(521/1600),(357/512),(179/256)⟩
  data := momentData0101
  roots := ![160061033800518932783,51725174984904183425066,18865175775880524468051,10845606847703362274400,1223123484628870959621]
  phase_lower := by decide +kernel
  phase_upper := by decide +kernel
  accepted := by decide +kernel

def leaf0260 : Leaf 80 where
  rectangle := ⟨(13/40),(521/1600),(89/128),(357/512)⟩
  data := momentData0101
  roots := ![160061033800518932783,51725174984904183425066,18865175775880524468051,10845606847703362274400,1223123484628870959621]
  phase_lower := by decide +kernel
  phase_upper := by decide +kernel
  accepted := by decide +kernel

def leaf0261 : Leaf 80 where
  rectangle := ⟨(523/1600),(131/400),(355/512),(89/128)⟩
  data := momentData0103
  roots := ![156768041225522227850,47922598160196841851020,20074674123086068029001,11403802707035050963296,1268706207066293084804]
  phase_lower := by decide +kernel
  phase_upper := by decide +kernel
  accepted := by decide +kernel

def leaf0262 : Leaf 80 where
  rectangle := ⟨(523/1600),(131/400),(177/256),(355/512)⟩
  data := momentData0103
  roots := ![156768041225522227850,47922598160196841851020,20074674123086068029001,11403802707035050963296,1268706207066293084804]
  phase_lower := by decide +kernel
  phase_upper := by decide +kernel
  accepted := by decide +kernel

def leaf0263 : Leaf 80 where
  rectangle := ⟨(261/800),(523/1600),(355/512),(89/128)⟩
  data := momentData0103
  roots := ![156196016706743584255,47750353979137945902743,19961298793277757235370,11317100050925503267458,1256647567232439644953]
  phase_lower := by decide +kernel
  phase_upper := by decide +kernel
  accepted := by decide +kernel

def leaf0264 : Leaf 80 where
  rectangle := ⟨(261/800),(523/1600),(177/256),(355/512)⟩
  data := momentData0103
  roots := ![156196016706743584255,47750353979137945902743,19961298793277757235370,11317100050925503267458,1256647567232439644953]
  phase_lower := by decide +kernel
  phase_upper := by decide +kernel
  accepted := by decide +kernel

def leaf0265 : Leaf 80 where
  rectangle := ⟨(523/1600),(131/400),(353/512),(177/256)⟩
  data := momentData0104
  roots := ![150604324905676677881,44642018627445558464022,19083062789519847232057,11942087958777525619658,1506697782282788252177]
  phase_lower := by decide +kernel
  phase_upper := by decide +kernel
  accepted := by decide +kernel

def leaf0266 : Leaf 80 where
  rectangle := ⟨(523/1600),(131/400),(11/16),(353/512)⟩
  data := momentData0104
  roots := ![150604324905676677881,44642018627445558464022,19083062789519847232057,11942087958777525619658,1506697782282788252177]
  phase_lower := by decide +kernel
  phase_upper := by decide +kernel
  accepted := by decide +kernel

def leaf0267 : Leaf 80 where
  rectangle := ⟨(261/800),(523/1600),(353/512),(177/256)⟩
  data := momentData0104
  roots := ![149167440744518444579,44481830631249779532394,18975697880681575596489,11851277784549487501547,1492363836826879233383]
  phase_lower := by decide +kernel
  phase_upper := by decide +kernel
  accepted := by decide +kernel

def leaf0268 : Leaf 80 where
  rectangle := ⟨(261/800),(523/1600),(11/16),(353/512)⟩
  data := momentData0104
  roots := ![149167440744518444579,44481830631249779532394,18975697880681575596489,11851277784549487501547,1492363836826879233383]
  phase_lower := by decide +kernel
  phase_upper := by decide +kernel
  accepted := by decide +kernel

def leaf0269 : Leaf 80 where
  rectangle := ⟨(521/1600),(261/800),(355/512),(89/128)⟩
  data := momentData0102
  roots := ![148013700289422088826,44479543333201110347928,18889690174644252282577,11751647668040235441585,1472224046320835951476]
  phase_lower := by decide +kernel
  phase_upper := by decide +kernel
  accepted := by decide +kernel

def leaf0270 : Leaf 80 where
  rectangle := ⟨(521/1600),(261/800),(177/256),(355/512)⟩
  data := momentData0102
  roots := ![148013700289422088826,44479543333201110347928,18889690174644252282577,11751647668040235441585,1472224046320835951476]
  phase_lower := by decide +kernel
  phase_upper := by decide +kernel
  accepted := by decide +kernel

def leaf0271 : Leaf 80 where
  rectangle := ⟨(13/40),(521/1600),(355/512),(89/128)⟩
  data := momentData0101
  roots := ![160061033800518932783,51725174984904183425066,18865175775880524468051,10845606847703362274400,1223123484628870959621]
  phase_lower := by decide +kernel
  phase_upper := by decide +kernel
  accepted := by decide +kernel

def leaf0272 : Leaf 80 where
  rectangle := ⟨(13/40),(521/1600),(177/256),(355/512)⟩
  data := momentData0105
  roots := ![103655151402377226316,47447551041527942934195,19743829753986920243538,11142738908138615466940,1230989301411490961408]
  phase_lower := by decide +kernel
  phase_upper := by decide +kernel
  accepted := by decide +kernel

def leaf0273 : Leaf 80 where
  rectangle := ⟨(521/1600),(261/800),(353/512),(177/256)⟩
  data := momentData0106
  roots := ![148446541241796772407,44403341182912402132064,18885434839217517385339,11755428476380020848680,1474359123279575001543]
  phase_lower := by decide +kernel
  phase_upper := by decide +kernel
  accepted := by decide +kernel

def leaf0274 : Leaf 80 where
  rectangle := ⟨(521/1600),(261/800),(11/16),(353/512)⟩
  data := momentData0106
  roots := ![148446541241796772407,44403341182912402132064,18885434839217517385339,11755428476380020848680,1474359123279575001543]
  phase_lower := by decide +kernel
  phase_upper := by decide +kernel
  accepted := by decide +kernel

def leaf0275 : Leaf 80 where
  rectangle := ⟨(13/40),(521/1600),(353/512),(177/256)⟩
  data := momentData0106
  roots := ![148830087741789627203,44243262259341221249643,18778748748282764445208,11665694195657873847528,1460279599080854560737]
  phase_lower := by decide +kernel
  phase_upper := by decide +kernel
  accepted := by decide +kernel

def leaf0276 : Leaf 80 where
  rectangle := ⟨(13/40),(521/1600),(11/16),(353/512)⟩
  data := momentData0106
  roots := ![148830087741789627203,44243262259341221249643,18778748748282764445208,11665694195657873847528,1460279599080854560737]
  phase_lower := by decide +kernel
  phase_upper := by decide +kernel
  accepted := by decide +kernel

def leaf0277 : Leaf 80 where
  rectangle := ⟨(259/800),(13/40),(183/256),(23/32)⟩
  data := momentData0108
  roots := ![370601155683554214370,71770117437385490368018,20242697332058087421647,8152739233096815289384,1072318362838865385009]
  phase_lower := by decide +kernel
  phase_upper := by decide +kernel
  accepted := by decide +kernel

def leaf0278 : Leaf 80 where
  rectangle := ⟨(519/1600),(13/40),(91/128),(183/256)⟩
  data := momentData0109
  roots := ![181973858441163339670,68553261028785808116070,20160700669302760584193,8554940351285682174547,870677588040754092169]
  phase_lower := by decide +kernel
  phase_upper := by decide +kernel
  accepted := by decide +kernel

def leaf0279 : Leaf 80 where
  rectangle := ⟨(259/800),(519/1600),(91/128),(183/256)⟩
  data := momentData0109
  roots := ![182378697124285512231,68301428536347255059568,20045374369311552548537,8489318953825747102874,862296800224788442066]
  phase_lower := by decide +kernel
  phase_upper := by decide +kernel
  accepted := by decide +kernel

def leaf0280 : Leaf 80 where
  rectangle := ⟨(129/400),(259/800),(183/256),(23/32)⟩
  data := momentData0108
  roots := ![369785459694007584226,71242236237639773904202,20011508460739689535247,8027981186363956231038,1051769606900869042178]
  phase_lower := by decide +kernel
  phase_upper := by decide +kernel
  accepted := by decide +kernel

def leaf0281 : Leaf 80 where
  rectangle := ⟨(517/1600),(259/800),(91/128),(183/256)⟩
  data := momentData0110
  roots := ![180132887017583062554,68131054172052690439376,19934702105356938460058,8419800649080520233963,852608536707504496633]
  phase_lower := by decide +kernel
  phase_upper := by decide +kernel
  accepted := by decide +kernel

def leaf0282 : Leaf 80 where
  rectangle := ⟨(129/400),(517/1600),(365/512),(183/256)⟩
  data := momentData0110
  roots := ![181224015440106547790,67879661558514947747070,19820216172959152818918,8354966961269896974148,844370929344181441211]
  phase_lower := by decide +kernel
  phase_upper := by decide +kernel
  accepted := by decide +kernel

def leaf0283 : Leaf 80 where
  rectangle := ⟨(129/400),(517/1600),(91/128),(365/512)⟩
  data := momentData0110
  roots := ![181224015440106547790,67879661558514947747070,19820216172959152818918,8354966961269896974148,844370929344181441211]
  phase_lower := by decide +kernel
  phase_upper := by decide +kernel
  accepted := by decide +kernel

def leaf0284 : Leaf 80 where
  rectangle := ⟨(519/1600),(13/40),(363/512),(91/128)⟩
  data := momentData0112
  roots := ![176929328608181597791,64394439851668395329429,19971115817213335166213,9078277224766802145952,779407417725507788337]
  phase_lower := by decide +kernel
  phase_upper := by decide +kernel
  accepted := by decide +kernel

def leaf0285 : Leaf 80 where
  rectangle := ⟨(519/1600),(13/40),(181/256),(363/512)⟩
  data := momentData0112
  roots := ![176929328608181597791,64394439851668395329429,19971115817213335166213,9078277224766802145952,779407417725507788337]
  phase_lower := by decide +kernel
  phase_upper := by decide +kernel
  accepted := by decide +kernel

def leaf0286 : Leaf 80 where
  rectangle := ⟨(259/800),(519/1600),(363/512),(91/128)⟩
  data := momentData0109
  roots := ![182378697124285512231,68301428536347255059568,20045374369311552548537,8489318953825747102874,862296800224788442066]
  phase_lower := by decide +kernel
  phase_upper := by decide +kernel
  accepted := by decide +kernel

def leaf0287 : Leaf 80 where
  rectangle := ⟨(259/800),(519/1600),(181/256),(363/512)⟩
  data := momentData0109
  roots := ![182378697124285512231,68301428536347255059568,20045374369311552548537,8489318953825747102874,862296800224788442066]
  phase_lower := by decide +kernel
  phase_upper := by decide +kernel
  accepted := by decide +kernel

def leaf0288 : Leaf 80 where
  rectangle := ⟨(519/1600),(13/40),(361/512),(181/256)⟩
  data := momentData0113
  roots := ![176037101021570582130,63312859344023101299958,19658859292833713898847,9251319189824209554736,844382485193935327154]
  phase_lower := by decide +kernel
  phase_upper := by decide +kernel
  accepted := by decide +kernel

def leaf0289 : Leaf 80 where
  rectangle := ⟨(519/1600),(13/40),(45/64),(361/512)⟩
  data := momentData0113
  roots := ![176037101021570582130,63312859344023101299958,19658859292833713898847,9251319189824209554736,844382485193935327154]
  phase_lower := by decide +kernel
  phase_upper := by decide +kernel
  accepted := by decide +kernel

def leaf0290 : Leaf 80 where
  rectangle := ⟨(259/800),(519/1600),(361/512),(181/256)⟩
  data := momentData0113
  roots := ![174649757712549533634,63080676222576435745031,19546556938761363615500,9180385269994189442968,836262633986799715656]
  phase_lower := by decide +kernel
  phase_upper := by decide +kernel
  accepted := by decide +kernel

def leaf0291 : Leaf 80 where
  rectangle := ⟨(259/800),(519/1600),(45/64),(361/512)⟩
  data := momentData0113
  roots := ![174649757712549533634,63080676222576435745031,19546556938761363615500,9180385269994189442968,836262633986799715656]
  phase_lower := by decide +kernel
  phase_upper := by decide +kernel
  accepted := by decide +kernel

def leaf0292 : Leaf 80 where
  rectangle := ⟨(517/1600),(259/800),(363/512),(91/128)⟩
  data := momentData0110
  roots := ![180132887017583062554,68131054172052690439376,19934702105356938460058,8419800649080520233963,852608536707504496633]
  phase_lower := by decide +kernel
  phase_upper := by decide +kernel
  accepted := by decide +kernel

def leaf0293 : Leaf 80 where
  rectangle := ⟨(517/1600),(259/800),(181/256),(363/512)⟩
  data := momentData0110
  roots := ![180132887017583062554,68131054172052690439376,19934702105356938460058,8419800649080520233963,852608536707504496633]
  phase_lower := by decide +kernel
  phase_upper := by decide +kernel
  accepted := by decide +kernel

def leaf0294 : Leaf 80 where
  rectangle := ⟨(129/400),(517/1600),(363/512),(91/128)⟩
  data := momentData0110
  roots := ![181224015440106547790,67879661558514947747070,19820216172959152818918,8354966961269896974148,844370929344181441211]
  phase_lower := by decide +kernel
  phase_upper := by decide +kernel
  accepted := by decide +kernel

def leaf0295 : Leaf 80 where
  rectangle := ⟨(129/400),(517/1600),(181/256),(363/512)⟩
  data := momentData0110
  roots := ![181224015440106547790,67879661558514947747070,19820216172959152818918,8354966961269896974148,844370929344181441211]
  phase_lower := by decide +kernel
  phase_upper := by decide +kernel
  accepted := by decide +kernel

def leaf0296 : Leaf 80 where
  rectangle := ⟨(517/1600),(259/800),(361/512),(181/256)⟩
  data := momentData0111
  roots := ![174493682837104054676,63015500403160946889668,19428581338212446571284,9100117202294294760444,825898469547578116796]
  phase_lower := by decide +kernel
  phase_upper := by decide +kernel
  accepted := by decide +kernel

def leaf0297 : Leaf 80 where
  rectangle := ⟨(517/1600),(259/800),(45/64),(361/512)⟩
  data := momentData0111
  roots := ![174493682837104054676,63015500403160946889668,19428581338212446571284,9100117202294294760444,825898469547578116796]
  phase_lower := by decide +kernel
  phase_upper := by decide +kernel
  accepted := by decide +kernel

def leaf0298 : Leaf 80 where
  rectangle := ⟨(129/400),(517/1600),(361/512),(181/256)⟩
  data := momentData0114
  roots := ![173738916878387229744,62678011228810586302774,19318285882150222967817,9040016258499784416661,819838092809067346411]
  phase_lower := by decide +kernel
  phase_upper := by decide +kernel
  accepted := by decide +kernel

def leaf0299 : Leaf 80 where
  rectangle := ⟨(129/400),(517/1600),(45/64),(361/512)⟩
  data := momentData0114
  roots := ![173738916878387229744,62678011228810586302774,19318285882150222967817,9040016258499784416661,819838092809067346411]
  phase_lower := by decide +kernel
  phase_upper := by decide +kernel
  accepted := by decide +kernel

def leaf0300 : Leaf 80 where
  rectangle := ⟨(257/800),(129/400),(183/256),(23/32)⟩
  data := momentData0116
  roots := ![250293561274275215457,73276925716027675540718,21111234862518364954905,7374799511132554310919,919497681888061764735]
  phase_lower := by decide +kernel
  phase_upper := by decide +kernel
  accepted := by decide +kernel

def leaf0301 : Leaf 80 where
  rectangle := ⟨(103/320),(129/400),(365/512),(183/256)⟩
  data := momentData0117
  roots := ![186458012237344355389,73109581103901753863634,21142521466031437719435,7376734082713954387635,910181238273457753892]
  phase_lower := by decide +kernel
  phase_upper := by decide +kernel
  accepted := by decide +kernel

def leaf0302 : Leaf 80 where
  rectangle := ⟨(103/320),(129/400),(91/128),(365/512)⟩
  data := momentData0117
  roots := ![186458012237344355389,73109581103901753863634,21142521466031437719435,7376734082713954387635,910181238273457753892]
  phase_lower := by decide +kernel
  phase_upper := by decide +kernel
  accepted := by decide +kernel

def leaf0303 : Leaf 80 where
  rectangle := ⟨(257/800),(103/320),(365/512),(183/256)⟩
  data := momentData0117
  roots := ![187665162196757552161,72838449945881534363314,21020419618191486830243,7319680437319726877587,901356030460759561785]
  phase_lower := by decide +kernel
  phase_upper := by decide +kernel
  accepted := by decide +kernel

def leaf0304 : Leaf 80 where
  rectangle := ⟨(257/800),(103/320),(91/128),(365/512)⟩
  data := momentData0117
  roots := ![187665162196757552161,72838449945881534363314,21020419618191486830243,7319680437319726877587,901356030460759561785]
  phase_lower := by decide +kernel
  phase_upper := by decide +kernel
  accepted := by decide +kernel

def leaf0305 : Leaf 80 where
  rectangle := ⟨(8/25),(257/800),(183/256),(23/32)⟩
  data := momentData0118
  roots := ![257431964448384147402,77690976049233688126464,22554989902620041732080,6352656265839186657070,1114944170405475331785]
  phase_lower := by decide +kernel
  phase_upper := by decide +kernel
  accepted := by decide +kernel

def leaf0306 : Leaf 80 where
  rectangle := ⟨(513/1600),(257/800),(365/512),(183/256)⟩
  data := momentData0119
  roots := ![185306012250782988742,72641831642977257642386,20901531378109231829914,7259128423456202372476,892468902359854113697]
  phase_lower := by decide +kernel
  phase_upper := by decide +kernel
  accepted := by decide +kernel

def leaf0307 : Leaf 80 where
  rectangle := ⟨(513/1600),(257/800),(91/128),(365/512)⟩
  data := momentData0119
  roots := ![185306012250782988742,72641831642977257642386,20901531378109231829914,7259128423456202372476,892468902359854113697]
  phase_lower := by decide +kernel
  phase_upper := by decide +kernel
  accepted := by decide +kernel

def leaf0308 : Leaf 80 where
  rectangle := ⟨(8/25),(513/1600),(365/512),(183/256)⟩
  data := momentData0119
  roots := ![185732334566320528045,72371239615171108103259,20780341563856552567751,7202766943336044179081,883782783470985006498]
  phase_lower := by decide +kernel
  phase_upper := by decide +kernel
  accepted := by decide +kernel

def leaf0309 : Leaf 80 where
  rectangle := ⟨(8/25),(513/1600),(91/128),(365/512)⟩
  data := momentData0119
  roots := ![185732334566320528045,72371239615171108103259,20780341563856552567751,7202766943336044179081,883782783470985006498]
  phase_lower := by decide +kernel
  phase_upper := by decide +kernel
  accepted := by decide +kernel

def leaf0310 : Leaf 80 where
  rectangle := ⟨(103/320),(129/400),(363/512),(91/128)⟩
  data := momentData0121
  roots := ![179058684771185703643,67541038225034887185616,19745731551313673099181,8289091007435265726049,828667136076918363241]
  phase_lower := by decide +kernel
  phase_upper := by decide +kernel
  accepted := by decide +kernel

def leaf0311 : Leaf 80 where
  rectangle := ⟨(103/320),(129/400),(181/256),(363/512)⟩
  data := momentData0121
  roots := ![179058684771185703643,67541038225034887185616,19745731551313673099181,8289091007435265726049,828667136076918363241]
  phase_lower := by decide +kernel
  phase_upper := by decide +kernel
  accepted := by decide +kernel

def leaf0312 : Leaf 80 where
  rectangle := ⟨(257/800),(103/320),(363/512),(91/128)⟩
  data := momentData0121
  roots := ![179313564105033500386,67290786456079332167693,19631874168108969902771,8225016617818137839031,820630705761315309524]
  phase_lower := by decide +kernel
  phase_upper := by decide +kernel
  accepted := by decide +kernel

def leaf0313 : Leaf 80 where
  rectangle := ⟨(257/800),(103/320),(181/256),(363/512)⟩
  data := momentData0121
  roots := ![179313564105033500386,67290786456079332167693,19631874168108969902771,8225016617818137839031,820630705761315309524]
  phase_lower := by decide +kernel
  phase_upper := by decide +kernel
  accepted := by decide +kernel

def leaf0314 : Leaf 80 where
  rectangle := ⟨(103/320),(129/400),(361/512),(181/256)⟩
  data := momentData0122
  roots := ![173076863353304205395,62519745951258104824031,19205334928086921600041,8961309175187781677279,807240332520786483924]
  phase_lower := by decide +kernel
  phase_upper := by decide +kernel
  accepted := by decide +kernel

def leaf0315 : Leaf 80 where
  rectangle := ⟨(103/320),(129/400),(45/64),(361/512)⟩
  data := momentData0122
  roots := ![173076863353304205395,62519745951258104824031,19205334928086921600041,8961309175187781677279,807240332520786483924]
  phase_lower := by decide +kernel
  phase_upper := by decide +kernel
  accepted := by decide +kernel

def leaf0316 : Leaf 80 where
  rectangle := ⟨(257/800),(103/320),(361/512),(181/256)⟩
  data := momentData0122
  roots := ![172196448296658951317,62288411304922155551519,19094748400952605948562,8892066559298510370546,799418892937616341011]
  phase_lower := by decide +kernel
  phase_upper := by decide +kernel
  accepted := by decide +kernel

def leaf0317 : Leaf 80 where
  rectangle := ⟨(257/800),(103/320),(45/64),(361/512)⟩
  data := momentData0123
  roots := ![115141474558158838230,62236201994715706101492,19095403292421540111160,8896662662224459916778,800225145581227053539]
  phase_lower := by decide +kernel
  phase_upper := by decide +kernel
  accepted := by decide +kernel

def leaf0318 : Leaf 80 where
  rectangle := ⟨(513/1600),(257/800),(363/512),(91/128)⟩
  data := momentData0124
  roots := ![177376937418259208740,67119418920013124760648,19522517387498348519686,8157246888137800178458,811356066005358418542]
  phase_lower := by decide +kernel
  phase_upper := by decide +kernel
  accepted := by decide +kernel

def leaf0319 : Leaf 80 where
  rectangle := ⟨(513/1600),(257/800),(181/256),(363/512)⟩
  data := momentData0124
  roots := ![177376937418259208740,67119418920013124760648,19522517387498348519686,8157246888137800178458,811356066005358418542]
  phase_lower := by decide +kernel
  phase_upper := by decide +kernel
  accepted := by decide +kernel

end Erdos513.Certificates.ArithmeticA2Data
