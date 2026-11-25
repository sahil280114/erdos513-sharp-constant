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

def leaf1024 : Leaf 80 where
  rectangle := ⟨(253/800),(507/1600),(2119/3200),(531/800)⟩
  data := momentData0005
  roots := ![262625277121028995479,835131880614983967,631321593068770488240,22382808407645736887,12091141937312570549]
  phase_lower := by decide +kernel
  phase_upper := by decide +kernel
  accepted := by decide +kernel

def leaf1025 : Leaf 80 where
  rectangle := ⟨(253/800),(507/1600),(1057/1600),(2119/3200)⟩
  data := momentData0005
  roots := ![291736207270252032909,775803012885054639,631343470430938452589,22382808407645736887,12091141937312570549]
  phase_lower := by decide +kernel
  phase_upper := by decide +kernel
  accepted := by decide +kernel

def leaf1026 : Leaf 80 where
  rectangle := ⟨(507/1600),(127/400),(2109/3200),(1057/1600)⟩
  data := momentData0005
  roots := ![335067808561016273507,668293584670844748,631424253391011854385,22382748855195621704,12091142334440433794]
  phase_lower := by decide +kernel
  phase_upper := by decide +kernel
  accepted := by decide +kernel

def leaf1027 : Leaf 80 where
  rectangle := ⟨(507/1600),(127/400),(263/400),(2109/3200)⟩
  data := momentData0005
  roots := ![365610105743846306929,587997028491605243,631444906746753907680,22382748855195621704,12091142334440433794]
  phase_lower := by decide +kernel
  phase_upper := by decide +kernel
  accepted := by decide +kernel

def leaf1028 : Leaf 80 where
  rectangle := ⟨(253/800),(507/1600),(2109/3200),(1057/1600)⟩
  data := momentData0005
  roots := ![321382965347293797526,716356850491103619,631364736804183763617,22382808407645736887,12091141937312570549]
  phase_lower := by decide +kernel
  phase_upper := by decide +kernel
  accepted := by decide +kernel

def leaf1029 : Leaf 80 where
  rectangle := ⟨(253/800),(507/1600),(263/400),(2109/3200)⟩
  data := momentData0005
  roots := ![351567139671712213892,656795749764883326,631385382926092509459,22382808407645736887,12091141937312570549]
  phase_lower := by decide +kernel
  phase_upper := by decide +kernel
  accepted := by decide +kernel

def leaf1030 : Leaf 80 where
  rectangle := ⟨(101/320),(253/800),(2119/3200),(531/800)⟩
  data := momentData0005
  roots := ![249681309598022430627,841772108034292854,631262446177033045421,22382867491317952947,12091141544081937122]
  phase_lower := by decide +kernel
  phase_upper := by decide +kernel
  accepted := by decide +kernel

def leaf1031 : Leaf 80 where
  rectangle := ⟨(101/320),(253/800),(1057/1600),(2119/3200)⟩
  data := momentData0005
  roots := ![278435346498027663562,803041789578152956,631284316314766630155,22382867491317952947,12091141544081937122]
  phase_lower := by decide +kernel
  phase_upper := by decide +kernel
  accepted := by decide +kernel

def leaf1032 : Leaf 80 where
  rectangle := ⟨(63/200),(101/320),(2119/3200),(531/800)⟩
  data := momentData0005
  roots := ![236762754850650336384,848398615796060290,631203653007140673716,22382926108980565841,12091141154717738689]
  phase_lower := by decide +kernel
  phase_upper := by decide +kernel
  accepted := by decide +kernel

def leaf1033 : Leaf 80 where
  rectangle := ⟨(63/200),(101/320),(1057/1600),(2119/3200)⟩
  data := momentData0005
  roots := ![265160603708424467626,830185618946626569,631225515962579627617,22382926108980565841,12091141154717738689]
  phase_lower := by decide +kernel
  phase_upper := by decide +kernel
  accepted := by decide +kernel

def leaf1034 : Leaf 80 where
  rectangle := ⟨(101/320),(253/800),(2109/3200),(1057/1600)⟩
  data := momentData0005
  roots := ![307724945850847662732,764222238909394077,631305575479147996454,22382867491317952947,12091141544081937122]
  phase_lower := by decide +kernel
  phase_upper := by decide +kernel
  accepted := by decide +kernel

def leaf1035 : Leaf 80 where
  rectangle := ⟨(101/320),(253/800),(263/400),(2109/3200)⟩
  data := momentData0005
  roots := ![337551703564197497286,725314940149029298,631326214409358337540,22382867491317952947,12091141544081937122]
  phase_lower := by decide +kernel
  phase_upper := by decide +kernel
  accepted := by decide +kernel

def leaf1036 : Leaf 80 where
  rectangle := ⟨(63/200),(101/320),(2109/3200),(1057/1600)⟩
  data := momentData0005
  roots := ![294093750071677869123,811911342053451775,631246767960157892621,22382926108980565841,12091141154717738689]
  phase_lower := by decide +kernel
  phase_upper := by decide +kernel
  accepted := by decide +kernel

def leaf1037 : Leaf 80 where
  rectangle := ⟨(63/200),(101/320),(263/400),(2109/3200)⟩
  data := momentData0005
  roots := ![323563797421302157108,793576400468069691,631267399740642554957,22382926108980565841,12091141154717738689]
  phase_lower := by decide +kernel
  phase_upper := by decide +kernel
  accepted := by decide +kernel

def leaf1038 : Leaf 80 where
  rectangle := ⟨(511/1600),(8/25),(1047/1600),(263/400)⟩
  data := momentData0005
  roots := ![543748580443369765610,176462688731344805,638610964028072123196,22382505901870149701,12091143962542580753]
  phase_lower := by decide +kernel
  phase_upper := by decide +kernel
  accepted := by decide +kernel

def leaf1039 : Leaf 80 where
  rectangle := ⟨(51/160),(511/1600),(2099/3200),(263/400)⟩
  data := momentData0005
  roots := ![440065087349464171683,236704701791983014,631645670403125846316,22382567357332135536,12091143549516000450]
  phase_lower := by decide +kernel
  phase_upper := by decide +kernel
  accepted := by decide +kernel

def leaf1040 : Leaf 80 where
  rectangle := ⟨(51/160),(511/1600),(1047/1600),(2099/3200)⟩
  data := momentData0005
  roots := ![472767528196503192735,93278560648857254,631665077417721327510,22382567357332135536,12091143549516000450]
  phase_lower := by decide +kernel
  phase_upper := by decide +kernel
  accepted := by decide +kernel

def leaf1041 : Leaf 80 where
  rectangle := ⟨(511/1600),(8/25),(2089/3200),(1047/1600)⟩
  data := momentData0005
  roots := ![521250447085846919581,-18912824130832680,631744818294866245648,22382505901870149701,12091143962542580753]
  phase_lower := by decide +kernel
  phase_upper := by decide +kernel
  accepted := by decide +kernel

def leaf1042 : Leaf 80 where
  rectangle := ⟨(511/1600),(8/25),(521/800),(2089/3200)⟩
  data := momentData0005
  roots := ![555402441814580150920,-35907217051303740,631762927737874901236,22382505901870149701,12091143962542580753]
  phase_lower := by decide +kernel
  phase_upper := by decide +kernel
  accepted := by decide +kernel

def leaf1043 : Leaf 80 where
  rectangle := ⟨(51/160),(511/1600),(2089/3200),(1047/1600)⟩
  data := momentData0005
  roots := ![506013032450593470912,-5186341841311954,631683836539302179180,22382567357332135536,12091143549516000450]
  phase_lower := by decide +kernel
  phase_upper := by decide +kernel
  accepted := by decide +kernel

def leaf1044 : Leaf 80 where
  rectangle := ⟨(51/160),(511/1600),(521/800),(2089/3200)⟩
  data := momentData0005
  roots := ![539803115374618700270,-20000751414990724,631701938665407429069,22382567357332135536,12091143549516000450]
  phase_lower := by decide +kernel
  phase_upper := by decide +kernel
  accepted := by decide +kernel

def leaf1045 : Leaf 80 where
  rectangle := ⟨(509/1600),(51/160),(2099/3200),(263/400)⟩
  data := momentData0005
  roots := ![425579037554018393564,327353535332525408,631585064558014305948,22382628332834311778,12091143140510978999]
  phase_lower := by decide +kernel
  phase_upper := by decide +kernel
  accepted := by decide +kernel

def leaf1046 : Leaf 80 where
  rectangle := ⟨(509/1600),(51/160),(1047/1600),(2099/3200)⟩
  data := momentData0005
  roots := ![457920740111758968723,204961327034588706,631604464251382222744,22382628332834311778,12091143140510978999]
  phase_lower := by decide +kernel
  phase_upper := by decide +kernel
  accepted := by decide +kernel

def leaf1047 : Leaf 80 where
  rectangle := ⟨(127/400),(509/1600),(2099/3200),(263/400)⟩
  data := momentData0005
  roots := ![411121224468123645915,417638891442977919,631524818448186866138,22382688831188477314,12091142735496221688]
  phase_lower := by decide +kernel
  phase_upper := by decide +kernel
  accepted := by decide +kernel

def leaf1048 : Leaf 80 where
  rectangle := ⟨(127/400),(509/1600),(1047/1600),(2099/3200)⟩
  data := momentData0005
  roots := ![443102895963867997060,316198274259384859,631544210862743858031,22382688831188477314,12091142735496221688]
  phase_lower := by decide +kernel
  phase_upper := by decide +kernel
  accepted := by decide +kernel

def leaf1049 : Leaf 80 where
  rectangle := ⟨(509/1600),(51/160),(2089/3200),(1047/1600)⟩
  data := momentData0005
  roots := ![490805269446529067509,82387228890183527,631623216074224921416,22382628332834311778,12091143140510978999]
  phase_lower := by decide +kernel
  phase_upper := by decide +kernel
  accepted := by decide +kernel

def leaf1050 : Leaf 80 where
  rectangle := ⟨(509/1600),(51/160),(521/800),(2089/3200)⟩
  data := momentData0005
  roots := ![524234148711759580260,-4157320386811200,631641310925760623807,22382628332834311778,12091143140510978999]
  phase_lower := by decide +kernel
  phase_upper := by decide +kernel
  accepted := by decide +kernel

def leaf1051 : Leaf 80 where
  rectangle := ⟨(127/400),(509/1600),(2089/3200),(1047/1600)⟩
  data := momentData0005
  roots := ![475627158073653709373,214600584750869365,631562955429147468266,22382688831188477314,12091142735496221688]
  phase_lower := by decide +kernel
  phase_upper := by decide +kernel
  accepted := by decide +kernel

def leaf1052 : Leaf 80 where
  rectangle := ⟨(127/400),(509/1600),(521/800),(2089/3200)⟩
  data := momentData0005
  roots := ![508695541826002790893,112850090521332278,631581043048285475596,22382688831188477314,12091142735496221688]
  phase_lower := by decide +kernel
  phase_upper := by decide +kernel
  accepted := by decide +kernel

def leaf1053 : Leaf 80 where
  rectangle := ⟨(511/1600),(8/25),(2079/3200),(521/800)⟩
  data := momentData0005
  roots := ![590100740626781811578,-52924033805172274,631780371106186499072,22382505901870149701,12091143962542580753]
  phase_lower := by decide +kernel
  phase_upper := by decide +kernel
  accepted := by decide +kernel

def leaf1054 : Leaf 80 where
  rectangle := ⟨(511/1600),(8/25),(1037/1600),(2079/3200)⟩
  data := momentData0005
  roots := ![625346828434730847095,-69962538450899572,631797139397211041361,22382505901870149701,12091143962542580753]
  phase_lower := by decide +kernel
  phase_upper := by decide +kernel
  accepted := by decide +kernel

def leaf1055 : Leaf 80 where
  rectangle := ⟨(51/160),(511/1600),(2079/3200),(521/800)⟩
  data := momentData0005
  roots := ![574139281157971730312,-34835199209327457,631719374742811586117,22382567357332135536,12091143549516000450]
  phase_lower := by decide +kernel
  phase_upper := by decide +kernel
  accepted := by decide +kernel

def leaf1056 : Leaf 80 where
  rectangle := ⟨(51/160),(511/1600),(1037/1600),(2079/3200)⟩
  data := momentData0005
  roots := ![609023022740812029708,-49689045771953843,631736135770634936636,22382567357332135536,12091143549516000450]
  phase_lower := by decide +kernel
  phase_upper := by decide +kernel
  accepted := by decide +kernel

def leaf1057 : Leaf 80 where
  rectangle := ⟨(511/1600),(8/25),(2069/3200),(1037/1600)⟩
  data := momentData0005
  roots := ![661142178663832321350,-87021988604203043,631813223663832667663,22382505901870149701,12091143962542580753]
  phase_lower := by decide +kernel
  phase_upper := by decide +kernel
  accepted := by decide +kernel

def leaf1058 : Leaf 80 where
  rectangle := ⟨(511/1600),(8/25),(129/200),(2069/3200)⟩
  data := momentData0005
  roots := ![697488253075086106920,-104101635443450865,631828615017576040921,22382505901870149701,12091143962542580753]
  phase_lower := by decide +kernel
  phase_upper := by decide +kernel
  accepted := by decide +kernel

def leaf1059 : Leaf 80 where
  rectangle := ⟨(51/160),(511/1600),(2069/3200),(1037/1600)⟩
  data := momentData0005
  roots := ![644455821637451242948,-64561646016847968,631752212803482039951,22382567357332135536,12091143549516000450]
  phase_lower := by decide +kernel
  phase_upper := by decide +kernel
  accepted := by decide +kernel

def leaf1060 : Leaf 80 where
  rectangle := ⟨(51/160),(511/1600),(129/200),(2069/3200)⟩
  data := momentData0005
  roots := ![680439147758874703687,-79452349228706224,631767596954607721499,22382567357332135536,12091143549516000450]
  phase_lower := by decide +kernel
  phase_upper := by decide +kernel
  accepted := by decide +kernel

def leaf1061 : Leaf 80 where
  rectangle := ⟨(509/1600),(51/160),(2079/3200),(521/800)⟩
  data := momentData0005
  roots := ![558208890048179468945,-16817925756422821,631658739754453862696,22382628332834311778,12091143140510978999]
  phase_lower := by decide +kernel
  phase_upper := by decide +kernel
  accepted := by decide +kernel

def leaf1062 : Leaf 80 where
  rectangle := ⟨(509/1600),(51/160),(1037/1600),(2079/3200)⟩
  data := momentData0005
  roots := ![592730994408134106437,-29495649675702716,631675493561125403955,22382628332834311778,12091143140510978999]
  phase_lower := by decide +kernel
  phase_upper := by decide +kernel
  accepted := by decide +kernel

def leaf1063 : Leaf 80 where
  rectangle := ⟨(127/400),(509/1600),(2079/3200),(521/800)⟩
  data := momentData0005
  roots := ![542309567297405027479,10951098285141050,631598464670302733147,22382688831188477314,12091142735496221688]
  phase_lower := by decide +kernel
  phase_upper := by decide +kernel
  accepted := by decide +kernel

def leaf1064 : Leaf 80 where
  rectangle := ⟨(127/400),(509/1600),(1037/1600),(2079/3200)⟩
  data := momentData0005
  roots := ![576470743436697077282,-9382191642615107,631615211297710718657,22382688831188477314,12091142735496221688]
  phase_lower := by decide +kernel
  phase_upper := by decide +kernel
  accepted := by decide +kernel

def leaf1065 : Leaf 80 where
  rectangle := ⟨(509/1600),(51/160),(2069/3200),(1037/1600)⟩
  data := momentData0005
  roots := ![627801951379027656139,-42189943976580350,631691563402090359805,22382628332834311778,12091143140510978999]
  phase_lower := by decide +kernel
  phase_upper := by decide +kernel
  accepted := by decide +kernel

def leaf1066 : Leaf 80 where
  rectangle := ⟨(509/1600),(51/160),(129/200),(2069/3200)⟩
  data := momentData0005
  roots := ![663423239005897303911,-54900255666615280,631706940392323791216,22382628332834311778,12091143140510978999]
  phase_lower := by decide +kernel
  phase_upper := by decide +kernel
  accepted := by decide +kernel

def leaf1067 : Leaf 80 where
  rectangle := ⟨(127/400),(509/1600),(2069/3200),(1037/1600)⟩
  data := momentData0005
  roots := ![611180567888561560921,-19906707240652931,631631273988525267514,22382688831188477314,12091142735496221688]
  phase_lower := by decide +kernel
  phase_upper := by decide +kernel
  accepted := by decide +kernel

def leaf1068 : Leaf 80 where
  rectangle := ⟨(1017/3200),(509/1600),(4133/6400),(2069/3200)⟩
  data := momentData0005
  roots := ![583227086355316906858,-90313937922982067,628144531161510428543,22382649953974440778,12091142733909469039]
  phase_lower := by decide +kernel
  phase_upper := by decide +kernel
  accepted := by decide +kernel

def leaf1069 : Leaf 80 where
  rectangle := ⟨(1017/3200),(509/1600),(129/200),(4133/6400)⟩
  data := momentData0005
  roots := ![600971301243178059502,-95643782929779685,628148267928584180407,22382649953974440778,12091142733909469039]
  phase_lower := by decide +kernel
  phase_upper := by decide +kernel
  accepted := by decide +kernel

def leaf1070 : Leaf 80 where
  rectangle := ⟨(127/400),(1017/3200),(4133/6400),(2069/3200)⟩
  data := momentData0005
  roots := ![574870929895327751045,-77890914429187112,628114705776203298323,22382680177770170087,12091142532896352360]
  phase_lower := by decide +kernel
  phase_upper := by decide +kernel
  accepted := by decide +kernel

def leaf1071 : Leaf 80 where
  rectangle := ⟨(127/400),(1017/3200),(129/200),(4133/6400)⟩
  data := momentData0005
  roots := ![592524966137663334343,-82678288031591104,628118441656267291986,22382680177770170087,12091142532896352360]
  phase_lower := by decide +kernel
  phase_upper := by decide +kernel
  accepted := by decide +kernel

def leaf1072 : Leaf 80 where
  rectangle := ⟨(507/1600),(127/400),(2099/3200),(263/400)⟩
  data := momentData0005
  roots := ![396691648091779928733,507561499926317852,631464930607013228413,22382748855195621704,12091142334440433794]
  phase_lower := by decide +kernel
  phase_upper := by decide +kernel
  accepted := by decide +kernel

def leaf1073 : Leaf 80 where
  rectangle := ⟨(507/1600),(127/400),(1047/1600),(2099/3200)⟩
  data := momentData0005
  roots := ![428313995752830277744,426990293614545377,631484315785013485407,22382748855195621704,12091142334440433794]
  phase_lower := by decide +kernel
  phase_upper := by decide +kernel
  accepted := by decide +kernel

def leaf1074 : Leaf 80 where
  rectangle := ⟨(253/800),(507/1600),(2099/3200),(263/400)⟩
  data := momentData0005
  roots := ![382290308424987242023,597122090585522512,631405399571388793976,22382808407645736887,12091141937312570549]
  phase_lower := by decide +kernel
  phase_upper := by decide +kernel
  accepted := by decide +kernel

def leaf1075 : Leaf 80 where
  rectangle := ⟨(253/800),(507/1600),(1047/1600),(2099/3200)⟩
  data := momentData0005
  roots := ![413554039478645810777,537338276391369924,631424777554924343602,22382808407645736887,12091141937312570549]
  phase_lower := by decide +kernel
  phase_upper := by decide +kernel
  accepted := by decide +kernel

def leaf1076 : Leaf 80 where
  rectangle := ⟨(507/1600),(127/400),(2089/3200),(1047/1600)⟩
  data := momentData0005
  roots := ![460478698331967396505,346286735527468096,631503053137114969614,22382748855195621704,12091142334440433794]
  phase_lower := by decide +kernel
  phase_upper := by decide +kernel
  accepted := by decide +kernel

def leaf1077 : Leaf 80 where
  rectangle := ⟨(507/1600),(127/400),(521/800),(2089/3200)⟩
  data := momentData0005
  roots := ![493187294717348332167,265454182968775961,631521133565865415753,22382748855195621704,12091142334440433794]
  phase_lower := by decide +kernel
  phase_upper := by decide +kernel
  accepted := by decide +kernel

def leaf1078 : Leaf 80 where
  rectangle := ⟨(253/800),(507/1600),(2089/3200),(1047/1600)⟩
  data := momentData0005
  roots := ![445359890221470128906,477446734189422928,631443507734698849323,22382808407645736887,12091141937312570549]
  phase_lower := by decide +kernel
  phase_upper := by decide +kernel
  accepted := by decide +kernel

def leaf1079 : Leaf 80 where
  rectangle := ⟨(253/800),(507/1600),(521/800),(2089/3200)⟩
  data := momentData0005
  roots := ![477709407385796204084,417449914562309717,631461581014910437070,22382808407645736887,12091141937312570549]
  phase_lower := by decide +kernel
  phase_upper := by decide +kernel
  accepted := by decide +kernel

def leaf1080 : Leaf 80 where
  rectangle := ⟨(101/320),(253/800),(2099/3200),(263/400)⟩
  data := momentData0005
  roots := ![367917205467745585780,686321393223569197,631346223881728809213,22382867491317952947,12091141544081937122]
  phase_lower := by decide +kernel
  phase_upper := by decide +kernel
  accepted := by decide +kernel

def leaf1081 : Leaf 80 where
  rectangle := ⟨(101/320),(253/800),(1047/1600),(2099/3200)⟩
  data := momentData0005
  roots := ![398823027141314596158,647243113881158159,631365594712729803858,22382867491317952947,12091141544081937122]
  phase_lower := by decide +kernel
  phase_upper := by decide +kernel
  accepted := by decide +kernel

def leaf1082 : Leaf 80 where
  rectangle := ⟨(63/200),(101/320),(2099/3200),(263/400)⟩
  data := momentData0005
  roots := ![353572339220054960007,775181417636138061,631287402081962537314,22382926108980565841,12091141154717738689]
  phase_lower := by decide +kernel
  phase_upper := by decide +kernel
  accepted := by decide +kernel

def leaf1083 : Leaf 80 where
  rectangle := ⟨(1009/3200),(101/320),(1047/1600),(2099/3200)⟩
  data := momentData0005
  roots := ![366243198268648888244,201167955167289701,631306637106546522553,22382888440613987169,12091141153192426263]
  phase_lower := by decide +kernel
  phase_upper := by decide +kernel
  accepted := by decide +kernel

def leaf1084 : Leaf 80 where
  rectangle := ⟨(63/200),(1009/3200),(1047/1600),(2099/3200)⟩
  data := momentData0005
  roots := ![358920745125019601820,256856172575613137,631277355310039873684,22382917724654939232,12091140959958271819]
  phase_lower := by decide +kernel
  phase_upper := by decide +kernel
  accepted := by decide +kernel

def leaf1085 : Leaf 80 where
  rectangle := ⟨(101/320),(253/800),(2089/3200),(1047/1600)⟩
  data := momentData0005
  roots := ![430270733742161906572,608081633706177064,631384317761990951363,22382867491317952947,12091141544081937122]
  phase_lower := by decide +kernel
  phase_upper := by decide +kernel
  accepted := by decide +kernel

def leaf1086 : Leaf 80 where
  rectangle := ⟨(1011/3200),(253/800),(521/800),(2089/3200)⟩
  data := momentData0005
  roots := ![444502228114701346549,8952993693894637,631402224045879051615,22382829523417836798,12091141542541427113]
  phase_lower := by decide +kernel
  phase_upper := by decide +kernel
  accepted := by decide +kernel

def leaf1087 : Leaf 80 where
  rectangle := ⟨(101/320),(1011/3200),(4173/6400),(2089/3200)⟩
  data := momentData0005
  roots := ![392931139854844893491,82845346681696495,627904653591184100194,22382859040316699451,12091141347385528243]
  phase_lower := by decide +kernel
  phase_upper := by decide +kernel
  accepted := by decide +kernel

end Erdos513.Certificates.ArithmeticA8Data
