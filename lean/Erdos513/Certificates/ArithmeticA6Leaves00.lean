import Erdos513.Certificates.ArithmeticA6Moments00

/- Original A6 rows, Howe--Huffman--Kohlmeyer--Kruer, Hexagon 2611.00583v1.
AI-assisted certificate generation. Every proof field is kernel checked;
the external arithmetic only proposes witnesses. -/
set_option maxHeartbeats 0
set_option maxRecDepth 300000
set_option Elab.async false

namespace Erdos513.Certificates.ArithmeticA6Data
open ArithmeticA6Certificate ArithmeticRows EndpointInterval
open ArithmeticGroupedMoments

def leaf0000 : Leaf 80 where
  rectangle := ⟨(33/200),(17/100),(37/50),(19/25)⟩
  data := momentData0002
  roots := ![20050007145829248695880,414382021572405955542,275029987328265447346,472405094598509413977,15178115074024537421]
  phase_lower := by decide +kernel
  phase_upper := by decide +kernel
  accepted := by decide +kernel

def leaf0001 : Leaf 80 where
  rectangle := ⟨(33/200),(17/100),(18/25),(37/50)⟩
  data := momentData0002
  roots := ![4055158441299833097051,1944458967227738808017,854012365040070982393,472405094598509413977,15178115074024537421]
  phase_lower := by decide +kernel
  phase_upper := by decide +kernel
  accepted := by decide +kernel

def leaf0002 : Leaf 80 where
  rectangle := ⟨(4/25),(33/200),(37/50),(19/25)⟩
  data := momentData0002
  roots := ![19547055494455015966817,406978461560318231794,275053842047497255205,472405227698813476599,15178115130125780991]
  phase_lower := by decide +kernel
  phase_upper := by decide +kernel
  accepted := by decide +kernel

def leaf0003 : Leaf 80 where
  rectangle := ⟨(4/25),(33/200),(18/25),(37/50)⟩
  data := momentData0002
  roots := ![3548167579405531776786,1935966542890244841047,854048767311531917769,472405227698813476599,15178115130125780991]
  phase_lower := by decide +kernel
  phase_upper := by decide +kernel
  accepted := by decide +kernel

def leaf0004 : Leaf 80 where
  rectangle := ⟨(33/200),(17/100),(7/10),(71/100)⟩
  data := momentData0001
  roots := ![-3150707856383052421031,2943472266662552110383,333882633285417307517,165997242385623009911,5097593032376524439]
  phase_lower := by decide +kernel
  phase_upper := by decide +kernel
  accepted := by decide +kernel

def leaf0005 : Leaf 80 where
  rectangle := ⟨(33/200),(17/100),(71/100),(18/25)⟩
  data := momentData0001
  roots := ![2642001322754611395849,1663887136237107770310,201283126915297576912,165997242385623009911,5097593032376524439]
  phase_lower := by decide +kernel
  phase_upper := by decide +kernel
  accepted := by decide +kernel

def leaf0006 : Leaf 80 where
  rectangle := ⟨(67/400),(17/100),(69/100),(7/10)⟩
  data := momentData0003
  roots := ![11339171040288963790416,388664343026089109786,103115905002351668660,250645686682973677008,7962866342622177976]
  phase_lower := by decide +kernel
  phase_upper := by decide +kernel
  accepted := by decide +kernel

def leaf0007 : Leaf 80 where
  rectangle := ⟨(67/400),(17/100),(17/25),(69/100)⟩
  data := momentData0003
  roots := ![2199824944225738820321,1552599268035035836123,288680466729048231976,250645686682973677008,7962866342622177976]
  phase_lower := by decide +kernel
  phase_upper := by decide +kernel
  accepted := by decide +kernel

def leaf0008 : Leaf 80 where
  rectangle := ⟨(33/200),(67/400),(69/100),(7/10)⟩
  data := momentData0003
  roots := ![11068288126347023542851,381115444286984825117,103169492310291262602,250645626678885910977,7962866277014116045]
  phase_lower := by decide +kernel
  phase_upper := by decide +kernel
  accepted := by decide +kernel

def leaf0009 : Leaf 80 where
  rectangle := ⟨(33/200),(67/400),(17/25),(69/100)⟩
  data := momentData0003
  roots := ![1931342491896905292016,1544918243641168928266,288735668982426656973,250645626678885910977,7962866277014116045]
  phase_lower := by decide +kernel
  phase_upper := by decide +kernel
  accepted := by decide +kernel

def leaf0010 : Leaf 80 where
  rectangle := ⟨(4/25),(33/200),(7/10),(18/25)⟩
  data := momentData0001
  roots := ![4131282118691718181589,3340559840234930495592,408310848668798861802,165997163093559315956,5097592918872496125]
  phase_lower := by decide +kernel
  phase_upper := by decide +kernel
  accepted := by decide +kernel

def leaf0011 : Leaf 80 where
  rectangle := ⟨(4/25),(33/200),(17/25),(7/10)⟩
  data := momentData0003
  roots := ![12833039497819129573862,1929948052912799627991,393599768366091188582,250645589340501820741,7962866216123645888]
  phase_lower := by decide +kernel
  phase_upper := by decide +kernel
  accepted := by decide +kernel

def leaf0012 : Leaf 80 where
  rectangle := ⟨(31/200),(4/25),(37/50),(19/25)⟩
  data := momentData0002
  roots := ![19059084005810959179519,400002630929015661293,275075411075560339446,472405345052533638326,15178115178076992280]
  phase_lower := by decide +kernel
  phase_upper := by decide +kernel
  accepted := by decide +kernel

def leaf0013 : Leaf 80 where
  rectangle := ⟨(31/200),(4/25),(18/25),(37/50)⟩
  data := momentData0002
  roots := ![3056274698006799793912,1927966506615176271203,854081784559730352196,472405345052533638326,15178115178076992280]
  phase_lower := by decide +kernel
  phase_upper := by decide +kernel
  accepted := by decide +kernel

def leaf0014 : Leaf 80 where
  rectangle := ⟨(3/20),(31/200),(18/25),(37/50)⟩
  data := momentData0002
  roots := ![2579479797103637148425,1920444163647138319564,854111632867336024437,472405448099727104503,15178115218854074063]
  phase_lower := by decide +kernel
  phase_upper := by decide +kernel
  accepted := by decide +kernel

def leaf0015 : Leaf 80 where
  rectangle := ⟨(3/20),(31/200),(37/50),(19/25)⟩
  data := momentData0002
  roots := ![18586092679897078333986,393441814472523209620,275094844315459590163,472405448099727104503,15178115218854074063]
  phase_lower := by decide +kernel
  phase_upper := by decide +kernel
  accepted := by decide +kernel

def leaf0016 : Leaf 80 where
  rectangle := ⟨(31/200),(4/25),(7/10),(18/25)⟩
  data := momentData0001
  roots := ![3577607227933759187333,3327704780261693897501,408388008503401606586,165997092589288666009,5097592821323149681]
  phase_lower := by decide +kernel
  phase_upper := by decide +kernel
  accepted := by decide +kernel

def leaf0017 : Leaf 80 where
  rectangle := ⟨(31/200),(4/25),(17/25),(7/10)⟩
  data := momentData0001
  roots := ![-7010079064956441137621,5955534432453195954333,682371015053993457442,165997092589288666009,5097592821323149681]
  phase_lower := by decide +kernel
  phase_upper := by decide +kernel
  accepted := by decide +kernel

def leaf0018 : Leaf 80 where
  rectangle := ⟨(3/20),(31/200),(7/10),(18/25)⟩
  data := momentData0001
  roots := ![3040883348993482732208,3315625942426098806616,408458003988065181546,165997030122627314862,5097592737881513387]
  phase_lower := by decide +kernel
  phase_upper := by decide +kernel
  accepted := by decide +kernel

def leaf0019 : Leaf 80 where
  rectangle := ⟨(3/20),(31/200),(17/25),(7/10)⟩
  data := momentData0001
  roots := ![-7258791117923143717427,5942822076517961927287,682448795699730379802,165997030122627314862,5097592737881513387]
  phase_lower := by decide +kernel
  phase_upper := by decide +kernel
  accepted := by decide +kernel

def leaf0020 : Leaf 80 where
  rectangle := ⟨(67/400),(17/100),(67/100),(17/25)⟩
  data := momentData0005
  roots := ![11900129635501102646960,486202182983969089701,62913207105292209669,116868844375839069361,3475420244445104298]
  phase_lower := by decide +kernel
  phase_upper := by decide +kernel
  accepted := by decide +kernel

def leaf0021 : Leaf 80 where
  rectangle := ⟨(67/400),(17/100),(33/50),(67/100)⟩
  data := momentData0005
  roots := ![2202698131956765193173,1887905348334789101130,176521011563810858114,116868844375839069361,3475420244445104298]
  phase_lower := by decide +kernel
  phase_upper := by decide +kernel
  accepted := by decide +kernel

def leaf0022 : Leaf 80 where
  rectangle := ⟨(33/200),(67/400),(67/100),(17/25)⟩
  data := momentData0005
  roots := ![11641400513538567014643,477908033030311325870,62973259899948252845,116868719494831511966,3475420169202310441]
  phase_lower := by decide +kernel
  phase_upper := by decide +kernel
  accepted := by decide +kernel

def leaf0023 : Leaf 80 where
  rectangle := ⟨(33/200),(67/400),(33/50),(67/100)⟩
  data := momentData0005
  roots := ![1948044357833012287155,1879576122494281408149,176581451245206659855,116868719494831511966,3475420169202310441]
  phase_lower := by decide +kernel
  phase_upper := by decide +kernel
  accepted := by decide +kernel

def leaf0024 : Leaf 80 where
  rectangle := ⟨(67/400),(17/100),(13/20),(33/50)⟩
  data := momentData0006
  roots := ![12002747706879437952713,516876429752080657474,90365733362930407489,88125489110490981719,2493103058562673847]
  phase_lower := by decide +kernel
  phase_upper := by decide +kernel
  accepted := by decide +kernel

def leaf0025 : Leaf 80 where
  rectangle := ⟨(67/400),(17/100),(16/25),(13/20)⟩
  data := momentData0006
  roots := ![2134493368899597752024,1979758756091890122218,189015229197930840962,88125489110490981719,2493103058562673847]
  phase_lower := by decide +kernel
  phase_upper := by decide +kernel
  accepted := by decide +kernel

def leaf0026 : Leaf 80 where
  rectangle := ⟨(33/200),(67/400),(13/20),(33/50)⟩
  data := momentData0006
  roots := ![11768868582492203522757,508572427462077686626,90425038579231532887,88125372467378441971,2493103027539951816]
  phase_lower := by decide +kernel
  phase_upper := by decide +kernel
  accepted := by decide +kernel

def leaf0027 : Leaf 80 where
  rectangle := ⟨(33/200),(67/400),(16/25),(13/20)⟩
  data := momentData0006
  roots := ![1905791983174579144015,1971497990168845212278,189073899278805533022,88125372467378441971,2493103027539951816]
  phase_lower := by decide +kernel
  phase_upper := by decide +kernel
  accepted := by decide +kernel

def leaf0028 : Leaf 80 where
  rectangle := ⟨(4/25),(33/200),(33/50),(67/100)⟩
  data := momentData0005
  roots := ![1768746564754493681407,1871955668762828510687,176695149666437935226,116868601850959110458,3475420099369804132]
  phase_lower := by decide +kernel
  phase_upper := by decide +kernel
  accepted := by decide +kernel

def leaf0029 : Leaf 80 where
  rectangle := ⟨(4/25),(33/200),(67/100),(17/25)⟩
  data := momentData0005
  roots := ![11456093144084095780484,470373151912018499189,63085507266550689723,116868601850959110458,3475420099369804132]
  phase_lower := by decide +kernel
  phase_upper := by decide +kernel
  accepted := by decide +kernel

def leaf0030 : Leaf 80 where
  rectangle := ⟨(4/25),(33/200),(16/25),(13/20)⟩
  data := momentData0004
  roots := ![11987755992673677561766,550856006134003992216,576978109689293209581,13355930468246333794,41376400258481893]
  phase_lower := by decide +kernel
  phase_upper := by decide +kernel
  accepted := by decide +kernel

def leaf0031 : Leaf 80 where
  rectangle := ⟨(4/25),(33/200),(13/20),(33/50)⟩
  data := momentData0004
  roots := ![21864960548287912691454,-103271924540706698058,507875738137323576966,13355930468246333794,41376400258481893]
  phase_lower := by decide +kernel
  phase_upper := by decide +kernel
  accepted := by decide +kernel

def leaf0032 : Leaf 80 where
  rectangle := ⟨(67/400),(17/100),(63/100),(16/25)⟩
  data := momentData0004
  roots := ![2345239924837477686391,2134805150017928672181,644904373374382832113,13356002804119526564,41376227581147518]
  phase_lower := by decide +kernel
  phase_upper := by decide +kernel
  accepted := by decide +kernel

def leaf0033 : Leaf 80 where
  rectangle := ⟨(67/400),(17/100),(31/50),(63/100)⟩
  data := momentData0004
  roots := ![-3623642928605976814582,3715148617672382402518,711724872644174208688,13356002804119526564,41376227581147518]
  phase_lower := by decide +kernel
  phase_upper := by decide +kernel
  accepted := by decide +kernel

def leaf0034 : Leaf 80 where
  rectangle := ⟨(33/200),(67/400),(31/50),(63/100)⟩
  data := momentData0004
  roots := ![-3719761101971722735165,3707237282434780992582,711779298798058716830,13355950959236825118,41376288047514363]
  phase_lower := by decide +kernel
  phase_upper := by decide +kernel
  accepted := by decide +kernel

def leaf0035 : Leaf 80 where
  rectangle := ⟨(33/200),(67/400),(63/100),(16/25)⟩
  data := momentData0004
  roots := ![2134227121271054133476,2126794170030814620565,644960151230705307914,13355950959236825118,41376288047514363]
  phase_lower := by decide +kernel
  phase_upper := by decide +kernel
  accepted := by decide +kernel

def leaf0036 : Leaf 80 where
  rectangle := ⟨(67/400),(17/100),(3/5),(61/100)⟩
  data := momentData0007
  roots := ![1780311179152587525494,2139840544650924909366,600629495188308301195,13033098638889774404,39729165772780839]
  phase_lower := by decide +kernel
  phase_upper := by decide +kernel
  accepted := by decide +kernel

def leaf0037 : Leaf 80 where
  rectangle := ⟨(67/400),(17/100),(61/100),(31/50)⟩
  data := momentData0007
  roots := ![11790891982444012742473,545402164215284974466,529189720288211610994,13033098638889774404,39729165772780839]
  phase_lower := by decide +kernel
  phase_upper := by decide +kernel
  accepted := by decide +kernel

def leaf0038 : Leaf 80 where
  rectangle := ⟨(33/200),(67/400),(3/5),(61/100)⟩
  data := momentData0007
  roots := ![1620017355517087590641,2132984529936406049853,600668355683930152603,13033118980637665410,39729182234962216]
  phase_lower := by decide +kernel
  phase_upper := by decide +kernel
  accepted := by decide +kernel

def leaf0039 : Leaf 80 where
  rectangle := ⟨(33/200),(67/400),(61/100),(31/50)⟩
  data := momentData0007
  roots := ![11623668299071251851845,538348714887687876688,529231103760967993381,13033118980637665410,39729182234962216]
  phase_lower := by decide +kernel
  phase_upper := by decide +kernel
  accepted := by decide +kernel

def leaf0040 : Leaf 80 where
  rectangle := ⟨(4/25),(33/200),(31/50),(16/25)⟩
  data := momentData0004
  roots := ![3918890200293581952972,4283511119591366145619,768106590567058894416,13355930468246333794,41376400258481893]
  phase_lower := by decide +kernel
  phase_upper := by decide +kernel
  accepted := by decide +kernel

def leaf0041 : Leaf 80 where
  rectangle := ⟨(4/25),(33/200),(3/5),(31/50)⟩
  data := momentData0007
  roots := ![13117672145273805997125,2676688818943844205980,654276866689847731943,13033195998239408725,39729235896757480]
  phase_lower := by decide +kernel
  phase_upper := by decide +kernel
  accepted := by decide +kernel

def leaf0042 : Leaf 80 where
  rectangle := ⟨(31/200),(4/25),(33/50),(17/25)⟩
  data := momentData0005
  roots := ![12929738344688733183160,2346838066639310306121,240609457085336438620,116868387007286106177,3475419974687220775]
  phase_lower := by decide +kernel
  phase_upper := by decide +kernel
  accepted := by decide +kernel

def leaf0043 : Leaf 80 where
  rectangle := ⟨(31/200),(4/25),(16/25),(33/50)⟩
  data := momentData0005
  roots := ![-2942650396370289923809,5228263665676829599410,474962538516833606703,116868387007286106177,3475419974687220775]
  phase_lower := by decide +kernel
  phase_upper := by decide +kernel
  accepted := by decide +kernel

def leaf0044 : Leaf 80 where
  rectangle := ⟨(3/20),(31/200),(33/50),(17/25)⟩
  data := momentData0005
  roots := ![12449074023241468133238,2332159283430557124169,240705150375201501584,116868197404564668790,3475419868036496483]
  phase_lower := by decide +kernel
  phase_upper := by decide +kernel
  accepted := by decide +kernel

def leaf0045 : Leaf 80 where
  rectangle := ⟨(3/20),(31/200),(16/25),(33/50)⟩
  data := momentData0005
  roots := ![-3160504820190124435802,5213516387390702045727,475058807233694437949,116868197404564668790,3475419868036496483]
  phase_lower := by decide +kernel
  phase_upper := by decide +kernel
  accepted := by decide +kernel

def leaf0046 : Leaf 80 where
  rectangle := ⟨(31/200),(4/25),(31/50),(16/25)⟩
  data := momentData0004
  roots := ![3513938174593335839655,4268678419362308870426,768200886323764995817,13355837793432435615,41376491958326653]
  phase_lower := by decide +kernel
  phase_upper := by decide +kernel
  accepted := by decide +kernel

def leaf0047 : Leaf 80 where
  rectangle := ⟨(31/200),(4/25),(3/5),(31/50)⟩
  data := momentData0004
  roots := ![-7709492751824919233911,7504753451191023699840,901994146584695823315,13355837793432435615,41376491958326653]
  phase_lower := by decide +kernel
  phase_upper := by decide +kernel
  accepted := by decide +kernel

def leaf0048 : Leaf 80 where
  rectangle := ⟨(3/20),(31/200),(31/50),(16/25)⟩
  data := momentData0004
  roots := ![3121279273494120172642,4254743634457547582894,768286440630974364109,13355755825435807452,41376569969505047]
  phase_lower := by decide +kernel
  phase_upper := by decide +kernel
  accepted := by decide +kernel

def leaf0049 : Leaf 80 where
  rectangle := ⟨(3/20),(31/200),(3/5),(31/50)⟩
  data := momentData0004
  roots := ![-7882854291582381646206,7491228862831651257580,902074682669843618093,13355755825435807452,41376569969505047]
  phase_lower := by decide +kernel
  phase_upper := by decide +kernel
  accepted := by decide +kernel

end Erdos513.Certificates.ArithmeticA6Data
