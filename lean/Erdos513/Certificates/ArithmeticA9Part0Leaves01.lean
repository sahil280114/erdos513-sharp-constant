import Erdos513.Certificates.ArithmeticA9Part0Moments

/- Original A9 rows, Howe--Huffman--Kohlmeyer--Kruer, Hexagon 2611.00583v1.
AI-assisted certificate generation. Every proof field is kernel checked;
the external arithmetic only proposes witnesses. -/
set_option maxHeartbeats 0
set_option maxRecDepth 300000
set_option Elab.async false

namespace Erdos513.Certificates.ArithmeticA9Part0Data
open ArithmeticWindowCertificate ArithmeticRows EndpointInterval
open ArithmeticGroupedMoments

def leaf0032 : Leaf 80 window where
  rectangle := ⟨(19/100),(43/200),(2199/3200),(551/800)⟩
  data := momentData0000
  roots := ![1735397878569504005667,610939616452688820076,-13589734515435924045,-857748635136626324,55772533884781545784,4477259675768004918,43880963933702902]
  phase_lower := by decide +kernel
  phase_upper := by decide +kernel
  accepted := by decide +kernel

def leaf0033 : Leaf 80 window where
  rectangle := ⟨(19/100),(43/200),(273/400),(2189/3200)⟩
  data := momentData0000
  roots := ![1562915590071788373567,482479103171564598194,-9644872824697787130,-614876292535530129,55772533884781545784,4477259675768004918,43880963933702902]
  phase_lower := by decide +kernel
  phase_upper := by decide +kernel
  accepted := by decide +kernel

def leaf0034 : Leaf 80 window where
  rectangle := ⟨(19/100),(43/200),(2189/3200),(1097/1600)⟩
  data := momentData0000
  roots := ![1619249160641976103609,524839634601721833185,-10962662445071048519,-696040291811411150,55772533884781545784,4477259675768004918,43880963933702902]
  phase_lower := by decide +kernel
  phase_upper := by decide +kernel
  accepted := by decide +kernel

def leaf0035 : Leaf 80 window where
  rectangle := ⟨(19/100),(43/200),(1087/1600),(2179/3200)⟩
  data := momentData0000
  roots := ![1453762120579703595517,399156867661310131795,-7001239273028132699,-451972392754623453,55772533884781545784,4477259675768004918,43880963933702902]
  phase_lower := by decide +kernel
  phase_upper := by decide +kernel
  accepted := by decide +kernel

def leaf0036 : Leaf 80 window where
  rectangle := ⟨(19/100),(43/200),(2179/3200),(273/400)⟩
  data := momentData0000
  roots := ![1507751103974873056476,440583520541175671796,-8324367943056037530,-533517379459421320,55772533884781545784,4477259675768004918,43880963933702902]
  phase_lower := by decide +kernel
  phase_upper := by decide +kernel
  accepted := by decide +kernel

def leaf0037 : Leaf 80 window where
  rectangle := ⟨(19/100),(43/200),(541/800),(2169/3200)⟩
  data := momentData0000
  roots := ![1349336328609411623578,317726269023483873556,-4347480949435844229,-288360002211620295,55772533884781545784,4477259675768004918,43880963933702902]
  phase_lower := by decide +kernel
  phase_upper := by decide +kernel
  accepted := by decide +kernel

def leaf0038 : Leaf 80 window where
  rectangle := ⟨(19/100),(43/200),(2169/3200),(1087/1600)⟩
  data := momentData0000
  roots := ![1400955056946495286343,358203124363375653433,-5675579185970146593,-370250261319010319,55772533884781545784,4477259675768004918,43880963933702902]
  phase_lower := by decide +kernel
  phase_upper := by decide +kernel
  accepted := by decide +kernel

def leaf0039 : Leaf 80 window where
  rectangle := ⟨(19/100),(43/200),(1077/1600),(2159/3200)⟩
  data := momentData0000
  roots := ![1249689530158963814948,238219126405517635081,-1684347564398712550,-124111606468265321,55772533884781545784,4477259675768004918,43880963933702902]
  phase_lower := by decide +kernel
  phase_upper := by decide +kernel
  accepted := by decide +kernel

def leaf0040 : Leaf 80 window where
  rectangle := ⟨(19/100),(43/200),(2159/3200),(541/800)⟩
  data := momentData0000
  roots := ![1298912349215301674257,277730278222989459942,-3017038724745611606,-206310720064057050,55772533884781545784,4477259675768004918,43880963933702902]
  phase_lower := by decide +kernel
  phase_upper := by decide +kernel
  accepted := by decide +kernel

def leaf0041 : Leaf 80 window where
  rectangle := ⟨(19/100),(43/200),(67/100),(2149/3200)⟩
  data := momentData0000
  roots := ![1154873005165777445949,160667224723090989070,18626888840531740160,5440812874231372891,55772533884781545784,4477259675768004918,43880963933702902]
  phase_lower := by decide +kernel
  phase_upper := by decide +kernel
  accepted := by decide +kernel

def leaf0042 : Leaf 80 window where
  rectangle := ⟨(19/100),(43/200),(2149/3200),(1077/1600)⟩
  data := momentData0000
  roots := ![1201674280214931542286,199196785530481486670,-349503409327227238,-41771939340488686,55772533884781545784,4477259675768004918,43880963933702902]
  phase_lower := by decide +kernel
  phase_upper := by decide +kernel
  accepted := by decide +kernel

def leaf0043 : Leaf 80 window where
  rectangle := ⟨(19/100),(43/200),(1067/1600),(2139/3200)⟩
  data := momentData0000
  roots := ![1064937985668012766771,170251314974032591474,69177077774352496862,27551611460664340159,55772533884781545784,4477259675768004918,43880963933702902]
  phase_lower := by decide +kernel
  phase_upper := by decide +kernel
  accepted := by decide +kernel

def leaf0044 : Leaf 80 window where
  rectangle := ⟨(19/100),(43/200),(2139/3200),(67/100)⟩
  data := momentData0000
  roots := ![1109292107426931818350,139443172156974580800,43883979848604424373,16482159869192213706,55772533884781545784,4477259675768004918,43880963933702902]
  phase_lower := by decide +kernel
  phase_upper := by decide +kernel
  accepted := by decide +kernel

def leaf0045 : Leaf 80 window where
  rectangle := ⟨(19/100),(43/200),(531/800),(2129/3200)⟩
  data := momentData0000
  roots := ![1041137763495465801740,248952134621014893463,119861083597689956567,49732167581689873455,55772533884781545784,4477259675768004918,43880963933702902]
  phase_lower := by decide +kernel
  phase_upper := by decide +kernel
  accepted := by decide +kernel

def leaf0046 : Leaf 80 window where
  rectangle := ⟨(19/100),(43/200),(2129/3200),(1067/1600)⟩
  data := momentData0000
  roots := ![1023151114046945207195,209296107688392589388,94503421729527682044,38635580500958302389,55772533884781545784,4477259675768004918,43880963933702902]
  phase_lower := by decide +kernel
  phase_upper := by decide +kernel
  accepted := by decide +kernel

def leaf0047 : Leaf 80 window where
  rectangle := ⟨(19/100),(43/200),(2119/3200),(4243/6400)⟩
  data := momentData0000
  roots := ![1006111929131522417184,257454204968474396181,135728718553657176403,58003021763070507681,55772533884781545784,4477259675768004918,43880963933702902]
  phase_lower := by decide +kernel
  phase_upper := by decide +kernel
  accepted := by decide +kernel

def leaf0048 : Leaf 80 window where
  rectangle := ⟨(19/100),(43/200),(4243/6400),(531/800)⟩
  data := momentData0000
  roots := ![983352660133408992257,237246704816386337806,123056570715757141971,52460113694521111844,55772533884781545784,4477259675768004918,43880963933702902]
  phase_lower := by decide +kernel
  phase_upper := by decide +kernel
  accepted := by decide +kernel

def leaf0049 : Leaf 80 window where
  rectangle := ⟨(19/100),(81/400),(1057/1600),(4233/6400)⟩
  data := momentData0000
  roots := ![-477713235239991218511,256919143354966345781,161051219762284512131,69095123288082548893,55772533335046853242,4477259675747348796,43880963933702902]
  phase_lower := by decide +kernel
  phase_upper := by decide +kernel
  accepted := by decide +kernel

def leaf0050 : Leaf 80 window where
  rectangle := ⟨(81/400),(43/200),(1057/1600),(4233/6400)⟩
  data := momentData0000
  roots := ![715368261102174307158,284871776754879121828,161077328204355421174,69095688763522752494,55772533884781545784,4477259675768004918,43880963933702902]
  phase_lower := by decide +kernel
  phase_upper := by decide +kernel
  accepted := by decide +kernel

def leaf0051 : Leaf 80 window where
  rectangle := ⟨(19/100),(43/200),(4233/6400),(2119/3200)⟩
  data := momentData0000
  roots := ![1029214693776622792600,277814981759187465716,148407660268525134711,63548345080514905663,55772533884781545784,4477259675768004918,43880963933702902]
  phase_lower := by decide +kernel
  phase_upper := by decide +kernel
  accepted := by decide +kernel

def leaf0052 : Leaf 80 window where
  rectangle := ⟨(19/100),(81/400),(2109/3200),(4223/6400)⟩
  data := momentData0000
  roots := ![-449019693738694633346,298306059146742000912,186440904538844225639,80196351859323610375,55772533335046853242,4477259675747348796,43880963933702902]
  phase_lower := by decide +kernel
  phase_upper := by decide +kernel
  accepted := by decide +kernel

def leaf0053 : Leaf 80 window where
  rectangle := ⟨(81/400),(43/200),(2109/3200),(8441/12800)⟩
  data := momentData0000
  roots := ![725133517676041340371,310632547742506904373,181650519753154873892,78751639896422396217,55772533884781545784,4477259675768004918,43880963933702902]
  phase_lower := by decide +kernel
  phase_upper := by decide +kernel
  accepted := by decide +kernel

def leaf0054 : Leaf 80 window where
  rectangle := ⟨(81/400),(43/200),(8441/12800),(4223/6400)⟩
  data := momentData0000
  roots := ![712635548363747057834,300165371162591332634,175307274415155646689,75978778295549566934,55772533884781545784,4477259675768004918,43880963933702902]
  phase_lower := by decide +kernel
  phase_upper := by decide +kernel
  accepted := by decide +kernel

def leaf0055 : Leaf 80 window where
  rectangle := ⟨(19/100),(81/400),(4223/6400),(1057/1600)⟩
  data := momentData0000
  roots := ![-463474819870942754543,277535632811896864882,173743029567226950446,74644779842880869601,55772533335046853242,4477259675747348796,43880963933702902]
  phase_lower := by decide +kernel
  phase_upper := by decide +kernel
  accepted := by decide +kernel

def leaf0056 : Leaf 80 window where
  rectangle := ⟨(81/400),(43/200),(4223/6400),(1057/1600)⟩
  data := momentData0000
  roots := ![739922239245543196813,305615202819473913672,173768914536955619941,74645341491916102594,55772533884781545784,4477259675768004918,43880963933702902]
  phase_lower := by decide +kernel
  phase_upper := by decide +kernel
  accepted := by decide +kernel

def leaf0057 : Leaf 80 window where
  rectangle := ⟨(19/100),(81/400),(4213/6400),(2109/3200)⟩
  data := momentData0000
  roots := ![-434347477927033902845,319230504271188181141,199144599495739408795,85749671409472984314,55772533335046853242,4477259675747348796,43880963933702902]
  phase_lower := by decide +kernel
  phase_upper := by decide +kernel
  accepted := by decide +kernel

def leaf0058 : Leaf 80 window where
  rectangle := ⟨(81/400),(43/200),(4213/6400),(8431/12800)⟩
  data := momentData0000
  roots := ![750390665976472991709,331682303910133634169,194341315457360392937,84298628834133442231,55772533884781545784,4477259675768004918,43880963933702902]
  phase_lower := by decide +kernel
  phase_upper := by decide +kernel
  accepted := by decide +kernel

def leaf0059 : Leaf 80 window where
  rectangle := ⟨(81/400),(43/200),(8431/12800),(2109/3200)⟩
  data := momentData0000
  roots := ![737718532038091563729,321138188728513472234,187995210346167169106,81524930427474954808,55772533884781545784,4477259675768004918,43880963933702902]
  phase_lower := by decide +kernel
  phase_upper := by decide +kernel
  accepted := by decide +kernel

def leaf0060 : Leaf 80 window where
  rectangle := ⟨(19/100),(81/400),(263/400),(4213/6400)⟩
  data := momentData0000
  roots := ![-419457794350807681925,340309047939201139526,211853868254820157986,91304569909546862824,55772533335046853242,4477259675747348796,43880963933702902]
  phase_lower := by decide +kernel
  phase_upper := by decide +kernel
  accepted := by decide +kernel

def leaf0061 : Leaf 80 window where
  rectangle := ⟨(81/400),(167/800),(263/400),(8421/12800)⟩
  data := momentData0000
  roots := ![-95319915557774118467,331430144295089585762,207015728654335970219,89846745742371084316,55772533589383212158,4477259675756799309,43880963933702902]
  phase_lower := by decide +kernel
  phase_upper := by decide +kernel
  accepted := by decide +kernel

def leaf0062 : Leaf 80 window where
  rectangle := ⟨(167/800),(43/200),(263/400),(8421/12800)⟩
  data := momentData0000
  roots := ![601125350584104297368,345678566031078921843,207028076215504762576,89847021125643198668,55772533884781545784,4477259675768004918,43880963933702902]
  phase_lower := by decide +kernel
  phase_upper := by decide +kernel
  accepted := by decide +kernel

def leaf0063 : Leaf 80 window where
  rectangle := ⟨(81/400),(43/200),(8421/12800),(4213/6400)⟩
  data := momentData0000
  roots := ![763149993931831808549,342264902941392141469,200688804287470159229,87072714021037284009,55772533884781545784,4477259675768004918,43880963933702902]
  phase_lower := by decide +kernel
  phase_upper := by decide +kernel
  accepted := by decide +kernel

end Erdos513.Certificates.ArithmeticA9Part0Data
