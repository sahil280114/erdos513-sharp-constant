import Erdos513.Certificates.ArithmeticA11Part0Moments

/- Original A11 rows, Howe--Huffman--Kohlmeyer--Kruer, Hexagon 2611.00583v1.
AI-assisted certificate generation. Every proof field is kernel checked;
the external arithmetic only proposes witnesses. -/
set_option maxHeartbeats 0
set_option maxRecDepth 300000
set_option Elab.async false

namespace Erdos513.Certificates.ArithmeticA11Part0Data
open ArithmeticWindowCertificate ArithmeticRows EndpointInterval
open ArithmeticGroupedMoments

def leaf0032 : Leaf 80 window where
  rectangle := ⟨(77/250),(1233/4000),(43347/64000),(4341/6400)⟩
  data := momentData0000
  roots := ![161267127677247918304,47082971905347313911,7510362833337290243,-26867578405792,151067541616799,2063177007439515822,75202249177579158,567973056124520]
  phase_lower := by decide +kernel
  phase_upper := by decide +kernel
  accepted := by decide +kernel

def leaf0033 : Leaf 80 window where
  rectangle := ⟨(77/250),(1233/4000),(10821/16000),(43347/64000)⟩
  data := momentData0000
  roots := ![152626444871717968618,44133626363124792099,6993900833792133366,-26436215159629,151066971077459,2063177007439515822,75202249177579158,567973056124520]
  phase_lower := by decide +kernel
  phase_upper := by decide +kernel
  accepted := by decide +kernel

def leaf0034 : Leaf 80 window where
  rectangle := ⟨(1233/4000),(617/2000),(43221/64000),(10821/16000)⟩
  data := momentData0000
  roots := ![141329998422687494841,40680330876561774610,6472496548953704871,-25020677821841,151142143711408,2063177007417835542,75202249177579158,567973056124520]
  phase_lower := by decide +kernel
  phase_upper := by decide +kernel
  accepted := by decide +kernel

def leaf0035 : Leaf 80 window where
  rectangle := ⟨(1233/4000),(617/2000),(21579/32000),(43221/64000)⟩
  data := momentData0000
  roots := ![133137117023880060197,37796019339944007406,5963519727703798809,-24594054930925,151141226331502,2063177007417835542,75202249177579158,567973056124520]
  phase_lower := by decide +kernel
  phase_upper := by decide +kernel
  accepted := by decide +kernel

def leaf0036 : Leaf 80 window where
  rectangle := ⟨(77/250),(1233/4000),(43221/64000),(10821/16000)⟩
  data := momentData0000
  roots := ![144168039177592821818,41218511776442236598,6481108339089057977,-26003232962896,151066225960029,2063177007439515822,75202249177579158,567973056124520]
  phase_lower := by decide +kernel
  phase_upper := by decide +kernel
  accepted := by decide +kernel

def leaf0037 : Leaf 80 window where
  rectangle := ⟨(77/250),(1233/4000),(21579/32000),(43221/64000)⟩
  data := momentData0000
  roots := ![135892490848059082026,38337776368722926132,5972011533646155164,-25568648068566,151065305087689,2063177007439515822,75202249177579158,567973056124520]
  phase_lower := by decide +kernel
  phase_upper := by decide +kernel
  accepted := by decide +kernel

def leaf0038 : Leaf 80 window where
  rectangle := ⟨(1233/4000),(617/2000),(8619/12800),(21579/32000)⟩
  data := momentData0000
  roots := ![125127768328060653794,34946240720135722971,5458265113357095260,-24165898133490,151140131968764,2063177007417835542,75202249177579158,567973056124520]
  phase_lower := by decide +kernel
  phase_upper := by decide +kernel
  accepted := by decide +kernel

def leaf0039 : Leaf 80 window where
  rectangle := ⟨(1233/4000),(617/2000),(5379/8000),(8619/12800)⟩
  data := momentData0000
  roots := ![117302531446812656439,32131142922157630322,4956758841294140052,-23736223762042,151138859485040,2063177007417835542,75202249177579158,567973056124520]
  phase_lower := by decide +kernel
  phase_upper := by decide +kernel
  accepted := by decide +kernel

def leaf0040 : Leaf 80 window where
  rectangle := ⟨(77/250),(1233/4000),(8619/12800),(21579/32000)⟩
  data := momentData0000
  roots := ![127800379834957069629,35491568165998174266,5466636579448621024,-25132476889762,151064207303225,2063177007439515822,75202249177579158,567973056124520]
  phase_lower := by decide +kernel
  phase_upper := by decide +kernel
  accepted := by decide +kernel

def leaf0041 : Leaf 80 window where
  rectangle := ⟨(77/250),(1233/4000),(5379/8000),(8619/12800)⟩
  data := momentData0000
  roots := ![119892285774654998730,32680034990950674592,4965009614696247739,-24694735999691,151062931469429,2063177007439515822,75202249177579158,567973056124520]
  phase_lower := by decide +kernel
  phase_upper := by decide +kernel
  accepted := by decide +kernel

def leaf0042 : Leaf 80 window where
  rectangle := ⟨(1233/4000),(617/2000),(42969/64000),(5379/8000)⟩
  data := momentData0000
  roots := ![109661985158426012286,29350873641910085519,4459027021723282979,-23305048305164,151137407762571,2063177007417835542,75202249177579158,567973056124520]
  phase_lower := by decide +kernel
  phase_upper := by decide +kernel
  accepted := by decide +kernel

def leaf0043 : Leaf 80 window where
  rectangle := ⟨(1233/4000),(617/2000),(21453/32000),(42969/64000)⟩
  data := momentData0000
  roots := ![102206707893604997989,26605580360150605868,3965095738311357413,-22872388407403,151135775704395,2063177007417835542,75202249177579158,567973056124520]
  phase_lower := by decide +kernel
  phase_upper := by decide +kernel
  accepted := by decide +kernel

def leaf0044 : Leaf 80 window where
  rectangle := ⟨(77/250),(1233/4000),(42969/64000),(5379/8000)⟩
  data := momentData0000
  roots := ![112168787973843789336,29903324456925631999,4467156752442507287,-24255442131555,151061476469485,2063177007439515822,75202249177579158,567973056124520]
  phase_lower := by decide +kernel
  phase_upper := by decide +kernel
  accepted := by decide +kernel

def leaf0045 : Leaf 80 window where
  rectangle := ⟨(77/250),(1233/4000),(21453/32000),(42969/64000)⟩
  data := momentData0000
  roots := ![104630465395252493421,27161583961909741508,3973104079225251567,-23814612178451,151059841207363,2063177007439515822,75202249177579158,567973056124520]
  phase_lower := by decide +kernel
  phase_upper := by decide +kernel
  accepted := by decide +kernel

def leaf0046 : Leaf 80 window where
  rectangle := ⟨(1233/4000),(617/2000),(42843/64000),(21453/32000)⟩
  data := momentData0000
  roots := ![94937277721096648122,23895410336439276759,3474991046806002423,-22438260869159,151133962234725,2063177007417835542,75202249177579158,567973056124520]
  phase_lower := by decide +kernel
  phase_upper := by decide +kernel
  accepted := by decide +kernel

def leaf0047 : Leaf 80 window where
  rectangle := ⟨(1233/4000),(617/2000),(2139/3200),(42843/64000)⟩
  data := momentData0000
  roots := ![87854272333239824354,21220510603052117896,2988738973649653069,-22002682646546,151131966299353,2063177007417835542,75202249177579158,567973056124520]
  phase_lower := by decide +kernel
  phase_upper := by decide +kernel
  accepted := by decide +kernel

def leaf0048 : Leaf 80 window where
  rectangle := ⟨(77/250),(1233/4000),(42843/64000),(21453/32000)⟩
  data := momentData0000
  roots := ![97277896643284317827,24454960682478078858,3482877653689053711,-23372263193267,151058024608211,2063177007439515822,75202249177579158,567973056124520]
  phase_lower := by decide +kernel
  phase_upper := by decide +kernel
  accepted := by decide +kernel

def leaf0049 : Leaf 80 window where
  rectangle := ⟨(77/250),(1233/4000),(2139/3200),(42843/64000)⟩
  data := momentData0000
  roots := ![90111659949573230790,21783601567708969623,2996503505199216210,-22928412388548,151056025618739,2063177007439515822,75202249177579158,567973056124520]
  phase_lower := by decide +kernel
  phase_upper := by decide +kernel
  accepted := by decide +kernel

def leaf0050 : Leaf 80 window where
  rectangle := ⟨(1233/4000),(617/2000),(42717/64000),(2139/3200)⟩
  data := momentData0000
  roots := ![80958269031434919715,18581027958862478291,2506365514585225490,-21565264473486,151130121042677,2063177007417835542,75202249177579158,567973056124520]
  phase_lower := by decide +kernel
  phase_upper := by decide +kernel
  accepted := by decide +kernel

def leaf0051 : Leaf 80 window where
  rectangle := ⟨(1233/4000),(617/2000),(21327/32000),(42717/64000)⟩
  data := momentData0000
  roots := ![74249844711534193180,15977108963190532166,2027971306401283340,-21126355452490,151128852726716,2063177007417835542,75202249177579158,567973056124520]
  phase_lower := by decide +kernel
  phase_upper := by decide +kernel
  accepted := by decide +kernel

def leaf0052 : Leaf 80 window where
  rectangle := ⟨(77/250),(1233/4000),(42717/64000),(2139/3200)⟩
  data := momentData0000
  roots := ![83132333158461142649,19147653333066906361,2514007632447472475,-22482660039945,151054177188560,2063177007439515822,75202249177579158,567973056124520]
  phase_lower := by decide +kernel
  phase_upper := by decide +kernel
  accepted := by decide +kernel

def leaf0053 : Leaf 80 window where
  rectangle := ⟨(77/250),(1233/4000),(21327/32000),(42717/64000)⟩
  data := momentData0000
  roots := ![76340493712395655267,16547262454253585951,2035490493731538044,-22035363882646,151052905367876,2063177007439515822,75202249177579158,567973056124520]
  phase_lower := by decide +kernel
  phase_upper := by decide +kernel
  accepted := by decide +kernel

def leaf0054 : Leaf 80 window where
  rectangle := ⟨(1233/4000),(617/2000),(42591/64000),(21327/32000)⟩
  data := momentData0000
  roots := ![67729575849152733700,13408899929620950551,1553556002836432892,-20686039086180,151127851785103,2063177007417835542,75202249177579158,567973056124520]
  phase_lower := by decide +kernel
  phase_upper := by decide +kernel
  accepted := by decide +kernel

def leaf0055 : Leaf 80 window where
  rectangle := ⟨(1233/4000),(617/2000),(1329/2000),(42591/64000)⟩
  data := momentData0000
  roots := ![61398038484900056770,10876546919788826161,1083097206823822650,-20244339306983,151126657152347,2063177007417835542,75202249177579158,567973056124520]
  phase_lower := by decide +kernel
  phase_upper := by decide +kernel
  accepted := by decide +kernel

def leaf0056 : Leaf 80 window where
  rectangle := ⟨(77/250),(1233/4000),(42591/64000),(21327/32000)⟩
  data := momentData0000
  roots := ![69736718637248378538,13982575161027142025,1560951809645882978,-21586609564370,151051900754436,2063177007439515822,75202249177579158,567973056124520]
  phase_lower := by decide +kernel
  phase_upper := by decide +kernel
  accepted := by decide +kernel

def leaf0057 : Leaf 80 window where
  rectangle := ⟨(77/250),(1233/4000),(1329/2000),(42591/64000)⟩
  data := momentData0000
  roots := ![63321584527553816355,11453737430989650117,1090369303506996282,-21136421709381,151050702526223,2063177007439515822,75202249177579158,567973056124520]
  phase_lower := by decide +kernel
  phase_upper := by decide +kernel
  accepted := by decide +kernel

def leaf0058 : Leaf 80 window where
  rectangle := ⟨(1233/4000),(617/2000),(8493/12800),(1329/2000)⟩
  data := momentData0000
  roots := ![62898184608590979810,10532402191819088167,1125443579073299460,-19801273858584,151125267445167,2063177007417835542,75202249177579158,567973056124520]
  phase_lower := by decide +kernel
  phase_upper := by decide +kernel
  accepted := by decide +kernel

def leaf0059 : Leaf 80 window where
  rectangle := ⟨(1233/4000),(617/2000),(21201/32000),(8493/12800)⟩
  data := momentData0000
  roots := ![69505875781500477941,13107047126899934546,1600665146255246504,-19356860639526,151123681301671,2063177007417835542,75202249177579158,567973056124520]
  phase_lower := by decide +kernel
  phase_upper := by decide +kernel
  accepted := by decide +kernel

def leaf0060 : Leaf 80 window where
  rectangle := ⟨(77/250),(1233/4000),(8493/12800),(1329/2000)⟩
  data := momentData0000
  roots := ![59375538435097871999,11463472412690952686,1109338328403527268,-20684818337966,151049309301008,2063177007439515822,75202249177579158,567973056124520]
  phase_lower := by decide +kernel
  phase_upper := by decide +kernel
  accepted := by decide +kernel

def leaf0061 : Leaf 80 window where
  rectangle := ⟨(77/250),(1233/4000),(21201/32000),(8493/12800)⟩
  data := momentData0000
  roots := ![65899880557894430703,14039941339581790268,1584464903443763608,-20231817629260,151047719717940,2063177007439515822,75202249177579158,567973056124520]
  phase_lower := by decide +kernel
  phase_upper := by decide +kernel
  accepted := by decide +kernel

def leaf0062 : Leaf 80 window where
  rectangle := ⟨(1233/4000),(617/2000),(42339/64000),(21201/32000)⟩
  data := momentData0000
  roots := ![76315248887991755302,15722420658620030402,2080728266277290167,-18911117702987,151121897381814,2063177007417835542,75202249177579158,567973056124520]
  phase_lower := by decide +kernel
  phase_upper := by decide +kernel
  accepted := by decide +kernel

def leaf0063 : Leaf 80 window where
  rectangle := ⟨(1233/4000),(617/2000),(10569/16000),(42339/64000)⟩
  data := momentData0000
  roots := ![83326787007648857558,18378583897069534561,2565630692483215995,-18464063256541,151119914367864,2063177007417835542,75202249177579158,567973056124520]
  phase_lower := by decide +kernel
  phase_upper := by decide +kernel
  accepted := by decide +kernel

end Erdos513.Certificates.ArithmeticA11Part0Data
