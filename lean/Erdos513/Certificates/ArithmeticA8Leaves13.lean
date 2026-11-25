import Erdos513.Certificates.ArithmeticA8Moments00
import Erdos513.Certificates.ArithmeticA8Moments01

/- Original A8 rows, Howe--Huffman--Kohlmeyer--Kruer, Hexagon 2611.00583v1.
AI-assisted certificate generation. Every proof field is kernel checked;
the external arithmetic only proposes witnesses. -/
set_option maxHeartbeats 0
set_option maxRecDepth 300000
set_option Elab.async false

namespace Erdos513.Certificates.ArithmeticA8Data
open ArithmeticA6Certificate ArithmeticRows EndpointInterval
open ArithmeticGroupedMoments

def leaf0832 : Leaf 80 where
  rectangle := ⟨(499/1600),(999/3200),(4353/6400),(2179/3200)⟩
  data := momentData0007
  roots := ![244996599626783484011,11120752746598020878,173186224043244724,76588569273430690235,21673375456532914026]
  phase_lower := by decide +kernel
  phase_upper := by decide +kernel
  accepted := by decide +kernel

def leaf0833 : Leaf 80 where
  rectangle := ⟨(499/1600),(999/3200),(1087/1600),(4353/6400)⟩
  data := momentData0007
  roots := ![267139248708149144102,11120913876259496630,173165451967446558,76588569273430690235,21673375456532914026]
  phase_lower := by decide +kernel
  phase_upper := by decide +kernel
  accepted := by decide +kernel

def leaf0834 : Leaf 80 where
  rectangle := ⟨(249/800),(499/1600),(2179/3200),(273/400)⟩
  data := momentData0007
  roots := ![286384022368622610559,14449993538240712824,232876897496251535,76588551136939130448,21673375304580492677]
  phase_lower := by decide +kernel
  phase_upper := by decide +kernel
  accepted := by decide +kernel

def leaf0835 : Leaf 80 where
  rectangle := ⟨(997/3200),(499/1600),(4353/6400),(2179/3200)⟩
  data := momentData0007
  roots := ![238008162382642394000,12673047924495390710,202479257920550991,76588549775075609186,21673375304580492677]
  phase_lower := by decide +kernel
  phase_upper := by decide +kernel
  accepted := by decide +kernel

def leaf0836 : Leaf 80 where
  rectangle := ⟨(997/3200),(499/1600),(1087/1600),(4353/6400)⟩
  data := momentData0007
  roots := ![260036991255123799285,12673238492774198943,202458446856081984,76588549775075609186,21673375304580492677]
  phase_lower := by decide +kernel
  phase_upper := by decide +kernel
  accepted := by decide +kernel

def leaf0837 : Leaf 80 where
  rectangle := ⟨(249/800),(997/3200),(4353/6400),(2179/3200)⟩
  data := momentData0007
  roots := ![231026700495197283083,14222413002887509418,231684326104558231,76588530354710517787,21673375153387449732]
  phase_lower := by decide +kernel
  phase_upper := by decide +kernel
  accepted := by decide +kernel

def leaf0838 : Leaf 80 where
  rectangle := ⟨(249/800),(997/3200),(1087/1600),(4353/6400)⟩
  data := momentData0007
  roots := ![252941823194437609095,14222629789713716321,231663477142116346,76588530354710517787,21673375153387449732]
  phase_lower := by decide +kernel
  phase_upper := by decide +kernel
  accepted := by decide +kernel

def leaf0839 : Leaf 80 where
  rectangle := ⟨(499/1600),(5/16),(2169/3200),(1087/1600)⟩
  data := momentData0008
  roots := ![149107683434559844646,2103272168228020910,48241842461194187,21019780714881657391,18489499036397062505]
  phase_lower := by decide +kernel
  phase_upper := by decide +kernel
  accepted := by decide +kernel

def leaf0840 : Leaf 80 where
  rectangle := ⟨(999/3200),(5/16),(541/800),(2169/3200)⟩
  data := momentData0008
  roots := ![156052382686210865201,769636849641385679,46803511518008557,21019772465881379791,18489499033009265040]
  phase_lower := by decide +kernel
  phase_upper := by decide +kernel
  accepted := by decide +kernel

def leaf0841 : Leaf 80 where
  rectangle := ⟨(499/1600),(999/3200),(541/800),(2169/3200)⟩
  data := momentData0008
  roots := ![149744701348915315244,1765371612028457302,22691274230189392,21019760060877472917,18489498855865579174]
  phase_lower := by decide +kernel
  phase_upper := by decide +kernel
  accepted := by decide +kernel

def leaf0842 : Leaf 80 where
  rectangle := ⟨(997/3200),(499/1600),(2169/3200),(1087/1600)⟩
  data := momentData0008
  roots := ![145411195051326110996,3169088674035718499,56125030058123019,21019747705458478619,18489498679606314461]
  phase_lower := by decide +kernel
  phase_upper := by decide +kernel
  accepted := by decide +kernel

def leaf0843 : Leaf 80 where
  rectangle := ⟨(249/800),(997/3200),(4343/6400),(1087/1600)⟩
  data := momentData0008
  roots := ![118726443298100784797,4606442118226254591,89750936371563274,21019735399475235905,18489498504227809394]
  phase_lower := by decide +kernel
  phase_upper := by decide +kernel
  accepted := by decide +kernel

def leaf0844 : Leaf 80 where
  rectangle := ⟨(249/800),(997/3200),(2169/3200),(4343/6400)⟩
  data := momentData0008
  roots := ![101539740572915749926,4607080997766768187,89744440402480719,21019735399475235905,18489498504227809394]
  phase_lower := by decide +kernel
  phase_upper := by decide +kernel
  accepted := by decide +kernel

def leaf0845 : Leaf 80 where
  rectangle := ⟨(997/3200),(499/1600),(4333/6400),(2169/3200)⟩
  data := momentData0008
  roots := ![88080173865012124308,3161184870089941667,55914594480648564,21019747705458478619,18489498679606314461]
  phase_lower := by decide +kernel
  phase_upper := by decide +kernel
  accepted := by decide +kernel

def leaf0846 : Leaf 80 where
  rectangle := ⟨(997/3200),(499/1600),(541/800),(4333/6400)⟩
  data := momentData0008
  roots := ![105388155133683691126,3161457690268963241,55908317711713415,21019747705458478619,18489498679606314461]
  phase_lower := by decide +kernel
  phase_upper := by decide +kernel
  accepted := by decide +kernel

def leaf0847 : Leaf 80 where
  rectangle := ⟨(249/800),(997/3200),(4333/6400),(2169/3200)⟩
  data := momentData0008
  roots := ![85446087951580695683,4607698192832050111,89737916493970108,21019735399475235905,18489498504227809394]
  phase_lower := by decide +kernel
  phase_upper := by decide +kernel
  accepted := by decide +kernel

def leaf0848 : Leaf 80 where
  rectangle := ⟨(249/800),(997/3200),(541/800),(4333/6400)⟩
  data := momentData0008
  roots := ![99106461501666884213,4608293639086804181,89731365037701268,21019735399475235905,18489498504227809394]
  phase_lower := by decide +kernel
  phase_upper := by decide +kernel
  accepted := by decide +kernel

def leaf0849 : Leaf 80 where
  rectangle := ⟨(199/640),(249/800),(2179/3200),(273/400)⟩
  data := momentData0008
  roots := ![243886950640469268283,6076920139940331956,124010244177385582,21019723142778985683,18489498329726696701]
  phase_lower := by decide +kernel
  phase_upper := by decide +kernel
  accepted := by decide +kernel

def leaf0850 : Leaf 80 where
  rectangle := ⟨(497/1600),(199/640),(4363/6400),(273/400)⟩
  data := momentData0008
  roots := ![218344025271511542926,7520443834676007528,157375378657082283,21019710935221255733,18489498156099314876]
  phase_lower := by decide +kernel
  phase_upper := by decide +kernel
  accepted := by decide +kernel

def leaf0851 : Leaf 80 where
  rectangle := ⟨(497/1600),(199/640),(2179/3200),(4363/6400)⟩
  data := momentData0008
  roots := ![200367463677510291034,7521456728062928986,157368608364227689,21019710935221255733,18489498156099314876]
  phase_lower := by decide +kernel
  phase_upper := by decide +kernel
  accepted := by decide +kernel

def leaf0852 : Leaf 80 where
  rectangle := ⟨(199/640),(249/800),(4353/6400),(2179/3200)⟩
  data := momentData0008
  roots := ![168052836123291461339,6062157653076334493,123594659052038447,21019723142778985683,18489498329726696701]
  phase_lower := by decide +kernel
  phase_upper := by decide +kernel
  accepted := by decide +kernel

def leaf0853 : Leaf 80 where
  rectangle := ⟨(199/640),(249/800),(1087/1600),(4353/6400)⟩
  data := momentData0008
  roots := ![150470023829798595995,6063014739860510666,123588010036834581,21019723142778985683,18489498329726696701]
  phase_lower := by decide +kernel
  phase_upper := by decide +kernel
  accepted := by decide +kernel

def leaf0854 : Leaf 80 where
  rectangle := ⟨(497/1600),(199/640),(4353/6400),(2179/3200)⟩
  data := momentData0008
  roots := ![182539921865376955715,7522447443537867571,157361802898450563,21019710935221255733,18489498156099314876]
  phase_lower := by decide +kernel
  phase_upper := by decide +kernel
  accepted := by decide +kernel

def leaf0855 : Leaf 80 where
  rectangle := ⟨(497/1600),(199/640),(1087/1600),(4353/6400)⟩
  data := momentData0008
  roots := ![164861830774373238346,7523415900507582153,157354962633872150,21019710935221255733,18489498156099314876]
  phase_lower := by decide +kernel
  phase_upper := by decide +kernel
  accepted := by decide +kernel

def leaf0856 : Leaf 80 where
  rectangle := ⟨(993/3200),(497/1600),(4363/6400),(273/400)⟩
  data := momentData0008
  roots := ![233006486854159460395,8980317831937705674,191058945356020546,21019698776653860719,18489497983342296645]
  phase_lower := by decide +kernel
  phase_upper := by decide +kernel
  accepted := by decide +kernel

def leaf0857 : Leaf 80 where
  rectangle := ⟨(993/3200),(497/1600),(2179/3200),(4363/6400)⟩
  data := momentData0008
  roots := ![214935013201397678872,8981628226354659894,191051998902864708,21019698776653860719,18489497983342296645]
  phase_lower := by decide +kernel
  phase_upper := by decide +kernel
  accepted := by decide +kernel

def leaf0858 : Leaf 80 where
  rectangle := ⟨(31/100),(993/3200),(4363/6400),(273/400)⟩
  data := momentData0008
  roots := ![247654173414390436202,10437426873691486580,224650642405251909,21019686666928959698,18489497811452045885]
  phase_lower := by decide +kernel
  phase_upper := by decide +kernel
  accepted := by decide +kernel

def leaf0859 : Leaf 80 where
  rectangle := ⟨(31/100),(993/3200),(2179/3200),(4363/6400)⟩
  data := momentData0008
  roots := ![229487883197662381559,10439197521171486638,224643524686210678,21019686666928959698,18489497811452045885]
  phase_lower := by decide +kernel
  phase_upper := by decide +kernel
  accepted := by decide +kernel

def leaf0860 : Leaf 80 where
  rectangle := ⟨(993/3200),(497/1600),(4353/6400),(2179/3200)⟩
  data := momentData0008
  roots := ![197012423711188671846,8982847698015719694,191045013965502640,21019698776653860719,18489497983342296645]
  phase_lower := by decide +kernel
  phase_upper := by decide +kernel
  accepted := by decide +kernel

def leaf0861 : Leaf 80 where
  rectangle := ⟨(993/3200),(497/1600),(1087/1600),(4353/6400)⟩
  data := momentData0008
  roots := ![179239149590308726073,8983976034265564911,191037990913226895,21019698776653860719,18489497983342296645]
  phase_lower := by decide +kernel
  phase_upper := by decide +kernel
  accepted := by decide +kernel

def leaf0862 : Leaf 80 where
  rectangle := ⟨(31/100),(993/3200),(4353/6400),(2179/3200)⟩
  data := momentData0008
  roots := ![211470341660726609733,10440862671602439951,224636365054657475,21019686666928959698,18489497811452045885]
  phase_lower := by decide +kernel
  phase_upper := by decide +kernel
  accepted := by decide +kernel

def leaf0863 : Leaf 80 where
  rectangle := ⟨(31/100),(993/3200),(1087/1600),(4353/6400)⟩
  data := momentData0008
  roots := ![193601980277605059176,10442422075331729691,224629163874386088,21019686666928959698,18489497811452045885]
  phase_lower := by decide +kernel
  phase_upper := by decide +kernel
  accepted := by decide +kernel

def leaf0864 : Leaf 80 where
  rectangle := ⟨(199/640),(249/800),(4343/6400),(1087/1600)⟩
  data := momentData0008
  roots := ![133037228452012645269,6063849756064559347,123581329697438540,21019723142778985683,18489498329726696701]
  phase_lower := by decide +kernel
  phase_upper := by decide +kernel
  accepted := by decide +kernel

def leaf0865 : Leaf 80 where
  rectangle := ⟨(199/640),(249/800),(2169/3200),(4343/6400)⟩
  data := momentData0008
  roots := ![115754880725753252643,6064662627972943817,123574618418326580,21019723142778985683,18489498329726696701]
  phase_lower := by decide +kernel
  phase_upper := by decide +kernel
  accepted := by decide +kernel

def leaf0866 : Leaf 80 where
  rectangle := ⟨(497/1600),(199/640),(4343/6400),(1087/1600)⟩
  data := momentData0008
  roots := ![147333621380934585564,7524362018925407185,157348087948111919,21019710935221255733,18489498156099314876]
  phase_lower := by decide +kernel
  phase_upper := by decide +kernel
  accepted := by decide +kernel

def leaf0867 : Leaf 80 where
  rectangle := ⟨(497/1600),(199/640),(2169/3200),(4343/6400)⟩
  data := momentData0008
  roots := ![129955724692991396906,7525285719296621546,157341179222273407,21019710935221255733,18489498156099314876]
  phase_lower := by decide +kernel
  phase_upper := by decide +kernel
  accepted := by decide +kernel

def leaf0868 : Leaf 80 where
  rectangle := ⟨(199/640),(249/800),(4333/6400),(2169/3200)⟩
  data := momentData0008
  roots := ![98623411410455526313,6065453282392459053,123567876587355158,21019723142778985683,18489498329726696701]
  phase_lower := by decide +kernel
  phase_upper := by decide +kernel
  accepted := by decide +kernel

def leaf0869 : Leaf 80 where
  rectangle := ⟨(199/640),(249/800),(541/800),(4333/6400)⟩
  data := momentData0008
  roots := ![92831044510131252043,6066221646657076993,123561104595745482,21019723142778985683,18489498329726696701]
  phase_lower := by decide +kernel
  phase_upper := by decide +kernel
  accepted := by decide +kernel

def leaf0870 : Leaf 80 where
  rectangle := ⟨(497/1600),(199/640),(4333/6400),(2169/3200)⟩
  data := momentData0008
  roots := ![112728571744261284555,7526186922683835742,157334236840929673,21019710935221255733,18489498156099314876]
  phase_lower := by decide +kernel
  phase_upper := by decide +kernel
  accepted := by decide +kernel

def leaf0871 : Leaf 80 where
  rectangle := ⟨(497/1600),(199/640),(541/800),(4333/6400)⟩
  data := momentData0008
  roots := ![95652593588512357886,7527065550712397472,157327261192108335,21019710935221255733,18489498156099314876]
  phase_lower := by decide +kernel
  phase_upper := by decide +kernel
  accepted := by decide +kernel

def leaf0872 : Leaf 80 where
  rectangle := ⟨(993/3200),(497/1600),(4343/6400),(1087/1600)⟩
  data := momentData0009
  roots := ![75344381996584204573,707766123730240216,50360896960554440,13044998936520463940,18728868185838349157]
  phase_lower := by decide +kernel
  phase_upper := by decide +kernel
  accepted := by decide +kernel

def leaf0873 : Leaf 80 where
  rectangle := ⟨(993/3200),(497/1600),(2169/3200),(4343/6400)⟩
  data := momentData0009
  roots := ![82709619949014805336,704222531727244430,50371951922101475,13044998936520463940,18728868185838349157]
  phase_lower := by decide +kernel
  phase_upper := by decide +kernel
  accepted := by decide +kernel

def leaf0874 : Leaf 80 where
  rectangle := ⟨(31/100),(993/3200),(4343/6400),(1087/1600)⟩
  data := momentData0009
  roots := ![89604604729288211547,1726617086930785963,20985963295913917,13044986683650271973,18728868012055087610]
  phase_lower := by decide +kernel
  phase_upper := by decide +kernel
  accepted := by decide +kernel

def leaf0875 : Leaf 80 where
  rectangle := ⟨(31/100),(993/3200),(2169/3200),(4343/6400)⟩
  data := momentData0009
  roots := ![77029019690540189908,1726235695305752771,20922924333212928,13044986683650271973,18728868012055087610]
  phase_lower := by decide +kernel
  phase_upper := by decide +kernel
  accepted := by decide +kernel

def leaf0876 : Leaf 80 where
  rectangle := ⟨(993/3200),(497/1600),(4333/6400),(2169/3200)⟩
  data := momentData0010
  roots := ![68655632362697997677,502173035090347593,33215938547687220,16647857231989883664,17003481674554074511]
  phase_lower := by decide +kernel
  phase_upper := by decide +kernel
  accepted := by decide +kernel

def leaf0877 : Leaf 80 where
  rectangle := ⟨(993/3200),(497/1600),(541/800),(4333/6400)⟩
  data := momentData0010
  roots := ![75796175364261399938,498332254182618718,33213531310298034,16647857231989883664,17003481674554074511]
  phase_lower := by decide +kernel
  phase_upper := by decide +kernel
  accepted := by decide +kernel

def leaf0878 : Leaf 80 where
  rectangle := ⟨(31/100),(993/3200),(4333/6400),(2169/3200)⟩
  data := momentData0011
  roots := ![75627621711330804623,1025217642391590561,19374813797814139,16642264208452342688,17005731968913359076]
  phase_lower := by decide +kernel
  phase_upper := by decide +kernel
  accepted := by decide +kernel

def leaf0879 : Leaf 80 where
  rectangle := ⟨(31/100),(993/3200),(541/800),(4333/6400)⟩
  data := momentData0011
  roots := ![73353655463264694570,1023789250747592851,19327867407487309,16642264208452342688,17005731968913359076]
  phase_lower := by decide +kernel
  phase_upper := by decide +kernel
  accepted := by decide +kernel

def leaf0880 : Leaf 80 where
  rectangle := ⟨(999/3200),(5/16),(4323/6400),(541/800)⟩
  data := momentData0010
  roots := ![127066234744161371467,-57810342187648989,223763957093983284,16647770536034611949,17003482801101025551]
  phase_lower := by decide +kernel
  phase_upper := by decide +kernel
  accepted := by decide +kernel

def leaf0881 : Leaf 80 where
  rectangle := ⟨(999/3200),(5/16),(2159/3200),(4323/6400)⟩
  data := momentData0010
  roots := ![143645762760212303841,-61202749730272459,224119119133860702,16647770536034611949,17003482801101025551]
  phase_lower := by decide +kernel
  phase_upper := by decide +kernel
  accepted := by decide +kernel

def leaf0882 : Leaf 80 where
  rectangle := ⟨(499/1600),(999/3200),(4323/6400),(541/800)⟩
  data := momentData0010
  roots := ![121147056738424276154,-39595693819838515,191765827471535041,16647785130638099196,17003482610982911787]
  phase_lower := by decide +kernel
  phase_upper := by decide +kernel
  accepted := by decide +kernel

def leaf0883 : Leaf 80 where
  rectangle := ⟨(499/1600),(999/3200),(2159/3200),(4323/6400)⟩
  data := momentData0010
  roots := ![137630566926681175634,-42486397638730367,192060739947276991,16647785130638099196,17003482610982911787]
  phase_lower := by decide +kernel
  phase_upper := by decide +kernel
  accepted := by decide +kernel

def leaf0884 : Leaf 80 where
  rectangle := ⟨(999/3200),(5/16),(4313/6400),(2159/3200)⟩
  data := momentData0010
  roots := ![160387138206485927580,-64596962925989680,224470419386384809,16647770536034611949,17003482801101025551]
  phase_lower := by decide +kernel
  phase_upper := by decide +kernel
  accepted := by decide +kernel

def leaf0885 : Leaf 80 where
  rectangle := ⟨(999/3200),(5/16),(1077/1600),(4313/6400)⟩
  data := momentData0010
  roots := ![177290612913273868471,-67992945812205433,224817842486547072,16647770536034611949,17003482801101025551]
  phase_lower := by decide +kernel
  phase_upper := by decide +kernel
  accepted := by decide +kernel

def leaf0886 : Leaf 80 where
  rectangle := ⟨(499/1600),(999/3200),(4313/6400),(2159/3200)⟩
  data := momentData0010
  roots := ![154275882440506260025,-45378740458967486,192352336125844130,16647785130638099196,17003482610982911787]
  phase_lower := by decide +kernel
  phase_upper := by decide +kernel
  accepted := by decide +kernel

def leaf0887 : Leaf 80 where
  rectangle := ⟨(499/1600),(999/3200),(1077/1600),(4313/6400)⟩
  data := momentData0010
  roots := ![171083255593281552748,-48272691853727343,192640603012452622,16647785130638099196,17003482610982911787]
  phase_lower := by decide +kernel
  phase_upper := by decide +kernel
  accepted := by decide +kernel

def leaf0888 : Leaf 80 where
  rectangle := ⟨(997/3200),(499/1600),(4323/6400),(541/800)⟩
  data := momentData0010
  roots := ![115233780814200785316,-21417626000446432,159863642561633076,16647799666898000132,17003482421813963796]
  phase_lower := by decide +kernel
  phase_upper := by decide +kernel
  accepted := by decide +kernel

def leaf0889 : Leaf 80 where
  rectangle := ⟨(997/3200),(499/1600),(2159/3200),(4323/6400)⟩
  data := momentData0010
  roots := ![131621369278674445030,-23807629693139908,160098486307228939,16647799666898000132,17003482421813963796]
  phase_lower := by decide +kernel
  phase_upper := by decide +kernel
  accepted := by decide +kernel

def leaf0890 : Leaf 80 where
  rectangle := ⟨(249/800),(997/3200),(4323/6400),(541/800)⟩
  data := momentData0010
  roots := ![109326406971490898954,-3276101960588362,128057210382194104,16647814144988967897,17003482233590377829]
  phase_lower := by decide +kernel
  phase_upper := by decide +kernel
  accepted := by decide +kernel

def leaf0891 : Leaf 80 where
  rectangle := ⟨(249/800),(997/3200),(2159/3200),(4323/6400)⟩
  data := momentData0010
  roots := ![125618169816192112030,-5166408119823579,128232165869432079,16647814144988967897,17003482233590377829]
  phase_lower := by decide +kernel
  phase_upper := by decide +kernel
  accepted := by decide +kernel

def leaf0892 : Leaf 80 where
  rectangle := ⟨(997/3200),(499/1600),(4313/6400),(2159/3200)⟩
  data := momentData0010
  roots := ![148170721006307505171,-26199106067297504,160330557610332524,16647799666898000132,17003482421813963796]
  phase_lower := by decide +kernel
  phase_upper := by decide +kernel
  accepted := by decide +kernel

def leaf0893 : Leaf 80 where
  rectangle := ⟨(997/3200),(499/1600),(1077/1600),(4313/6400)⟩
  data := momentData0010
  roots := ![164882088793089086713,-28592030220792490,160559845839274423,16647799666898000132,17003482421813963796]
  phase_lower := by decide +kernel
  phase_upper := by decide +kernel
  accepted := by decide +kernel

def leaf0894 : Leaf 80 where
  rectangle := ⟨(249/800),(997/3200),(4313/6400),(2159/3200)⟩
  data := momentData0012
  roots := ![73271843941964067855,943537578081767817,21669289144877189,31079629500654286896,16017906586011339297]
  phase_lower := by decide +kernel
  phase_upper := by decide +kernel
  accepted := by decide +kernel

def leaf0895 : Leaf 80 where
  rectangle := ⟨(249/800),(997/3200),(1077/1600),(4313/6400)⟩
  data := momentData0012
  roots := ![71120412636722514021,942454156486757281,21639714168064684,31079629500654286896,16017906586011339297]
  phase_lower := by decide +kernel
  phase_upper := by decide +kernel
  accepted := by decide +kernel

end Erdos513.Certificates.ArithmeticA8Data
