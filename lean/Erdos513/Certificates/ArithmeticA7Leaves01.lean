import Erdos513.Certificates.ArithmeticA7Moments00

/- Original A7 rows, Howe--Huffman--Kohlmeyer--Kruer, Hexagon 2611.00583v1.
AI-assisted certificate generation. Every proof field is kernel checked;
the external arithmetic only proposes witnesses. -/
set_option maxHeartbeats 0
set_option maxRecDepth 300000
set_option Elab.async false

namespace Erdos513.Certificates.ArithmeticA7Data
open ArithmeticA6Certificate ArithmeticRows EndpointInterval
open ArithmeticGroupedMoments

def leaf0064 : Leaf 80 where
  rectangle := ⟨(9/50),(19/100),(517/800),(259/400)⟩
  data := momentData0001
  roots := ![472783882818963072060,10751664459220628627,1966666312873848472311,437238847992587734584,29322321073232294802]
  phase_lower := by decide +kernel
  phase_upper := by decide +kernel
  accepted := by decide +kernel

def leaf0065 : Leaf 80 where
  rectangle := ⟨(17/100),(19/100),(257/400),(103/160)⟩
  data := momentData0001
  roots := ![422288902629814928333,19374333121476242989,2049899560024869190170,437238906989279457392,29322321073233449211]
  phase_lower := by decide +kernel
  phase_upper := by decide +kernel
  accepted := by decide +kernel

def leaf0066 : Leaf 80 where
  rectangle := ⟨(17/100),(19/100),(103/160),(129/200)⟩
  data := momentData0001
  roots := ![468257190489232177295,19717040602341717892,2022258653203338305779,437238906989279457392,29322321073233449211]
  phase_lower := by decide +kernel
  phase_upper := by decide +kernel
  accepted := by decide +kernel

def leaf0067 : Leaf 80 where
  rectangle := ⟨(17/100),(19/100),(16/25),(513/800)⟩
  data := momentData0001
  roots := ![332261314602063349353,18686127097218367712,2104970306636601229196,437238906989279457392,29322321073233449211]
  phase_lower := by decide +kernel
  phase_upper := by decide +kernel
  accepted := by decide +kernel

def leaf0068 : Leaf 80 where
  rectangle := ⟨(17/100),(19/100),(513/800),(257/400)⟩
  data := momentData0001
  roots := ![376955978044232673889,19030692713403175593,2077470683834894137323,437238906989279457392,29322321073233449211]
  phase_lower := by decide +kernel
  phase_upper := by decide +kernel
  accepted := by decide +kernel

def leaf0069 : Leaf 80 where
  rectangle := ⟨(17/100),(19/100),(51/80),(511/800)⟩
  data := momentData0001
  roots := ![309218009509986998158,17994251519903075271,2159748152379943081082,437238906989279457392,29322321073233449211]
  phase_lower := by decide +kernel
  phase_upper := by decide +kernel
  accepted := by decide +kernel

def leaf0070 : Leaf 80 where
  rectangle := ⟨(17/100),(19/100),(511/800),(16/25)⟩
  data := momentData0001
  roots := ![288360490965225981647,18340644072589784624,2132396705443916702637,437238906989279457392,29322321073233449211]
  phase_lower := by decide +kernel
  phase_upper := by decide +kernel
  accepted := by decide +kernel

def leaf0071 : Leaf 80 where
  rectangle := ⟨(17/100),(19/100),(127/200),(509/800)⟩
  data := momentData0001
  roots := ![399885437386379679566,17298769756328627728,2214219255276554360106,437238906989279457392,29322321073233449211]
  phase_lower := by decide +kernel
  phase_upper := by decide +kernel
  accepted := by decide +kernel

def leaf0072 : Leaf 80 where
  rectangle := ⟨(17/100),(19/100),(509/800),(51/80)⟩
  data := momentData0001
  roots := ![354178153765652496131,17646957400402709739,2187022914776754860356,437238906989279457392,29322321073233449211]
  phase_lower := by decide +kernel
  phase_upper := by decide +kernel
  accepted := by decide +kernel

def leaf0073 : Leaf 80 where
  rectangle := ⟨(17/100),(19/100),(253/400),(507/800)⟩
  data := momentData0001
  roots := ![493548611537542264999,16599746469184438780,2268369698321040657945,437238906989279457392,29322321073233449211]
  phase_lower := by decide +kernel
  phase_upper := by decide +kernel
  accepted := by decide +kernel

def leaf0074 : Leaf 80 where
  rectangle := ⟨(17/100),(19/100),(507/800),(127/200)⟩
  data := momentData0001
  roots := ![446341659952155865855,16949696711048341761,2241335431934190194778,437238906989279457392,29322321073233449211]
  phase_lower := by decide +kernel
  phase_upper := by decide +kernel
  accepted := by decide +kernel

def leaf0075 : Leaf 80 where
  rectangle := ⟨(17/100),(19/100),(63/100),(101/160)⟩
  data := momentData0001
  roots := ![590221813773916782876,15897247621203847688,2322185492783418624338,437238906989279457392,29322321073233449211]
  phase_lower := by decide +kernel
  phase_upper := by decide +kernel
  accepted := by decide +kernel

def leaf0076 : Leaf 80 where
  rectangle := ⟨(17/100),(19/100),(101/160),(253/400)⟩
  data := momentData0001
  roots := ![541508072584368923955,16248927316737423610,2295320303630264151271,437238906989279457392,29322321073233449211]
  phase_lower := by decide +kernel
  phase_upper := by decide +kernel
  accepted := by decide +kernel

def leaf0077 : Leaf 80 where
  rectangle := ⟨(17/100),(19/100),(251/400),(503/800)⟩
  data := momentData0001
  roots := ![689919169733086530000,15191340479018767679,2375652581599063982346,437238906989279457392,29322321073233449211]
  phase_lower := by decide +kernel
  phase_upper := by decide +kernel
  accepted := by decide +kernel

def leaf0078 : Leaf 80 where
  rectangle := ⟨(17/100),(19/100),(503/800),(63/100)⟩
  data := momentData0001
  roots := ![639691595898590593449,15544715831689666329,2348963506538451824054,437238906989279457392,29322321073233449211]
  phase_lower := by decide +kernel
  phase_upper := by decide +kernel
  accepted := by decide +kernel

def leaf0079 : Leaf 80 where
  rectangle := ⟨(17/100),(19/100),(5/8),(501/800)⟩
  data := momentData0001
  roots := ![792654644765286481806,14482093616708955217,2428756842846383196362,437238906989279457392,29322321073233449211]
  phase_lower := by decide +kernel
  phase_upper := by decide +kernel
  accepted := by decide +kernel

def leaf0080 : Leaf 80 where
  rectangle := ⟨(17/100),(19/100),(501/800),(251/400)⟩
  data := momentData0001
  roots := ![740906275905058404968,14837130175836616424,2402250950725444398354,437238906989279457392,29322321073233449211]
  phase_lower := by decide +kernel
  phase_upper := by decide +kernel
  accepted := by decide +kernel

def leaf0081 : Leaf 80 where
  rectangle := ⟨(17/100),(19/100),(249/400),(499/800)⟩
  data := momentData0001
  roots := ![898442039786828291911,13769576919038618903,2481484093312405988819,437238906989279457392,29322321073233449211]
  phase_lower := by decide +kernel
  phase_upper := by decide +kernel
  accepted := by decide +kernel

def leaf0082 : Leaf 80 where
  rectangle := ⟨(17/100),(19/100),(499/800),(5/8)⟩
  data := momentData0001
  roots := ![845165996257352960316,14126239578215506700,2455168483172759363188,437238906989279457392,29322321073233449211]
  phase_lower := by decide +kernel
  phase_upper := by decide +kernel
  accepted := by decide +kernel

def leaf0083 : Leaf 80 where
  rectangle := ⟨(17/100),(19/100),(31/50),(497/800)⟩
  data := momentData0001
  roots := ![1007294987101956286006,13053861584373062385,2533820092146451104020,437238906989279457392,29322321073233449211]
  phase_lower := by decide +kernel
  phase_upper := by decide +kernel
  accepted := by decide +kernel

def leaf0084 : Leaf 80 where
  rectangle := ⟨(17/100),(19/100),(497/800),(249/400)⟩
  data := momentData0001
  roots := ![952484474089972565236,13412114580046796765,2507701891386353451560,437238906989279457392,29322321073233449211]
  phase_lower := by decide +kernel
  phase_upper := by decide +kernel
  accepted := by decide +kernel

def leaf0085 : Leaf 80 where
  rectangle := ⟨(17/100),(19/100),(247/400),(99/160)⟩
  data := momentData0001
  roots := ![1119226946193671963725,12335020127268034515,2585750544601971642479,437238906989279457392,29322321073233449211]
  phase_lower := by decide +kernel
  phase_upper := by decide +kernel
  accepted := by decide +kernel

def leaf0086 : Leaf 80 where
  rectangle := ⟨(17/100),(19/100),(99/160),(31/50)⟩
  data := momentData0001
  roots := ![1062875255824604958902,12694827037488086614,2559836907094367828759,437238906989279457392,29322321073233449211]
  phase_lower := by decide +kernel
  phase_upper := by decide +kernel
  accepted := by decide +kernel

def leaf0087 : Leaf 80 where
  rectangle := ⟨(17/100),(19/100),(123/200),(493/800)⟩
  data := momentData0001
  roots := ![1234251199484085883086,11613126380724442210,2637261105866638935433,437238906989279457392,29322321073233449211]
  phase_lower := by decide +kernel
  phase_upper := by decide +kernel
  accepted := by decide +kernel

def leaf0088 : Leaf 80 where
  rectangle := ⟨(17/100),(19/100),(493/800),(247/400)⟩
  data := momentData0001
  roots := ![1176351712945644302939,11974450124057067161,2611559210033088335138,437238906989279457392,29322321073233449211]
  phase_lower := by decide +kernel
  phase_upper := by decide +kernel
  accepted := by decide +kernel

def leaf0089 : Leaf 80 where
  rectangle := ⟨(17/100),(19/100),(49/80),(491/800)⟩
  data := momentData0001
  roots := ![1352380848064877411067,10888255498101067199,2688337384980675296841,437238906989279457392,29322321073233449211]
  phase_lower := by decide +kernel
  phase_upper := by decide +kernel
  accepted := by decide +kernel

def leaf0090 : Leaf 80 where
  rectangle := ⟨(17/100),(19/100),(491/800),(123/200)⟩
  data := momentData0001
  roots := ![1292927037745523078376,11251058332716155668,2662854431821155596646,437238906989279457392,29322321073233449211]
  phase_lower := by decide +kernel
  phase_upper := by decide +kernel
  accepted := by decide +kernel

def leaf0091 : Leaf 80 where
  rectangle := ⟨(17/100),(19/100),(61/100),(489/800)⟩
  data := momentData0001
  roots := ![1473628807398464675822,10160483954677917107,2738964948843396080259,437238906989279457392,29322321073233449211]
  phase_lower := by decide +kernel
  phase_upper := by decide +kernel
  accepted := by decide +kernel

def leaf0092 : Leaf 80 where
  rectangle := ⟨(17/100),(19/100),(489/800),(49/80)⟩
  data := momentData0001
  roots := ![1412614239040450269999,10524727477611451367,2713708159922010545076,437238906989279457392,29322321073233449211]
  phase_lower := by decide +kernel
  phase_upper := by decide +kernel
  accepted := by decide +kernel

def leaf0093 : Leaf 80 where
  rectangle := ⟨(17/100),(19/100),(243/400),(487/800)⟩
  data := momentData0001
  roots := ![1598007802990509145898,9429889548862834307,2789129326307870282809,437238906989279457392,29322321073233449211]
  phase_lower := by decide +kernel
  phase_upper := by decide +kernel
  accepted := by decide +kernel

def leaf0094 : Leaf 80 where
  rectangle := ⟨(17/100),(19/100),(487/800),(61/100)⟩
  data := momentData0001
  roots := ![1535426137857169189145,9795534695458637806,2764105941694510341994,437238906989279457392,29322321073233449211]
  phase_lower := by decide +kernel
  phase_upper := by decide +kernel
  accepted := by decide +kernel

def leaf0095 : Leaf 80 where
  rectangle := ⟨(17/100),(19/100),(121/200),(97/160)⟩
  data := momentData0001
  roots := ![1725530366034401584040,8696551403033982727,2838816012363556481614,437238906989279457392,29322321073233449211]
  phase_lower := by decide +kernel
  phase_upper := by decide +kernel
  accepted := by decide +kernel

def leaf0096 : Leaf 80 where
  rectangle := ⟨(17/100),(19/100),(97/160),(243/400)⟩
  data := momentData0001
  roots := ![1661375363091370492699,9063558446568453195,2814033288531597878889,437238906989279457392,29322321073233449211]
  phase_lower := by decide +kernel
  phase_upper := by decide +kernel
  accepted := by decide +kernel

def leaf0097 : Leaf 80 where
  rectangle := ⟨(17/100),(9/50),(241/400),(483/800)⟩
  data := momentData0001
  roots := ![892973674441581223597,-714859272175876785,2887977018145325754863,437238856754026700650,29322320623033237515]
  phase_lower := by decide +kernel
  phase_upper := by decide +kernel
  accepted := by decide +kernel

def leaf0098 : Leaf 80 where
  rectangle := ⟨(9/50),(19/100),(241/400),(483/800)⟩
  data := momentData0001
  roots := ![1806100032391495884239,4200261042532582819,2887901315980413416541,437238847992587734584,29322321073232294802]
  phase_lower := by decide +kernel
  phase_upper := by decide +kernel
  accepted := by decide +kernel

def leaf0099 : Leaf 80 where
  rectangle := ⟨(17/100),(9/50),(483/800),(121/200)⟩
  data := momentData0001
  roots := ![826271837889355770295,-676344408531409373,2863442849697065475907,437238856754026700650,29322320623033237515]
  phase_lower := by decide +kernel
  phase_upper := by decide +kernel
  accepted := by decide +kernel

def leaf0100 : Leaf 80 where
  rectangle := ⟨(9/50),(19/100),(483/800),(121/200)⟩
  data := momentData0001
  roots := ![1740105659874039981892,4394255878079153485,2863366458931473122387,437238847992587734584,29322321073232294802]
  phase_lower := by decide +kernel
  phase_upper := by decide +kernel
  accepted := by decide +kernel

def leaf0101 : Leaf 80 where
  rectangle := ⟨(17/100),(9/50),(3/5),(481/800)⟩
  data := momentData0001
  roots := ![1028797040825978248621,-791949357574587026,2936663447918243496713,437238856754026700650,29322320623033237515]
  phase_lower := by decide +kernel
  phase_upper := by decide +kernel
  accepted := by decide +kernel

def leaf0102 : Leaf 80 where
  rectangle := ⟨(9/50),(19/100),(3/5),(481/800)⟩
  data := momentData0001
  roots := ![1940469187378890441489,3811256360513260405,2936589137437392874236,437238847992587734584,29322321073232294802]
  phase_lower := by decide +kernel
  phase_upper := by decide +kernel
  accepted := by decide +kernel

def leaf0103 : Leaf 80 where
  rectangle := ⟨(17/100),(9/50),(481/800),(241/400)⟩
  data := momentData0001
  roots := ![960481566505766932869,-753394667225726211,2912384491550753264992,437238856754026700650,29322320623033237515]
  phase_lower := by decide +kernel
  phase_upper := by decide +kernel
  accepted := by decide +kernel

def leaf0104 : Leaf 80 where
  rectangle := ⟨(9/50),(19/100),(481/800),(241/400)⟩
  data := momentData0001
  roots := ![1872887376365206423711,4005926053956080570,2912309482822005433706,437238847992587734584,29322321073232294802]
  phase_lower := by decide +kernel
  phase_upper := by decide +kernel
  accepted := by decide +kernel

end Erdos513.Certificates.ArithmeticA7Data
