import Erdos513.Certificates.ArithmeticA3Moments00

/- Original A3 integer rows with proposed endpoint enclosures. All proof
fields below are checked in the Lean kernel; no external computation is trusted. -/
set_option maxHeartbeats 0
set_option maxRecDepth 300000
set_option Elab.async false

namespace Erdos513.Certificates.ArithmeticA3Data
open ArithmeticA3Certificate ArithmeticRows EndpointInterval
open ArithmeticA2Certificate (MomentData)

def leaf0000 : Leaf 80 where
  rectangle := ⟨(3/100),(1/25),(9/16),(3/5)⟩
  data := momentData0002
  roots := ![67767707244046459777,3195219946648935567,34244558056672517151047,70581100273912179594558,88889991572629981532588]
  phase_lower := by decide +kernel
  phase_upper := by decide +kernel
  accepted := by decide +kernel

def leaf0001 : Leaf 80 where
  rectangle := ⟨(3/100),(1/25),(21/40),(9/16)⟩
  data := momentData0002
  roots := ![67767707244046459777,3195219946648935567,34244558056672517151047,70581100273912179594558,88889991572629981532588]
  phase_lower := by decide +kernel
  phase_upper := by decide +kernel
  accepted := by decide +kernel

def leaf0002 : Leaf 80 where
  rectangle := ⟨(1/50),(3/100),(9/16),(3/5)⟩
  data := momentData0002
  roots := ![46501000108008359773,2406689498321788929,34244537133841904999042,70581100372259519585841,88889991569727021504968]
  phase_lower := by decide +kernel
  phase_upper := by decide +kernel
  accepted := by decide +kernel

def leaf0003 : Leaf 80 where
  rectangle := ⟨(1/50),(3/100),(21/40),(9/16)⟩
  data := momentData0002
  roots := ![46501000108008359773,2406689498321788929,34244537133841904999042,70581100372259519585841,88889991569727021504968]
  phase_lower := by decide +kernel
  phase_upper := by decide +kernel
  accepted := by decide +kernel

def leaf0004 : Leaf 80 where
  rectangle := ⟨(3/100),(1/25),(39/80),(21/40)⟩
  data := momentData0003
  roots := ![63462571468187437848,3599498453130767900,30940188751917476458052,75051097284879557141937,90424010097690779559865]
  phase_lower := by decide +kernel
  phase_upper := by decide +kernel
  accepted := by decide +kernel

def leaf0005 : Leaf 80 where
  rectangle := ⟨(3/100),(1/25),(9/20),(39/80)⟩
  data := momentData0003
  roots := ![63462571468187437848,3599498453130767900,30940188751917476458052,75051097284879557141937,90424010097690779559865]
  phase_lower := by decide +kernel
  phase_upper := by decide +kernel
  accepted := by decide +kernel

def leaf0006 : Leaf 80 where
  rectangle := ⟨(1/50),(3/100),(39/80),(21/40)⟩
  data := momentData0003
  roots := ![44124348365756791426,1993811084315970408,30940130330722256572973,75051097319895889916011,90424010097674559888118]
  phase_lower := by decide +kernel
  phase_upper := by decide +kernel
  accepted := by decide +kernel

def leaf0007 : Leaf 80 where
  rectangle := ⟨(1/50),(3/100),(9/20),(39/80)⟩
  data := momentData0003
  roots := ![44124348365756791426,1993811084315970408,30940130330722256572973,75051097319895889916011,90424010097674559888118]
  phase_lower := by decide +kernel
  phase_upper := by decide +kernel
  accepted := by decide +kernel

def leaf0008 : Leaf 80 where
  rectangle := ⟨(1/100),(1/50),(9/16),(3/5)⟩
  data := momentData0004
  roots := ![26820975017106153014,876958651284885120,32069783825952999533451,73163624328068267292552,89655854080171180865232]
  phase_lower := by decide +kernel
  phase_upper := by decide +kernel
  accepted := by decide +kernel

def leaf0009 : Leaf 80 where
  rectangle := ⟨(1/100),(1/50),(21/40),(9/16)⟩
  data := momentData0004
  roots := ![26820975017106153014,876958651284885120,32069783825952999533451,73163624328068267292552,89655854080171180865232]
  phase_lower := by decide +kernel
  phase_upper := by decide +kernel
  accepted := by decide +kernel

def leaf0010 : Leaf 80 where
  rectangle := ⟨0,(1/100),(9/16),(3/5)⟩
  data := momentData0004
  roots := ![9181624168793893372,282240385087873956,32069781996540449992375,73163624326093251081624,89655854080113683094601]
  phase_lower := by decide +kernel
  phase_upper := by decide +kernel
  accepted := by decide +kernel

def leaf0011 : Leaf 80 where
  rectangle := ⟨0,(1/100),(21/40),(9/16)⟩
  data := momentData0004
  roots := ![9181624168793893372,282240385087873956,32069781996540449992375,73163624326093251081624,89655854080113683094601]
  phase_lower := by decide +kernel
  phase_upper := by decide +kernel
  accepted := by decide +kernel

def leaf0012 : Leaf 80 where
  rectangle := ⟨(1/100),(1/50),(39/80),(21/40)⟩
  data := momentData0005
  roots := ![25320271523467993169,977691883017403418,33276937689962167311893,71521327928131121638318,88977710062362184528921]
  phase_lower := by decide +kernel
  phase_upper := by decide +kernel
  accepted := by decide +kernel

def leaf0013 : Leaf 80 where
  rectangle := ⟨(1/100),(1/50),(9/20),(39/80)⟩
  data := momentData0005
  roots := ![25320271523467993169,977691883017403418,33276937689962167311893,71521327928131121638318,88977710062362184528921]
  phase_lower := by decide +kernel
  phase_upper := by decide +kernel
  accepted := by decide +kernel

def leaf0014 : Leaf 80 where
  rectangle := ⟨0,(1/100),(39/80),(21/40)⟩
  data := momentData0005
  roots := ![10181845184608943436,535251643596062355,33276933173731338559787,71521327927180570955440,88977710062345062220640]
  phase_lower := by decide +kernel
  phase_upper := by decide +kernel
  accepted := by decide +kernel

def leaf0015 : Leaf 80 where
  rectangle := ⟨0,(1/100),(9/20),(39/80)⟩
  data := momentData0005
  roots := ![10181845184608943436,535251643596062355,33276933173731338559787,71521327927180570955440,88977710062345062220640]
  phase_lower := by decide +kernel
  phase_upper := by decide +kernel
  accepted := by decide +kernel

def leaf0016 : Leaf 80 where
  rectangle := ⟨(3/100),(1/25),(33/80),(9/20)⟩
  data := momentData0007
  roots := ![56406281475973676902,3170041885502743888,27081311258391308091409,79786558986099864851362,91659815190917629184164]
  phase_lower := by decide +kernel
  phase_upper := by decide +kernel
  accepted := by decide +kernel

def leaf0017 : Leaf 80 where
  rectangle := ⟨(3/100),(1/25),(3/8),(33/80)⟩
  data := momentData0007
  roots := ![56406281475973676902,3170041885502743888,27081311258391308091409,79786558986099864851362,91659815190917629184164]
  phase_lower := by decide +kernel
  phase_upper := by decide +kernel
  accepted := by decide +kernel

def leaf0018 : Leaf 80 where
  rectangle := ⟨(1/50),(3/100),(33/80),(9/20)⟩
  data := momentData0007
  roots := ![42063910584883971673,2349886923329570714,27081257616052596635059,79786558670308831731388,91659815191173729292946]
  phase_lower := by decide +kernel
  phase_upper := by decide +kernel
  accepted := by decide +kernel

def leaf0019 : Leaf 80 where
  rectangle := ⟨(1/50),(3/100),(3/8),(33/80)⟩
  data := momentData0007
  roots := ![42063910584883971673,2349886923329570714,27081257616052596635059,79786558670308831731388,91659815191173729292946]
  phase_lower := by decide +kernel
  phase_upper := by decide +kernel
  accepted := by decide +kernel

def leaf0020 : Leaf 80 where
  rectangle := ⟨(3/100),(1/25),(27/80),(3/8)⟩
  data := momentData0008
  roots := ![51360007581694509946,3005501123738266772,24135511834780571906593,82193027515168658132384,92083523582000947510608]
  phase_lower := by decide +kernel
  phase_upper := by decide +kernel
  accepted := by decide +kernel

def leaf0021 : Leaf 80 where
  rectangle := ⟨(3/100),(1/25),(3/10),(27/80)⟩
  data := momentData0008
  roots := ![51360007581694509946,3005501123738266772,24135511834780571906593,82193027515168658132384,92083523582000947510608]
  phase_lower := by decide +kernel
  phase_upper := by decide +kernel
  accepted := by decide +kernel

def leaf0022 : Leaf 80 where
  rectangle := ⟨(1/50),(3/100),(27/80),(3/8)⟩
  data := momentData0008
  roots := ![37897381772529521584,2317905818979667297,24135491252272987053095,82193026998150194371151,92083523580551286835228]
  phase_lower := by decide +kernel
  phase_upper := by decide +kernel
  accepted := by decide +kernel

def leaf0023 : Leaf 80 where
  rectangle := ⟨(1/50),(3/100),(3/10),(27/80)⟩
  data := momentData0008
  roots := ![37897381772529521584,2317905818979667297,24135491252272987053095,82193026998150194371151,92083523580551286835228]
  phase_lower := by decide +kernel
  phase_upper := by decide +kernel
  accepted := by decide +kernel

def leaf0024 : Leaf 80 where
  rectangle := ⟨(1/100),(1/50),(33/80),(9/20)⟩
  data := momentData0009
  roots := ![25475652845010497488,758332223065076705,30465621157345339691575,75009181250763777608354,90260225786563756554412]
  phase_lower := by decide +kernel
  phase_upper := by decide +kernel
  accepted := by decide +kernel

def leaf0025 : Leaf 80 where
  rectangle := ⟨(1/100),(1/50),(3/8),(33/80)⟩
  data := momentData0009
  roots := ![25475652845010497488,758332223065076705,30465621157345339691575,75009181250763777608354,90260225786563756554412]
  phase_lower := by decide +kernel
  phase_upper := by decide +kernel
  accepted := by decide +kernel

def leaf0026 : Leaf 80 where
  rectangle := ⟨0,(1/100),(33/80),(9/20)⟩
  data := momentData0009
  roots := ![9389795193826078561,522930699379578073,30465615846306181963635,75009181240137412695022,90260225786564239340677]
  phase_lower := by decide +kernel
  phase_upper := by decide +kernel
  accepted := by decide +kernel

def leaf0027 : Leaf 80 where
  rectangle := ⟨0,(1/100),(3/8),(33/80)⟩
  data := momentData0009
  roots := ![9389795193826078561,522930699379578073,30465615846306181963635,75009181240137412695022,90260225786564239340677]
  phase_lower := by decide +kernel
  phase_upper := by decide +kernel
  accepted := by decide +kernel

def leaf0028 : Leaf 80 where
  rectangle := ⟨(1/100),(1/50),(27/80),(3/8)⟩
  data := momentData0010
  roots := ![24516279882987225366,706608032292522094,29370813591413910783702,77060691095337842050834,90718254670084406891648]
  phase_lower := by decide +kernel
  phase_upper := by decide +kernel
  accepted := by decide +kernel

def leaf0029 : Leaf 80 where
  rectangle := ⟨(1/100),(1/50),(3/10),(27/80)⟩
  data := momentData0010
  roots := ![24516279882987225366,706608032292522094,29370813591413910783702,77060691095337842050834,90718254670084406891648]
  phase_lower := by decide +kernel
  phase_upper := by decide +kernel
  accepted := by decide +kernel

def leaf0030 : Leaf 80 where
  rectangle := ⟨0,(1/100),(27/80),(3/8)⟩
  data := momentData0010
  roots := ![9686202343235393087,710435602675384662,29370810741406845383709,77060691076294055684908,90718254670051811729635]
  phase_lower := by decide +kernel
  phase_upper := by decide +kernel
  accepted := by decide +kernel

def leaf0031 : Leaf 80 where
  rectangle := ⟨0,(1/100),(3/10),(27/80)⟩
  data := momentData0010
  roots := ![9686202343235393087,710435602675384662,29370810741406845383709,77060691076294055684908,90718254670051811729635]
  phase_lower := by decide +kernel
  phase_upper := by decide +kernel
  accepted := by decide +kernel

def leaf0032 : Leaf 80 where
  rectangle := ⟨(3/100),(1/25),(21/80),(3/10)⟩
  data := momentData0011
  roots := ![85019850222316034096,5171232817858270447,20115396312031947249295,86691889790946534136539,92695042178488782248137]
  phase_lower := by decide +kernel
  phase_upper := by decide +kernel
  accepted := by decide +kernel

def leaf0033 : Leaf 80 where
  rectangle := ⟨(3/100),(1/25),(9/40),(21/80)⟩
  data := momentData0011
  roots := ![85019850222316034096,5171232817858270447,20115396312031947249295,86691889790946534136539,92695042178488782248137]
  phase_lower := by decide +kernel
  phase_upper := by decide +kernel
  accepted := by decide +kernel

def leaf0034 : Leaf 80 where
  rectangle := ⟨(1/50),(3/100),(21/80),(3/10)⟩
  data := momentData0011
  roots := ![35546444423867111104,1696932399907312156,20115419664615229937923,86691889781810465745572,92695042177565797324316]
  phase_lower := by decide +kernel
  phase_upper := by decide +kernel
  accepted := by decide +kernel

def leaf0035 : Leaf 80 where
  rectangle := ⟨(1/50),(3/100),(9/40),(21/80)⟩
  data := momentData0011
  roots := ![35546444423867111104,1696932399907312156,20115419664615229937923,86691889781810465745572,92695042177565797324316]
  phase_lower := by decide +kernel
  phase_upper := by decide +kernel
  accepted := by decide +kernel

def leaf0036 : Leaf 80 where
  rectangle := ⟨(1/50),(1/25),(3/20),(9/40)⟩
  data := momentData0012
  roots := ![43241306385044625159,3297735790458044173,13144182475802365231238,93889247426176761508455,92950046208589079431640]
  phase_lower := by decide +kernel
  phase_upper := by decide +kernel
  accepted := by decide +kernel

def leaf0037 : Leaf 80 where
  rectangle := ⟨(1/100),(1/50),(21/80),(3/10)⟩
  data := momentData0011
  roots := ![21566744791526768446,834319408559013028,20115425053091922317432,86691889765501285364355,92695042177369959854615]
  phase_lower := by decide +kernel
  phase_upper := by decide +kernel
  accepted := by decide +kernel

def leaf0038 : Leaf 80 where
  rectangle := ⟨(1/100),(1/50),(9/40),(21/80)⟩
  data := momentData0011
  roots := ![21566744791526768446,834319408559013028,20115425053091922317432,86691889765501285364355,92695042177369959854615]
  phase_lower := by decide +kernel
  phase_upper := by decide +kernel
  accepted := by decide +kernel

def leaf0039 : Leaf 80 where
  rectangle := ⟨0,(1/100),(21/80),(3/10)⟩
  data := momentData0013
  roots := ![8140860971608205185,252385742587708955,28664397465956952816958,76962356124542430672715,90730505744308069940474]
  phase_lower := by decide +kernel
  phase_upper := by decide +kernel
  accepted := by decide +kernel

def leaf0040 : Leaf 80 where
  rectangle := ⟨0,(1/100),(9/40),(21/80)⟩
  data := momentData0013
  roots := ![8140860971608205185,252385742587708955,28664397465956952816958,76962356124542430672715,90730505744308069940474]
  phase_lower := by decide +kernel
  phase_upper := by decide +kernel
  accepted := by decide +kernel

def leaf0041 : Leaf 80 where
  rectangle := ⟨(1/100),(1/50),(3/16),(9/40)⟩
  data := momentData0012
  roots := ![47793528710074008465,2559644797382707249,13144179107425811972432,93889247438589853242632,92950046208396712225666]
  phase_lower := by decide +kernel
  phase_upper := by decide +kernel
  accepted := by decide +kernel

def leaf0042 : Leaf 80 where
  rectangle := ⟨(1/100),(1/50),(3/20),(3/16)⟩
  data := momentData0012
  roots := ![47793528710074008465,2559644797382707249,13144179107425811972432,93889247438589853242632,92950046208396712225666]
  phase_lower := by decide +kernel
  phase_upper := by decide +kernel
  accepted := by decide +kernel

def leaf0043 : Leaf 80 where
  rectangle := ⟨0,(1/100),(3/16),(9/40)⟩
  data := momentData0012
  roots := ![53552255615729094187,2649004422498480965,13144178917131348460324,93889247439000487897753,92950046208393709758067]
  phase_lower := by decide +kernel
  phase_upper := by decide +kernel
  accepted := by decide +kernel

def leaf0044 : Leaf 80 where
  rectangle := ⟨0,(1/100),(3/20),(3/16)⟩
  data := momentData0012
  roots := ![53552255615729094187,2649004422498480965,13144178917131348460324,93889247439000487897753,92950046208393709758067]
  phase_lower := by decide +kernel
  phase_upper := by decide +kernel
  accepted := by decide +kernel

def leaf0045 : Leaf 80 where
  rectangle := ⟨(1/50),(1/25),0,(3/20)⟩
  data := momentData0014
  roots := ![77954141398868761334,4961002813179977313,13697253716664395015339,93284334737520042528171,92909235066367255938192]
  phase_lower := by decide +kernel
  phase_upper := by decide +kernel
  accepted := by decide +kernel

def leaf0046 : Leaf 80 where
  rectangle := ⟨0,(1/50),(3/40),(3/20)⟩
  data := momentData0014
  roots := ![26277162261864028507,959362377740809327,13697191457271480247966,93284334342158639713250,92909235065783067509322]
  phase_lower := by decide +kernel
  phase_upper := by decide +kernel
  accepted := by decide +kernel

def leaf0047 : Leaf 80 where
  rectangle := ⟨0,(1/50),0,(3/40)⟩
  data := momentData0014
  roots := ![26277162261864028507,959362377740809327,13697191457271480247966,93284334342158639713250,92909235065783067509322]
  phase_lower := by decide +kernel
  phase_upper := by decide +kernel
  accepted := by decide +kernel

def leaf0048 : Leaf 80 where
  rectangle := ⟨(7/100),(2/25),(9/16),(3/5)⟩
  data := momentData0018
  roots := ![85954625036037834734,9286404860032247595,44220360269106846676149,60572617774163835280278,84127848980435350286417]
  phase_lower := by decide +kernel
  phase_upper := by decide +kernel
  accepted := by decide +kernel

def leaf0049 : Leaf 80 where
  rectangle := ⟨(7/100),(2/25),(21/40),(9/16)⟩
  data := momentData0017
  roots := ![153056058268431653248,17016389454235552432,43353586819530932027016,60746706512514599778023,83854316010276920989739]
  phase_lower := by decide +kernel
  phase_upper := by decide +kernel
  accepted := by decide +kernel

def leaf0050 : Leaf 80 where
  rectangle := ⟨(3/50),(7/100),(9/16),(3/5)⟩
  data := momentData0018
  roots := ![221852670514882087378,21228797886465872098,44219997019353705136362,60572622040244467677882,84127848869031259336098]
  phase_lower := by decide +kernel
  phase_upper := by decide +kernel
  accepted := by decide +kernel

def leaf0051 : Leaf 80 where
  rectangle := ⟨(3/50),(7/100),(21/40),(9/16)⟩
  data := momentData0018
  roots := ![221852670514882087378,21228797886465872098,44219997019353705136362,60572622040244467677882,84127848869031259336098]
  phase_lower := by decide +kernel
  phase_upper := by decide +kernel
  accepted := by decide +kernel

def leaf0052 : Leaf 80 where
  rectangle := ⟨(7/100),(2/25),(39/80),(21/40)⟩
  data := momentData0019
  roots := ![133548702832406183045,16796664333991860190,33788395388212171186780,73010421572384034641619,89540287672148635563723]
  phase_lower := by decide +kernel
  phase_upper := by decide +kernel
  accepted := by decide +kernel

def leaf0053 : Leaf 80 where
  rectangle := ⟨(7/100),(2/25),(9/20),(39/80)⟩
  data := momentData0019
  roots := ![133548702832406183045,16796664333991860190,33788395388212171186780,73010421572384034641619,89540287672148635563723]
  phase_lower := by decide +kernel
  phase_upper := by decide +kernel
  accepted := by decide +kernel

def leaf0054 : Leaf 80 where
  rectangle := ⟨(3/50),(7/100),(39/80),(21/40)⟩
  data := momentData0019
  roots := ![116710224898245356902,12420796381644282458,33787806197410596102852,73010421289105681533830,89540287737497061331692]
  phase_lower := by decide +kernel
  phase_upper := by decide +kernel
  accepted := by decide +kernel

def leaf0055 : Leaf 80 where
  rectangle := ⟨(3/50),(7/100),(9/20),(39/80)⟩
  data := momentData0019
  roots := ![116710224898245356902,12420796381644282458,33787806197410596102852,73010421289105681533830,89540287737497061331692]
  phase_lower := by decide +kernel
  phase_upper := by decide +kernel
  accepted := by decide +kernel

def leaf0056 : Leaf 80 where
  rectangle := ⟨(1/20),(3/50),(9/16),(3/5)⟩
  data := momentData0020
  roots := ![111963034552685129788,9276454889086036650,39036691388433674195945,65657635613869018674161,86676948951568084465572]
  phase_lower := by decide +kernel
  phase_upper := by decide +kernel
  accepted := by decide +kernel

def leaf0057 : Leaf 80 where
  rectangle := ⟨(1/20),(3/50),(21/40),(9/16)⟩
  data := momentData0020
  roots := ![111963034552685129788,9276454889086036650,39036691388433674195945,65657635613869018674161,86676948951568084465572]
  phase_lower := by decide +kernel
  phase_upper := by decide +kernel
  accepted := by decide +kernel

def leaf0058 : Leaf 80 where
  rectangle := ⟨(1/25),(1/20),(9/16),(3/5)⟩
  data := momentData0020
  roots := ![90893626251309353531,6127232990602700686,39036554899257190116932,65657636715438539749201,86676948930377643793341]
  phase_lower := by decide +kernel
  phase_upper := by decide +kernel
  accepted := by decide +kernel

def leaf0059 : Leaf 80 where
  rectangle := ⟨(1/25),(1/20),(21/40),(9/16)⟩
  data := momentData0020
  roots := ![90893626251309353531,6127232990602700686,39036554899257190116932,65657636715438539749201,86676948930377643793341]
  phase_lower := by decide +kernel
  phase_upper := by decide +kernel
  accepted := by decide +kernel

def leaf0060 : Leaf 80 where
  rectangle := ⟨(1/20),(3/50),(39/80),(21/40)⟩
  data := momentData0021
  roots := ![99566145073006729149,9103277513836776972,31870655951037610815893,74665491001932329674271,90119406142706096914126]
  phase_lower := by decide +kernel
  phase_upper := by decide +kernel
  accepted := by decide +kernel

def leaf0061 : Leaf 80 where
  rectangle := ⟨(1/20),(3/50),(9/20),(39/80)⟩
  data := momentData0021
  roots := ![99566145073006729149,9103277513836776972,31870655951037610815893,74665491001932329674271,90119406142706096914126]
  phase_lower := by decide +kernel
  phase_upper := by decide +kernel
  accepted := by decide +kernel

def leaf0062 : Leaf 80 where
  rectangle := ⟨(1/25),(1/20),(39/80),(21/40)⟩
  data := momentData0021
  roots := ![80697904790042707588,5929662017334246767,31870418882248895868402,74665491224636407287122,90119406151261772607793]
  phase_lower := by decide +kernel
  phase_upper := by decide +kernel
  accepted := by decide +kernel

def leaf0063 : Leaf 80 where
  rectangle := ⟨(1/25),(1/20),(9/20),(39/80)⟩
  data := momentData0021
  roots := ![80697904790042707588,5929662017334246767,31870418882248895868402,74665491224636407287122,90119406151261772607793]
  phase_lower := by decide +kernel
  phase_upper := by decide +kernel
  accepted := by decide +kernel

end Erdos513.Certificates.ArithmeticA3Data
