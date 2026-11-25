import Erdos513.Certificates.ArithmeticA4Moments01

/- Original A4 integer rows with proposed endpoint enclosures. All proof
fields below are checked in the Lean kernel; no external computation is trusted. -/
set_option maxHeartbeats 0
set_option maxRecDepth 300000
set_option Elab.async false

namespace Erdos513.Certificates.ArithmeticA4Data
open ArithmeticA4Certificate ArithmeticRows EndpointInterval
open ArithmeticA2Certificate (MomentData)

def leaf0128 : Leaf 80 where
  rectangle := ⟨(13/160),(7/80),(13/20),(27/40)⟩
  data := momentData0037
  roots := ![111977144200644311467,7573433997335998303895,58403462978945765748304,53952819730650677475502,62121465330385482702589]
  phase_lower := by decide +kernel
  phase_upper := by decide +kernel
  accepted := by decide +kernel

def leaf0129 : Leaf 80 where
  rectangle := ⟨(3/40),(13/160),(27/40),(7/10)⟩
  data := momentData0038
  roots := ![101289155826738056139,1796657731110303071269,57090953823549739820558,53182805023733086361926,62982710476148356932960]
  phase_lower := by decide +kernel
  phase_upper := by decide +kernel
  accepted := by decide +kernel

def leaf0130 : Leaf 80 where
  rectangle := ⟨(3/40),(13/160),(13/20),(27/40)⟩
  data := momentData0038
  roots := ![101659084525148589324,7320002543793336087821,57090953823549739820558,53182805023733086361926,62982710476148356932960]
  phase_lower := by decide +kernel
  phase_upper := by decide +kernel
  accepted := by decide +kernel

def leaf0131 : Leaf 80 where
  rectangle := ⟨(13/160),(7/80),(5/8),(13/20)⟩
  data := momentData0036
  roots := ![0,1465969496217114259136,49891422383970318937928,41358625614116442839108,61661535310545112669836]
  phase_lower := by decide +kernel
  phase_upper := by decide +kernel
  accepted := by decide +kernel

def leaf0132 : Leaf 80 where
  rectangle := ⟨(13/160),(7/80),(3/5),(5/8)⟩
  data := momentData0036
  roots := ![0,5891865609272063732454,49891422383970318937928,41358625614116442839108,61661535310545112669836]
  phase_lower := by decide +kernel
  phase_upper := by decide +kernel
  accepted := by decide +kernel

def leaf0133 : Leaf 80 where
  rectangle := ⟨(3/40),(13/160),(5/8),(13/20)⟩
  data := momentData0036
  roots := ![0,1450736070998092096546,49891562436097287767797,41358628695974537389275,61661534991234194821329]
  phase_lower := by decide +kernel
  phase_upper := by decide +kernel
  accepted := by decide +kernel

def leaf0134 : Leaf 80 where
  rectangle := ⟨(3/40),(13/160),(3/5),(5/8)⟩
  data := momentData0036
  roots := ![0,5876533575359133879867,49891562436097287767797,41358628695974537389275,61661534991234194821329]
  phase_lower := by decide +kernel
  phase_upper := by decide +kernel
  accepted := by decide +kernel

def leaf0135 : Leaf 80 where
  rectangle := ⟨(31/320),(1/10),(71/80),(9/10)⟩
  data := momentData0041
  roots := ![80690521185444353914,188239431703713625357,75867755656446979538818,73873788109898351658205,69265054829580547253009]
  phase_lower := by decide +kernel
  phase_upper := by decide +kernel
  accepted := by decide +kernel

def leaf0136 : Leaf 80 where
  rectangle := ⟨(31/320),(1/10),(7/8),(71/80)⟩
  data := momentData0041
  roots := ![83539432785106561607,3123268056996374963161,75867755656446979538818,73873788109898351658205,69265054829580547253009]
  phase_lower := by decide +kernel
  phase_upper := by decide +kernel
  accepted := by decide +kernel

def leaf0137 : Leaf 80 where
  rectangle := ⟨(3/32),(31/320),(71/80),(9/10)⟩
  data := momentData0041
  roots := ![89057438757761521423,193902684898803899045,75867508222419261696009,73873788434204947472530,69265055265517200287079]
  phase_lower := by decide +kernel
  phase_upper := by decide +kernel
  accepted := by decide +kernel

def leaf0138 : Leaf 80 where
  rectangle := ⟨(3/32),(31/320),(7/8),(71/80)⟩
  data := momentData0041
  roots := ![88493923506506730680,3128573320127166986130,75867508222419261696009,73873788434204947472530,69265055265517200287079]
  phase_lower := by decide +kernel
  phase_upper := by decide +kernel
  accepted := by decide +kernel

def leaf0139 : Leaf 80 where
  rectangle := ⟨(31/320),(1/10),(69/80),(7/8)⟩
  data := momentData0041
  roots := ![86359095935766851398,6093046127509499429740,75867755656446979538818,73873788109898351658205,69265054829580547253009]
  phase_lower := by decide +kernel
  phase_upper := by decide +kernel
  accepted := by decide +kernel

def leaf0140 : Leaf 80 where
  rectangle := ⟨(31/320),(1/10),(17/20),(69/80)⟩
  data := momentData0041
  roots := ![89145157084304230580,9092475504874217017664,75867755656446979538818,73873788109898351658205,69265054829580547253009]
  phase_lower := by decide +kernel
  phase_upper := by decide +kernel
  accepted := by decide +kernel

def leaf0141 : Leaf 80 where
  rectangle := ⟨(3/32),(31/320),(69/80),(7/8)⟩
  data := momentData0041
  roots := ![87853728380052148100,6097978823721269974678,75867508222419261696009,73873788434204947472530,69265055265517200287079]
  phase_lower := by decide +kernel
  phase_upper := by decide +kernel
  accepted := by decide +kernel

def leaf0142 : Leaf 80 where
  rectangle := ⟨(3/32),(31/320),(17/20),(69/80)⟩
  data := momentData0041
  roots := ![87134679375526496078,9097021309209290159522,75867508222419261696009,73873788434204947472530,69265055265517200287079]
  phase_lower := by decide +kernel
  phase_upper := by decide +kernel
  accepted := by decide +kernel

def leaf0143 : Leaf 80 where
  rectangle := ⟨(7/80),(3/32),(7/8),(9/10)⟩
  data := momentData0041
  roots := ![246742442678995376171,3337622209596883804054,75867283676560485127958,73873789119621929206715,69265055946602255103971]
  phase_lower := by decide +kernel
  phase_upper := by decide +kernel
  accepted := by decide +kernel

def leaf0144 : Leaf 80 where
  rectangle := ⟨(7/80),(3/32),(17/20),(69/80)⟩
  data := momentData0041
  roots := ![235936585304429054747,9108173518459085905799,75867283676560485127958,73873789119621929206715,69265055946602255103971]
  phase_lower := by decide +kernel
  phase_upper := by decide +kernel
  accepted := by decide +kernel

def leaf0145 : Leaf 80 where
  rectangle := ⟨(7/80),(3/32),(69/80),(7/8)⟩
  data := momentData0041
  roots := ![239766432842524389216,6109586015602480560995,75867283676560485127958,73873789119621929206715,69265055946602255103971]
  phase_lower := by decide +kernel
  phase_upper := by decide +kernel
  accepted := by decide +kernel

def leaf0146 : Leaf 80 where
  rectangle := ⟨(31/320),(1/10),(67/80),(17/20)⟩
  data := momentData0043
  roots := ![97285743628435886859,379389837528081531227,79657623972508557436496,74062406648618623582920,69974065769969765099511]
  phase_lower := by decide +kernel
  phase_upper := by decide +kernel
  accepted := by decide +kernel

def leaf0147 : Leaf 80 where
  rectangle := ⟨(31/320),(1/10),(33/40),(67/80)⟩
  data := momentData0043
  roots := ![99847980367387660660,3239066246494446572474,79657623972508557436496,74062406648618623582920,69974065769969765099511]
  phase_lower := by decide +kernel
  phase_upper := by decide +kernel
  accepted := by decide +kernel

def leaf0148 : Leaf 80 where
  rectangle := ⟨(3/32),(31/320),(67/80),(17/20)⟩
  data := momentData0043
  roots := ![82123704006796644625,382284703530244282387,79657491485584253611535,74062406384432585547906,69974066138692325509940]
  phase_lower := by decide +kernel
  phase_upper := by decide +kernel
  accepted := by decide +kernel

def leaf0149 : Leaf 80 where
  rectangle := ⟨(3/32),(31/320),(33/40),(67/80)⟩
  data := momentData0043
  roots := ![81302510924634028269,3241522706223523725813,79657491485584253611535,74062406384432585547906,69974066138692325509940]
  phase_lower := by decide +kernel
  phase_upper := by decide +kernel
  accepted := by decide +kernel

def leaf0150 : Leaf 80 where
  rectangle := ⟨(31/320),(1/10),(13/16),(33/40)⟩
  data := momentData0044
  roots := ![103475280143342196219,487630774533752712069,80018263386495284663056,73720243474755458989298,69638602548238993122182]
  phase_lower := by decide +kernel
  phase_upper := by decide +kernel
  accepted := by decide +kernel

def leaf0151 : Leaf 80 where
  rectangle := ⟨(31/320),(1/10),(4/5),(13/16)⟩
  data := momentData0044
  roots := ![105783303608860061425,3360394319157107563551,80018263386495284663056,73720243474755458989298,69638602548238993122182]
  phase_lower := by decide +kernel
  phase_upper := by decide +kernel
  accepted := by decide +kernel

def leaf0152 : Leaf 80 where
  rectangle := ⟨(3/32),(31/320),(13/16),(33/40)⟩
  data := momentData0044
  roots := ![75000730625196710771,488751596114021591822,80018208979808285024289,73720242777894858233074,69638602794386137804124]
  phase_lower := by decide +kernel
  phase_upper := by decide +kernel
  accepted := by decide +kernel

def leaf0153 : Leaf 80 where
  rectangle := ⟨(3/32),(31/320),(4/5),(13/16)⟩
  data := momentData0044
  roots := ![74084577514774804068,3361047822759355433785,80018208979808285024289,73720242777894858233074,69638602794386137804124]
  phase_lower := by decide +kernel
  phase_upper := by decide +kernel
  accepted := by decide +kernel

def leaf0154 : Leaf 80 where
  rectangle := ⟨(29/320),(3/32),(67/80),(17/20)⟩
  data := momentData0043
  roots := ![138343367527242454805,384984601903082772486,79657371200252100780532,74062406151601524754411,69974066450667474227244]
  phase_lower := by decide +kernel
  phase_upper := by decide +kernel
  accepted := by decide +kernel

def leaf0155 : Leaf 80 where
  rectangle := ⟨(29/320),(3/32),(33/40),(67/80)⟩
  data := momentData0043
  roots := ![134798608578270893972,3243811847523602642878,79657371200252100780532,74062406151601524754411,69974066450667474227244]
  phase_lower := by decide +kernel
  phase_upper := by decide +kernel
  accepted := by decide +kernel

def leaf0156 : Leaf 80 where
  rectangle := ⟨(7/80),(29/320),(33/40),(17/20)⟩
  data := momentData0043
  roots := ![192769243047821837340,3637295541399532763532,79657262343220692923426,74062405947250855160472,69974066713107516740045]
  phase_lower := by decide +kernel
  phase_upper := by decide +kernel
  accepted := by decide +kernel

def leaf0157 : Leaf 80 where
  rectangle := ⟨(29/320),(3/32),(13/16),(33/40)⟩
  data := momentData0044
  roots := ![118981629782623272128,489790016365433275692,80018159457346206688684,73720242165378584993271,69638603002322509252724]
  phase_lower := by decide +kernel
  phase_upper := by decide +kernel
  accepted := by decide +kernel

def leaf0158 : Leaf 80 where
  rectangle := ⟨(29/320),(3/32),(4/5),(13/16)⟩
  data := momentData0044
  roots := ![115169111565197253099,3361648420086942548119,80018159457346206688684,73720242165378584993271,69638603002322509252724]
  phase_lower := by decide +kernel
  phase_upper := by decide +kernel
  accepted := by decide +kernel

def leaf0159 : Leaf 80 where
  rectangle := ⟨(7/80),(29/320),(4/5),(33/40)⟩
  data := momentData0044
  roots := ![161634518315150613985,3863654542380904518553,80018114518029971152813,73720241629307449616882,69638603176946015173989]
  phase_lower := by decide +kernel
  phase_upper := by decide +kernel
  accepted := by decide +kernel

def leaf0160 : Leaf 80 where
  rectangle := ⟨(13/160),(7/80),(7/8),(9/10)⟩
  data := momentData0041
  roots := ![380394443922189637165,3345472458360425982417,75866897156779487759516,73873789476423750111879,69265056421854966975889]
  phase_lower := by decide +kernel
  phase_upper := by decide +kernel
  accepted := by decide +kernel

def leaf0161 : Leaf 80 where
  rectangle := ⟨(13/160),(7/80),(17/20),(7/8)⟩
  data := momentData0041
  roots := ![364754165671965685140,9373845621312348705948,75866897156779487759516,73873789476423750111879,69265056421854966975889]
  phase_lower := by decide +kernel
  phase_upper := by decide +kernel
  accepted := by decide +kernel

def leaf0162 : Leaf 80 where
  rectangle := ⟨(3/40),(13/160),(7/8),(9/10)⟩
  data := momentData0041
  roots := ![504014595988744083676,3352158123321233951646,75866585161038062267618,73873789734032220865749,69265056745497724610482]
  phase_lower := by decide +kernel
  phase_upper := by decide +kernel
  accepted := by decide +kernel

def leaf0163 : Leaf 80 where
  rectangle := ⟨(3/40),(13/160),(17/20),(7/8)⟩
  data := momentData0041
  roots := ![480283479846500837509,9379428727888487087921,75866585161038062267618,73873789734032220865749,69265056745497724610482]
  phase_lower := by decide +kernel
  phase_upper := by decide +kernel
  accepted := by decide +kernel

def leaf0164 : Leaf 80 where
  rectangle := ⟨(13/160),(7/80),(33/40),(17/20)⟩
  data := momentData0043
  roots := ![315932570333660158782,3644351494784744054860,79657168372505081317151,74062405862522648208678,69974067132104925413412]
  phase_lower := by decide +kernel
  phase_upper := by decide +kernel
  accepted := by decide +kernel

def leaf0165 : Leaf 80 where
  rectangle := ⟨(13/160),(7/80),(4/5),(33/40)⟩
  data := momentData0043
  roots := ![296757774616540857919,9540606988306555236040,79657168372505081317151,74062405862522648208678,69974067132104925413412]
  phase_lower := by decide +kernel
  phase_upper := by decide +kernel
  accepted := by decide +kernel

def leaf0166 : Leaf 80 where
  rectangle := ⟨(3/40),(13/160),(33/40),(17/20)⟩
  data := momentData0043
  roots := ![409658152334237806711,3646986674436198204500,79657000313709112716721,74062405547581169539447,69974067399814663688923]
  phase_lower := by decide +kernel
  phase_upper := by decide +kernel
  accepted := by decide +kernel

def leaf0167 : Leaf 80 where
  rectangle := ⟨(3/40),(13/160),(4/5),(33/40)⟩
  data := momentData0043
  roots := ![380869002767021025916,9541926013560678291690,79657000313709112716721,74062405547581169539447,69974067399814663688923]
  phase_lower := by decide +kernel
  phase_upper := by decide +kernel
  accepted := by decide +kernel

def leaf0168 : Leaf 80 where
  rectangle := ⟨(3/32),(1/10),(39/40),1⟩
  data := momentData0046
  roots := ![2248385734218154908678,31371591002356298883,82368159161106502742070,74607276580365871830770,72240202359681435501706]
  phase_lower := by decide +kernel
  phase_upper := by decide +kernel
  accepted := by decide +kernel

def leaf0169 : Leaf 80 where
  rectangle := ⟨(3/32),(1/10),(19/20),(39/40)⟩
  data := momentData0046
  roots := ![9506107818119251323,5896178770128563782597,82368159161106502742070,74607276580365871830770,72240202359681435501706]
  phase_lower := by decide +kernel
  phase_upper := by decide +kernel
  accepted := by decide +kernel

def leaf0170 : Leaf 80 where
  rectangle := ⟨(7/80),(3/32),(19/20),1⟩
  data := momentData0046
  roots := ![2453798954990972959624,5949436072284367964363,82367597626297686590176,74607281172160537303744,72240202247228272994123]
  phase_lower := by decide +kernel
  phase_upper := by decide +kernel
  accepted := by decide +kernel

def leaf0171 : Leaf 80 where
  rectangle := ⟨(31/320),(1/10),(15/16),(19/20)⟩
  data := momentData0047
  roots := ![58500135628127343369,32746794950083319337,75739351851686440487047,75875911361655388812332,70762164114920102862507]
  phase_lower := by decide +kernel
  phase_upper := by decide +kernel
  accepted := by decide +kernel

def leaf0172 : Leaf 80 where
  rectangle := ⟨(31/320),(1/10),(37/40),(15/16)⟩
  data := momentData0047
  roots := ![61428774490249792099,2906871016275538982882,75739351851686440487047,75875911361655388812332,70762164114920102862507]
  phase_lower := by decide +kernel
  phase_upper := by decide +kernel
  accepted := by decide +kernel

def leaf0173 : Leaf 80 where
  rectangle := ⟨(3/32),(31/320),(37/40),(19/20)⟩
  data := momentData0047
  roots := ![98328745227108882509,2952318425738173865996,75739021292880413558628,75875912074963389188212,70762164344224345795327]
  phase_lower := by decide +kernel
  phase_upper := by decide +kernel
  accepted := by decide +kernel

def leaf0174 : Leaf 80 where
  rectangle := ⟨(31/320),(1/10),(73/80),(37/40)⟩
  data := momentData0048
  roots := ![72446990865245653100,97432781848965109193,77484923741146516707645,75058140681332268169184,70601166067966819319444]
  phase_lower := by decide +kernel
  phase_upper := by decide +kernel
  accepted := by decide +kernel

def leaf0175 : Leaf 80 where
  rectangle := ⟨(31/320),(1/10),(9/10),(73/80)⟩
  data := momentData0048
  roots := ![75387633094992045960,2937558355146201705320,77484923741146516707645,75058140681332268169184,70601166067966819319444]
  phase_lower := by decide +kernel
  phase_upper := by decide +kernel
  accepted := by decide +kernel

def leaf0176 : Leaf 80 where
  rectangle := ⟨(3/32),(31/320),(9/10),(37/40)⟩
  data := momentData0048
  roots := ![99405989771552711617,3048671879109266386344,77484629081128579135096,75058141601595183805238,70601166447835186056035]
  phase_lower := by decide +kernel
  phase_upper := by decide +kernel
  accepted := by decide +kernel

def leaf0177 : Leaf 80 where
  rectangle := ⟨(7/80),(3/32),(37/40),(19/20)⟩
  data := momentData0045
  roots := ![101594601350985628912,5575004455035699307739,78708186702417039704497,76618100898865282242198,71714876941752138735433]
  phase_lower := by decide +kernel
  phase_upper := by decide +kernel
  accepted := by decide +kernel

def leaf0178 : Leaf 80 where
  rectangle := ⟨(7/80),(3/32),(9/10),(37/40)⟩
  data := momentData0045
  roots := ![112036821170865572329,11219609228354680109965,78708186702417039704497,76618100898865282242198,71714876941752138735433]
  phase_lower := by decide +kernel
  phase_upper := by decide +kernel
  accepted := by decide +kernel

def leaf0179 : Leaf 80 where
  rectangle := ⟨(3/40),(7/80),(19/20),1⟩
  data := momentData0046
  roots := ![2822588544252784738337,5977796284719006478097,82367137916852509088509,74607287161715662072045,72240202338285432922728]
  phase_lower := by decide +kernel
  phase_upper := by decide +kernel
  accepted := by decide +kernel

def leaf0180 : Leaf 80 where
  rectangle := ⟨(13/160),(7/80),(37/40),(19/20)⟩
  data := momentData0045
  roots := ![174234762987628269655,5588186848279550160290,78707647915066655052849,76618101392074904207251,71714877049629089800864]
  phase_lower := by decide +kernel
  phase_upper := by decide +kernel
  accepted := by decide +kernel

def leaf0181 : Leaf 80 where
  rectangle := ⟨(13/160),(7/80),(9/10),(37/40)⟩
  data := momentData0045
  roots := ![173072166875385617053,11232118056323051192132,78707647915066655052849,76618101392074904207251,71714877049629089800864]
  phase_lower := by decide +kernel
  phase_upper := by decide +kernel
  accepted := by decide +kernel

def leaf0182 : Leaf 80 where
  rectangle := ⟨(3/40),(13/160),(9/10),(19/20)⟩
  data := momentData0045
  roots := ![326782157100084645213,11390296776312055323438,78707213009263230267232,76618101754763800374958,71714877119183612409699]
  phase_lower := by decide +kernel
  phase_upper := by decide +kernel
  accepted := by decide +kernel

end Erdos513.Certificates.ArithmeticA4Data
