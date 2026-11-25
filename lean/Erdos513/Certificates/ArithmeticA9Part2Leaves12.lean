import Erdos513.Certificates.ArithmeticA9Part2Moments

/- Original A9 rows, Howe--Huffman--Kohlmeyer--Kruer, Hexagon 2611.00583v1.
AI-assisted certificate generation. Every proof field is kernel checked;
the external arithmetic only proposes witnesses. -/
set_option maxHeartbeats 0
set_option maxRecDepth 300000
set_option Elab.async false

namespace Erdos513.Certificates.ArithmeticA9Part2Data
open ArithmeticWindowCertificate ArithmeticRows EndpointInterval
open ArithmeticGroupedMoments

def leaf0384 : Leaf 80 window where
  rectangle := ⟨(6663/25600),(2669/10240),(561/800),(281/400)⟩
  data := momentData0000
  roots := ![265389115339707869896,193375851012623183750,50351084431169264,21025595179064540,1532291649267917,1758557879358050775,41244502962387272]
  phase_lower := by decide +kernel
  phase_upper := by decide +kernel
  accepted := by decide +kernel

def leaf0385 : Leaf 80 window where
  rectangle := ⟨(6663/25600),(2669/10240),(7/10),(561/800)⟩
  data := momentData0000
  roots := ![304645997369091074586,217037164396396047601,50462606889278642,21025357405637810,1532291649267917,1758557879358050775,41244502962387272]
  phase_lower := by decide +kernel
  phase_upper := by decide +kernel
  accepted := by decide +kernel

def leaf0386 : Leaf 80 window where
  rectangle := ⟨(1661/6400),(6663/25600),(281/400),(141/200)⟩
  data := momentData0000
  roots := ![357990645628338285987,201625699418761783149,48067609012076020,21254650949265887,1532391450200814,1758557879356675869,41244502962387272]
  phase_lower := by decide +kernel
  phase_upper := by decide +kernel
  accepted := by decide +kernel

def leaf0387 : Leaf 80 window where
  rectangle := ⟨(13307/51200),(6663/25600),(561/800),(281/400)⟩
  data := momentData0000
  roots := ![234862176869841158745,194221330533216624575,46567676381963228,21025627698546769,1532341747781899,1758557879355300963,41244502962387272]
  phase_lower := by decide +kernel
  phase_upper := by decide +kernel
  accepted := by decide +kernel

def leaf0388 : Leaf 80 window where
  rectangle := ⟨(13307/51200),(6663/25600),(7/10),(561/800)⟩
  data := momentData0000
  roots := ![273927922154730620323,217873433392676264313,46639799092343903,21025380922970304,1532341747781899,1758557879355300963,41244502962387272]
  phase_lower := by decide +kernel
  phase_upper := by decide +kernel
  accepted := by decide +kernel

def leaf0389 : Leaf 80 window where
  rectangle := ⟨(1661/6400),(13307/51200),(561/800),(281/400)⟩
  data := momentData0000
  roots := ![204378677221968292907,195064396135318442086,42800409253617966,21025946360000634,1532391450200814,1758557879351863698,41244502962387272]
  phase_lower := by decide +kernel
  phase_upper := by decide +kernel
  accepted := by decide +kernel

def leaf0390 : Leaf 80 window where
  rectangle := ⟨(1661/6400),(13307/51200),(7/10),(561/800)⟩
  data := momentData0000
  roots := ![243253558242173683106,218707314726136639449,42833300585154159,21025690664691524,1532391450200814,1758557879351863698,41244502962387272]
  phase_lower := by decide +kernel
  phase_upper := by decide +kernel
  accepted := by decide +kernel

def leaf0391 : Leaf 80 window where
  rectangle := ⟨(3303/12800),(1661/6400),(143/200),(18/25)⟩
  data := momentData0000
  roots := ![898307156480269326892,323583995774558157632,44528204162717560,21712105257845119,1532587877319511,1758557879353926057,41244502962387272]
  phase_lower := by decide +kernel
  phase_upper := by decide +kernel
  accepted := by decide +kernel

def leaf0392 : Leaf 80 window where
  rectangle := ⟨(3303/12800),(1661/6400),(71/100),(143/200)⟩
  data := momentData0000
  roots := ![749013870322218190099,235212546567250648438,44209202164082384,21712978085710180,1532587877319511,1758557879353926057,41244502962387272]
  phase_lower := by decide +kernel
  phase_upper := by decide +kernel
  accepted := by decide +kernel

def leaf0393 : Leaf 80 window where
  rectangle := ⟨(821/3200),(3303/12800),(143/200),(18/25)⟩
  data := momentData0000
  roots := ![852629729955350651861,331173279595038551747,44159191583942210,21709392490433293,1532778363912277,1758557879342583083,41244502962387272]
  phase_lower := by decide +kernel
  phase_upper := by decide +kernel
  accepted := by decide +kernel

def leaf0394 : Leaf 80 window where
  rectangle := ⟨(821/3200),(3303/12800),(71/100),(143/200)⟩
  data := momentData0000
  roots := ![699985593610629047403,242762030805894612200,44173342218011864,21709706590630074,1532778363912277,1758557879342583083,41244502962387272]
  phase_lower := by decide +kernel
  phase_upper := by decide +kernel
  accepted := by decide +kernel

def leaf0395 : Leaf 80 window where
  rectangle := ⟨(3303/12800),(1661/6400),(141/200),(71/100)⟩
  data := momentData0000
  roots := ![611901591691811442773,218841024543591212830,43858111327053803,21712263692030450,1532587877319511,1758557879353926057,41244502962387272]
  phase_lower := by decide +kernel
  phase_upper := by decide +kernel
  accepted := by decide +kernel

def leaf0396 : Leaf 80 window where
  rectangle := ⟨(265/1024),(1661/6400),(281/400),(141/200)⟩
  data := momentData0000
  roots := ![297435435096033418885,203322748754891410774,40584530950472884,21254007049246694,1532490455771023,1758557879350832519,41244502962387272]
  phase_lower := by decide +kernel
  phase_upper := by decide +kernel
  accepted := by decide +kernel

def leaf0397 : Leaf 80 window where
  rectangle := ⟨(13269/51200),(1661/6400),(561/800),(281/400)⟩
  data := momentData0000
  roots := ![173938616396089272384,195905051269820907441,39049237073413447,21026546266802808,1532441151007707,1758557879349113887,41244502962387272]
  phase_lower := by decide +kernel
  phase_upper := by decide +kernel
  accepted := by decide +kernel

def leaf0398 : Leaf 80 window where
  rectangle := ⟨(13269/51200),(1661/6400),(7/10),(561/800)⟩
  data := momentData0000
  roots := ![212622905631420262937,219538811810193565967,39043064914638575,21026281733809179,1532441151007707,1758557879349113887,41244502962387272]
  phase_lower := by decide +kernel
  phase_upper := by decide +kernel
  accepted := by decide +kernel

def leaf0399 : Leaf 80 window where
  rectangle := ⟨(265/1024),(13269/51200),(561/800),(281/400)⟩
  data := momentData0000
  roots := ![143541994392204097174,196743299387616291791,35443023037549471,21027422567056952,1532490455771023,1758557879346364075,41244502962387272]
  phase_lower := by decide +kernel
  phase_upper := by decide +kernel
  accepted := by decide +kernel

def leaf0400 : Leaf 80 window where
  rectangle := ⟨(265/1024),(13269/51200),(7/10),(561/800)⟩
  data := momentData0000
  roots := ![182035964322470359818,220367928058263436826,35415403500506927,21027149278049182,1532490455771023,1758557879346364075,41244502962387272]
  phase_lower := by decide +kernel
  phase_upper := by decide +kernel
  accepted := by decide +kernel

def leaf0401 : Leaf 80 window where
  rectangle := ⟨(3303/12800),(265/1024),(281/400),(141/200)⟩
  data := momentData0000
  roots := ![237052706285585180060,205010068296831163744,34586753500699545,21254474928851324,1532587877319511,1758557879344989169,41244502962387272]
  phase_lower := by decide +kernel
  phase_upper := by decide +kernel
  accepted := by decide +kernel

def leaf0402 : Leaf 80 window where
  rectangle := ⟨(13231/51200),(265/1024),(561/800),(281/400)⟩
  data := momentData0000
  roots := ![113188811210312767278,197579143939596866300,32799683358955568,21028570453736077,1532538970109762,1758557879343614263,41244502962387272]
  phase_lower := by decide +kernel
  phase_upper := by decide +kernel
  accepted := by decide +kernel

def leaf0403 : Leaf 80 window where
  rectangle := ⟨(13231/51200),(265/1024),(7/10),(561/800)⟩
  data := momentData0000
  roots := ![151492734315323973745,221194666883762644989,32765571033813168,21028288489998303,1532538970109762,1758557879343614263,41244502962387272]
  phase_lower := by decide +kernel
  phase_upper := by decide +kernel
  accepted := by decide +kernel

def leaf0404 : Leaf 80 window where
  rectangle := ⟨(3303/12800),(13231/51200),(561/800),(281/400)⟩
  data := momentData0000
  roots := ![82879066850415282693,198412588376654902119,31482276854710044,21029985164808491,1532587877319511,1758557879340520725,41244502962387272]
  phase_lower := by decide +kernel
  phase_upper := by decide +kernel
  accepted := by decide +kernel

def leaf0405 : Leaf 80 window where
  rectangle := ⟨(3303/12800),(13231/51200),(7/10),(561/800)⟩
  data := momentData0000
  roots := ![120993215609981104721,222019031700107583415,31442517912932897,21029694607230417,1532587877319511,1758557879340520725,41244502962387272]
  phase_lower := by decide +kernel
  phase_upper := by decide +kernel
  accepted := by decide +kernel

def leaf0406 : Leaf 80 window where
  rectangle := ⟨(821/3200),(3303/12800),(141/200),(71/100)⟩
  data := momentData0000
  roots := ![559515113261182946090,222471315538542415608,44184448107024427,21708437963041848,1532778363912277,1758557879342583083,41244502962387272]
  phase_lower := by decide +kernel
  phase_upper := by decide +kernel
  accepted := by decide +kernel

def leaf0407 : Leaf 80 window where
  rectangle := ⟨(6587/25600),(3303/12800),(281/400),(141/200)⟩
  data := momentData0000
  roots := ![176842459196993569509,206687686016690228335,34809408019293416,21256016774550373,1532683715148331,1758557879339145819,41244502962387272]
  phase_lower := by decide +kernel
  phase_upper := by decide +kernel
  accepted := by decide +kernel

def leaf0408 : Leaf 80 window where
  rectangle := ⟨(13193/51200),(3303/12800),(561/800),(281/400)⟩
  data := momentData0000
  roots := ![52612761312511643422,199243636149682670405,31664787593682436,21031661983347651,1532635599785838,1758557879337770913,41244502962387272]
  phase_lower := by decide +kernel
  phase_upper := by decide +kernel
  accepted := by decide +kernel

def leaf0409 : Leaf 80 window where
  rectangle := ⟨(13193/51200),(3303/12800),(7/10),(561/800)⟩
  data := momentData0000
  roots := ![90537408206441752745,222841025920714645065,31621228276593433,21031362912416631,1532635599785838,1758557879337770913,41244502962387272]
  phase_lower := by decide +kernel
  phase_upper := by decide +kernel
  accepted := by decide +kernel

def leaf0410 : Leaf 80 window where
  rectangle := ⟨(6587/25600),(13193/51200),(7/10),(561/800)⟩
  data := momentData0000
  roots := ![60125312104705917816,223660652959000222900,34564692168238417,21033288733419636,1532683715148331,1758557879334677374,41244502962387272]
  phase_lower := by decide +kernel
  phase_upper := by decide +kernel
  accepted := by decide +kernel

def leaf0411 : Leaf 80 window where
  rectangle := ⟨(6587/25600),(13193/51200),(561/800),(281/400)⟩
  data := momentData0000
  roots := ![22389894596601849466,200072290709572442316,34563513097025643,21033596237626211,1532683715148331,1758557879334677374,41244502962387272]
  phase_lower := by decide +kernel
  phase_upper := by decide +kernel
  accepted := by decide +kernel

def leaf0412 : Leaf 80 window where
  rectangle := ⟨(821/3200),(6587/25600),(281/400),(141/200)⟩
  data := momentData0000
  roots := ![116804693830258587233,208355629886577790819,43454774945608524,21258595475568289,1532778363912277,1758557879333646195,41244502962387272]
  phase_lower := by decide +kernel
  phase_upper := by decide +kernel
  accepted := by decide +kernel

def leaf0413 : Leaf 80 window where
  rectangle := ⟨(2631/10240),(6587/25600),(7/10),(561/800)⟩
  data := momentData0000
  roots := ![29756927304773599935,224477916228380709876,38482778922270234,21035467443372567,1532731040260894,1758557879331927563,41244502962387272]
  phase_lower := by decide +kernel
  phase_upper := by decide +kernel
  accepted := by decide +kernel

def leaf0414 : Leaf 80 window where
  rectangle := ⟨(2631/10240),(6587/25600),(561/800),(281/400)⟩
  data := momentData0000
  roots := ![-4774230085450576915,200898555507216489007,38481997798949907,21035783301194609,1532731040260894,1758557879331927563,41244502962387272]
  phase_lower := by decide +kernel
  phase_upper := by decide +kernel
  accepted := by decide +kernel

def leaf0415 : Leaf 80 window where
  rectangle := ⟨(821/3200),(2631/10240),(7/10),(561/800)⟩
  data := momentData0000
  roots := ![-347973473346736033,225292819142272498959,43086343274057647,21037894460742704,1532778363912277,1758557879329521477,41244502962387272]
  phase_lower := by decide +kernel
  phase_upper := by decide +kernel
  accepted := by decide +kernel

end Erdos513.Certificates.ArithmeticA9Part2Data
