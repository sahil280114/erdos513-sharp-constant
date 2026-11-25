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

def leaf0128 : Leaf 80 window where
  rectangle := ⟨(493/1600),(1233/4000),(8241/12800),(82473/128000)⟩
  data := momentData0000
  roots := ![202197722102132774377,66281795669736186661,11211628267087433249,-11862592781775,150131805698826,2063177007428675682,75202249177579158,567973056124520]
  phase_lower := by decide +kernel
  phase_upper := by decide +kernel
  accepted := by decide +kernel

def leaf0129 : Leaf 80 window where
  rectangle := ⟨(77/250),(493/1600),(82473/128000),(10317/16000)⟩
  data := momentData0000
  roots := ![194342054576112976130,65079815726923927718,10918660618943346239,-12453647334390,150095616522147,2063177007439222846,75202249177579158,567973056124520]
  phase_lower := by decide +kernel
  phase_upper := by decide +kernel
  accepted := by decide +kernel

def leaf0130 : Leaf 80 window where
  rectangle := ⟨(77/250),(493/1600),(8241/12800),(82473/128000)⟩
  data := momentData0000
  roots := ![199578942243085024098,66765288281684638304,11202638730247445447,-12215193268077,150094179121898,2063177007439222846,75202249177579158,567973056124520]
  phase_lower := by decide +kernel
  phase_upper := by decide +kernel
  accepted := by decide +kernel

def leaf0131 : Leaf 80 window where
  rectangle := ⟨(493/1600),(1233/4000),(82347/128000),(8241/12800)⟩
  data := momentData0000
  roots := ![207508359797097268926,67977326931168245555,11496819357899003323,-11626251077363,150130341036773,2063177007428675682,75202249177579158,567973056124520]
  phase_lower := by decide +kernel
  phase_upper := by decide +kernel
  accepted := by decide +kernel

def leaf0132 : Leaf 80 window where
  rectangle := ⟨(493/1600),(1233/4000),(20571/32000),(82347/128000)⟩
  data := momentData0000
  roots := ![212871760180851312397,69683307111345652108,11783201069213022844,-11389659755330,150128848852557,2063177007428675682,75202249177579158,567973056124520]
  phase_lower := by decide +kernel
  phase_upper := by decide +kernel
  accepted := by decide +kernel

def leaf0133 : Leaf 80 window where
  rectangle := ⟨(77/250),(493/1600),(82347/128000),(8241/12800)⟩
  data := momentData0000
  roots := ![204868530567876186992,68461202087603535050,11487808285606471623,-11976481568062,150092714255220,2063177007439222846,75202249177579158,567973056124520]
  phase_lower := by decide +kernel
  phase_upper := by decide +kernel
  accepted := by decide +kernel

def leaf0134 : Leaf 80 window where
  rectangle := ⟨(4929/16000),(493/1600),(20571/32000),(164631/256000)⟩
  data := momentData0000
  roots := ![196958274252514673082,67910571319256067409,11615864267282147995,-11979207473080,149671245485020,2063177007433656287,75202249177579158,567973056124520]
  phase_lower := by decide +kernel
  phase_upper := by decide +kernel
  accepted := by decide +kernel

def leaf0135 : Leaf 80 window where
  rectangle := ⟨(4929/16000),(493/1600),(164631/256000),(82347/128000)⟩
  data := momentData0000
  roots := ![194277188767415363418,67056076118054193215,11472502626944992064,-12098229363465,149671624985454,2063177007433656287,75202249177579158,567973056124520]
  phase_lower := by decide +kernel
  phase_upper := by decide +kernel
  accepted := by decide +kernel

def leaf0136 : Leaf 80 window where
  rectangle := ⟨(77/250),(4929/16000),(20571/32000),(82347/128000)⟩
  data := momentData0002
  roots := ![15272870768739959967145,373326463620057051,1105617467612215836,2511403009919886,26738067744713726502,85514865858802,85876477235030941,1355025300590409]
  phase_lower := by decide +kernel
  phase_upper := by decide +kernel
  accepted := by decide +kernel

def leaf0137 : Leaf 80 window where
  rectangle := ⟨(77/250),(617/2000),(5127/8000),(20571/32000)⟩
  data := momentData0002
  roots := ![15316117653556085612348,2748699920843237200,5781377085168318843,2695350560640322,27200899283119383214,85514865858802,85876477235030941,1355025300590409]
  phase_lower := by decide +kernel
  phase_upper := by decide +kernel
  accepted := by decide +kernel

def leaf0138 : Leaf 80 window where
  rectangle := ⟨(77/250),(617/2000),(633/1000),(5127/8000)⟩
  data := momentData0002
  roots := ![15487678694919644556886,2768701817357525017,24636605120260134502,2825318848943779,29070348540844156106,85514865858802,85876477235030941,1355025300590409]
  phase_lower := by decide +kernel
  phase_upper := by decide +kernel
  accepted := by decide +kernel

end Erdos513.Certificates.ArithmeticA11Part0Data
