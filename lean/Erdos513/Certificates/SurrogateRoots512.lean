import Erdos513.Certificates.SurrogateRoots512Block00
import Erdos513.Certificates.SurrogateRoots512Block01
import Erdos513.Certificates.SurrogateRoots512Block02
import Erdos513.Certificates.SurrogateRoots512Block03
import Erdos513.Certificates.SurrogateRoots512Block04
import Erdos513.Certificates.SurrogateRoots512Block05
import Erdos513.Certificates.SurrogateRoots512Block06
import Erdos513.Certificates.SurrogateRoots512Block07
import Erdos513.Certificates.SurrogateRoots512Block08
import Erdos513.Certificates.SurrogateRoots512Block09
import Erdos513.Certificates.SurrogateRoots512Block10
import Erdos513.Certificates.SurrogateRoots512Block11
import Erdos513.Certificates.SurrogateRoots512Block12
import Erdos513.Certificates.SurrogateRoots512Block13
import Erdos513.Certificates.SurrogateRoots512Block14
import Erdos513.Certificates.SurrogateRoots512Block15
import Erdos513.Certificates.SurrogateRoots512Block16
import Erdos513.Certificates.SurrogateRoots512Block17
import Erdos513.Certificates.SurrogateRoots512Block18
import Erdos513.Certificates.SurrogateRoots512Block19
import Erdos513.Certificates.SurrogateRoots512Block20
import Erdos513.Certificates.SurrogateRoots512Block21
import Erdos513.Certificates.SurrogateRoots512Block22
import Erdos513.Certificates.SurrogateRoots512Block23
import Erdos513.Certificates.SurrogateRoots512Block24
import Erdos513.Certificates.SurrogateRoots512Block25
import Erdos513.Certificates.SurrogateRoots512Block26
import Erdos513.Certificates.SurrogateRoots512Block27
import Erdos513.Certificates.SurrogateRoots512Block28
import Erdos513.Certificates.SurrogateRoots512Block29
import Erdos513.Certificates.SurrogateRoots512Block30
import Erdos513.Certificates.SurrogateRoots512Block31

namespace Erdos513.Certificates.SurrogateRoots512
open SurrogateSamples IntervalKernel IntervalKernel.Annotated
set_option maxRecDepth 400000
set_option maxHeartbeats 0

theorem block_cover (P : ZMod 512 → Prop)
    (h : ∀ b : Fin 32, ∀ t : Fin 16,P ((16*b.val+t.val:ℕ):ZMod 512)) (j : ZMod 512) : P j := by
  have hj := ZMod.val_lt j
  let b : Fin 32 := ⟨j.val/16,by omega⟩
  let t : Fin 16 := ⟨j.val%16,by omega⟩
  have he : ((16*b.val+t.val:ℕ):ZMod 512)=j := by
    have hn : 16*b.val+t.val=j.val := by dsimp [b,t]; omega
    rw [hn]
    exact ZMod.natCast_zmod_val j
  exact he ▸ h b t

theorem roots_checked (j : ZMod 512) : gridRoot 40 48 j=points j := by
  refine block_cover (fun j => gridRoot 40 48 j=points j) ?_ j
  intro b t
  fin_cases b
  · exact checked00 t
  · exact checked01 t
  · exact checked02 t
  · exact checked03 t
  · exact checked04 t
  · exact checked05 t
  · exact checked06 t
  · exact checked07 t
  · exact checked08 t
  · exact checked09 t
  · exact checked10 t
  · exact checked11 t
  · exact checked12 t
  · exact checked13 t
  · exact checked14 t
  · exact checked15 t
  · exact checked16 t
  · exact checked17 t
  · exact checked18 t
  · exact checked19 t
  · exact checked20 t
  · exact checked21 t
  · exact checked22 t
  · exact checked23 t
  · exact checked24 t
  · exact checked25 t
  · exact checked26 t
  · exact checked27 t
  · exact checked28 t
  · exact checked29 t
  · exact checked30 t
  · exact checked31 t

theorem errors_checked (j : ZMod 512) : gridRootError 40 48 j≤(1/(2:ℚ)^37) := by
  refine block_cover (fun j => gridRootError 40 48 j≤(1/(2:ℚ)^37)) ?_ j
  intro b t
  fin_cases b
  · exact error00 t
  · exact error01 t
  · exact error02 t
  · exact error03 t
  · exact error04 t
  · exact error05 t
  · exact error06 t
  · exact error07 t
  · exact error08 t
  · exact error09 t
  · exact error10 t
  · exact error11 t
  · exact error12 t
  · exact error13 t
  · exact error14 t
  · exact error15 t
  · exact error16 t
  · exact error17 t
  · exact error18 t
  · exact error19 t
  · exact error20 t
  · exact error21 t
  · exact error22 t
  · exact error23 t
  · exact error24 t
  · exact error25 t
  · exact error26 t
  · exact error27 t
  · exact error28 t
  · exact error29 t
  · exact error30 t
  · exact error31 t

theorem root_error (j : ZMod 512) :
    ‖(ZMod.stdAddChar j:ℂ)-(roots j).toC/(2:ℂ)^40‖≤(1/(2:ℝ)^37) := by
  have h := (gridRoot_error 40 48 phase_checked j).trans
    ((Rat.cast_le (K:=ℝ)).mpr (errors_checked j))
  rw [roots_checked] at h
  have he : pointValue (points j)=(roots j).toC/(2:ℂ)^40 := by
    norm_num [points,pointValue,GI.toC,Complex.ext_iff,Complex.div_re,Complex.div_im]
  rw [he] at h
  simpa only [Rat.cast_div,Rat.cast_pow,Rat.cast_ofNat,Rat.cast_one] using h

end Erdos513.Certificates.SurrogateRoots512
