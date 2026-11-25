/- Exact rational geometry for the remaining arithmetic windows.
Howe--Huffman--Kohlmeyer--Kruer, Hexagon 2611.00583v1.
Prepared with AI assistance. -/
import Erdos513.Certificates.ArithmeticWindowIntervals

namespace Erdos513.Certificates.ArithmeticWindowParameters
open ArithmeticRows ArithmeticSectorSupport
open Erdos513.ArithmeticWindow Erdos513.ArithmeticWindow.Window
set_option maxHeartbeats 0
set_option maxRecDepth 300000

def crossCheck (a b : ℚ) (N : ℕ) : Bool :=
  decide (∀ j : Fin N,0<RationalComplex.cross
    ((RationalComplex.chi a).pow (2*(j.val+1)))
    ((RationalComplex.chi b).pow (2*(j.val+1))))

theorem crossCheck_sound (a b : ℚ) (N : ℕ) (h : crossCheck a b N=true)
    (j : ℕ) (hj : 1≤j) (hjN : j≤N) :
    0<cross ((chi (a:ℝ)^2)^j) ((chi (b:ℝ)^2)^j) := by
  simp only [crossCheck,decide_eq_true_eq] at h
  let i : Fin N := ⟨j-1,by omega⟩
  have hi : i.val+1=j := by dsimp [i]; omega
  have hh := h i
  rw [hi] at hh
  have hc : (RationalComplex.cross ((RationalComplex.chi a).pow (2*j))
      ((RationalComplex.chi b).pow (2*j)):ℝ)=
      cross ((chi (a:ℝ)^2)^j) ((chi (b:ℝ)^2)^j) := by
    simp [←pow_mul]
  rw [←hc]
  exact_mod_cast hh

def a9 : Window := ⟨31/100,19/100,31/50,18/25,3,5⟩
def a10 : Window := ⟨31/100,43/200,79/125,7/10,4,6⟩
def a11 (R : ℚ) : Window := ⟨R,57/250,633/1000,87/125,4,6⟩

theorem a9_geometry : Geometry a9 := by
  refine ⟨by norm_num [a9],by norm_num [a9],by norm_num [a9],by norm_num [a9],
    by norm_num [a9],by norm_num [a9],by simp [a9],by norm_num [a9],
    by norm_num [a9,length],?_,?_⟩
  · intro j hj hjN
    have hN : j≤10 := by simpa [a9,Theta.triangular_eq] using hjN
    have hc := crossCheck_sound (31/50) (18/25) 10 (by decide +kernel) j hj hN
    simpa [a9] using hc
  · intro d hd hdK
    have hd3 : d≤3 := hdK
    interval_cases d <;> norm_num [a9]

theorem a10_geometry : Geometry a10 := by
  refine ⟨by norm_num [a10],by norm_num [a10],by norm_num [a10],by norm_num [a10],
    by norm_num [a10],by norm_num [a10],by simp [a10],by norm_num [a10],
    by norm_num [a10,length],?_,?_⟩
  · intro j hj hjN
    have hN : j≤15 := by simpa [a10,Theta.triangular_eq] using hjN
    have hc := crossCheck_sound (79/125) (7/10) 15 (by decide +kernel) j hj hN
    simpa [a10] using hc
  · intro d hd hdK
    have hd4 : d≤4 := hdK
    interval_cases d <;> norm_num [a10]

theorem a11_geometry (R : ℚ) (hlo : 77/250≤R) (hhi : R≤31/100) : Geometry (a11 R) := by
  have hlo' : (77/250:ℝ)≤(R:ℝ) := by
    have h := (Rat.cast_le (K:=ℝ)).mpr hlo
    norm_num at h ⊢
    exact h
  have hhi' : (R:ℝ)≤(31/100:ℝ) := by
    have h := (Rat.cast_le (K:=ℝ)).mpr hhi
    norm_num at h ⊢
    exact h
  have hR : (0:ℝ)<R := by linarith
  refine ⟨hR,by change (R:ℝ)<1; linarith,by norm_num [a11],?_,
    by norm_num [a11],by norm_num [a11],by simp [a11],by norm_num [a11],
    by norm_num [a11,length],?_,?_⟩
  · norm_num [a11]
    linarith
  · intro j hj hjN
    have hN : j≤15 := by simpa [a11,Theta.triangular_eq] using hjN
    have hc := crossCheck_sound (633/1000) (87/125) 15 (by decide +kernel) j hj hN
    simpa [a11] using hc
  · intro d hd hdK
    have hd4 : d≤4 := hdK
    have hp := pow_le_pow_left₀ hR.le hhi' d
    have hq : (31/100:ℝ)^d≤(57/250:ℝ)^(d-1) := by
      interval_cases d <;> norm_num
    simpa [a11] using hp.trans hq

end Erdos513.Certificates.ArithmeticWindowParameters
