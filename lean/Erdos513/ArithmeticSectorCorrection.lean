/-
The linear sector correction used at the strong virtual radii in Section 11
of Howe--Huffman--Kohlmeyer--Kruer, Hexagon 2611.00583v1.
This proof uses the existing conic decomposition of the actual sector.
Prepared with AI assistance as part of the continuation of the formalization.
-/
import Erdos513.ArithmeticSectorGeometry

namespace Erdos513.ArithmeticSectorSupport
noncomputable section

def linearMajorant (l r z : ℂ) : ℝ := dot (l+r) z / (1+dot l r)

theorem correction_denominator_pos {l r : ℂ}
    (hl : ‖l‖=1) (hr : ‖r‖=1) (hc : 0<cross l r) : 0<1+dot l r := by
  have h := unit_dot_cross hl hr
  nlinarith [sq_pos_of_pos hc, sq_nonneg (1+dot l r)]

theorem linearMajorant_cone {l r : ℂ} (hl : ‖l‖=1) (hr : ‖r‖=1)
    (hc : 0<cross l r) (s t : ℝ) :
    linearMajorant l r ((s:ℂ)*l+(t:ℂ)*r)=s+t := by
  have hden := correction_denominator_pos hl hr hc
  have he : dot (l+r) ((s:ℂ)*l+(t:ℂ)*r)=(s+t)*(1+dot l r) := by
    have h1 := unit_coordinates hl
    have h2 := unit_coordinates hr
    simp only [dot_eq,Complex.add_re,Complex.add_im,Complex.mul_re,
      Complex.mul_im,Complex.ofReal_re,Complex.ofReal_im,zero_mul,sub_zero,add_zero]
    linear_combination s*h1+t*h2
  rw [linearMajorant,he,mul_div_cancel_right₀ _ hden.ne']

theorem norm_le_linearMajorant {l r z : ℂ} (hl : ‖l‖=1) (hr : ‖r‖=1)
    (hc : 0<cross l r) (hz : InSector l r z) : ‖z‖≤linearMajorant l r z := by
  obtain ⟨s,t,hs,ht,rfl⟩ := cone_decomposition hc hz
  rw [linearMajorant_cone hl hr hc]
  calc
    _ ≤ ‖(s:ℂ)*l‖+‖(t:ℂ)*r‖ := norm_add_le _ _
    _ = s+t := by simp [hl,hr,Complex.norm_real,Real.norm_eq_abs,
      abs_of_nonneg hs,abs_of_nonneg ht]

theorem linearMajorant_add (l r u v : ℂ) :
    linearMajorant l r (u+v)=linearMajorant l r u+linearMajorant l r v := by
  simp [linearMajorant,dot_eq,add_div]
  ring

theorem linearMajorant_real_mul (l r z : ℂ) (a : ℝ) :
    linearMajorant l r ((a:ℂ)*z)=a*linearMajorant l r z := by
  rw [linearMajorant,dot_ofReal_mul_right,linearMajorant]
  ring

theorem linearMajorant_eq_pair (l r z : ℂ) :
    linearMajorant l r z=(z*(star (l+r)/(1+dot l r:ℝ))).re := by
  rw [div_eq_mul_inv,←Complex.ofReal_inv]
  simp only [linearMajorant,dot,Complex.mul_re,Complex.mul_im,Complex.ofReal_re,
    Complex.ofReal_im,mul_zero,sub_zero,Complex.star_def,
    Complex.conj_re,Complex.conj_im]
  ring

end
end Erdos513.ArithmeticSectorSupport
