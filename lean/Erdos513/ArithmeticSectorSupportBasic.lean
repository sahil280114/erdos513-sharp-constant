/- Exact annular-sector support semantics used by Tables A4--K.
Section 11, Hexagon2611.00583v1. Prepared with AI assistance. -/
import Mathlib.Analysis.Complex.Basic
import Mathlib.Tactic

namespace Erdos513.ArithmeticSectorSupport
noncomputable section

def cross (a b : ℂ) : ℝ := (star a*b).im
def dot (a b : ℂ) : ℝ := (star a*b).re
def InSector (l r z : ℂ) : Prop := 0≤cross l z ∧ 0≤cross z r
def Sector (ρ : ℝ) (l r z : ℂ) : Prop := ρ≤‖z‖ ∧ ‖z‖≤1 ∧ InSector l r z

instance (l r z : ℂ) : Decidable (InSector l r z) := Classical.propDecidable _

def support (ρ : ℝ) (l r u : ℂ) : ℝ :=
  if InSector l r u then ‖u‖ else
    let p := max (dot u l) (dot u r)
    if 0≤p then p else ρ*p

theorem cross_eq (a b : ℂ) : cross a b=a.re*b.im-a.im*b.re := by
  simp [cross,Complex.mul_im,Complex.star_def]
  ring

theorem dot_eq (a b : ℂ) : dot a b=a.re*b.re+a.im*b.im := by
  simp [dot,Complex.mul_re,Complex.star_def]

theorem dot_comm (a b : ℂ) : dot a b=dot b a := by rw [dot_eq,dot_eq]; ring
theorem cross_antisymm (a b : ℂ) : cross a b= -cross b a := by rw [cross_eq,cross_eq]; ring
@[simp] theorem cross_self (a : ℂ) : cross a a=0 := by rw [cross_eq]; ring
@[simp] theorem dot_self (a : ℂ) : dot a a=‖a‖^2 := by
  rw [dot_eq]
  have h := Complex.normSq_eq_norm_sq a
  rw [Complex.normSq_apply] at h
  nlinarith

theorem cross_ofReal_mul_right (a b : ℂ) (x : ℝ) : cross a ((x:ℂ)*b)=x*cross a b := by
  simp [cross_eq,Complex.mul_re,Complex.mul_im]
  ring
theorem cross_ofReal_mul_left (a b : ℂ) (x : ℝ) : cross ((x:ℂ)*a) b=x*cross a b := by
  simp [cross_eq,Complex.mul_re,Complex.mul_im]
  ring
theorem dot_ofReal_mul_right (a b : ℂ) (x : ℝ) : dot a ((x:ℂ)*b)=x*dot a b := by
  simp [dot_eq,Complex.mul_re,Complex.mul_im]
  ring
theorem dot_ofReal_mul_left (a b : ℂ) (x : ℝ) : dot ((x:ℂ)*a) b=x*dot a b := by
  simp [dot_eq,Complex.mul_re,Complex.mul_im]
  ring
theorem dot_add_left (a b z : ℂ) : dot (a+b) z=dot a z+dot b z := by
  simp [dot_eq]; ring
theorem dot_sub_left (a b z : ℂ) : dot (a-b) z=dot a z-dot b z := by
  simp [dot_eq]; ring

theorem dot_le_norm (a b : ℂ) : dot a b≤‖a‖*‖b‖ := by
  simpa only [dot,norm_mul,norm_star] using Complex.re_le_norm (star a*b)

theorem normSq_coordinates (a : ℂ) : a.re^2+a.im^2=‖a‖^2 := by
  have h := Complex.normSq_eq_norm_sq a
  rw [Complex.normSq_apply] at h
  nlinarith

theorem unit_coordinates {l : ℂ} (hl : ‖l‖=1) : l.re^2+l.im^2=1 := by
  simpa [hl] using normSq_coordinates l

theorem dot_coordinates {l : ℂ} (hl : ‖l‖=1) (u z : ℂ) :
    dot u z=dot u l*dot l z+cross l u*cross l z := by
  have h := unit_coordinates hl
  simp only [dot_eq,cross_eq]
  linear_combination -(u.re*z.re+u.im*z.im)*h

theorem cross_coordinates {l : ℂ} (hl : ‖l‖=1) (u r : ℂ) :
    cross u r=cross l r*dot u l-dot l r*cross l u := by
  have h := unit_coordinates hl
  simp only [dot_eq,cross_eq]
  linear_combination -(u.re*r.im-u.im*r.re)*h

theorem unit_dot_cross {l r : ℂ} (hl : ‖l‖=1) (hr : ‖r‖=1) :
    (dot l r)^2+(cross l r)^2=1 := by
  have h1 := unit_coordinates hl
  have h2 := unit_coordinates hr
  simp only [dot_eq,cross_eq]
  linear_combination (r.re^2+r.im^2)*h1+h2

end
end Erdos513.ArithmeticSectorSupport
