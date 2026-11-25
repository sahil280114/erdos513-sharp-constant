/- Exact coefficient and convex-penalty form of Table K.
Howe--Huffman--Kohlmeyer--Kruer, Hexagon 2611.00583v1.
Prepared with AI assistance. -/
import Erdos513.ArithmeticPair
import Erdos513.ArithmeticPairInterpolationCore

namespace Erdos513.ArithmeticPairCoefficients
open ArithmeticRows ArithmeticSectorSupport ArithmeticPairInterpolationCore
open scoped BigOperators
noncomputable section

structure Coefficients where
  base : ℂ
  x : ℂ
  y : ℂ
  A : Bool → ℕ → ℂ
  B : Bool → ℕ → ℂ
  D : Bool → ℕ → ℂ
  E : Bool → ℕ → ℂ

def ofMoments (M : ℕ → ℤ → ℂ) (σ : ℕ → ℝ) : Coefficients where
  base := ArithmeticPair.base M σ
  x := ArithmeticPair.xCoefficient M
  y := ArithmeticPair.yCoefficient M
  A := ArithmeticPair.near M
  B := ArithmeticPair.middle M
  D := ArithmeticPair.far M
  E := fun s n => -(if n=2 then (ArithmeticPair.cap*σ (if s then 8 else 4):ℂ)*
    ArithmeticWindow.direction ArithmeticPair.window 2 else 0)

def penalty (n : ℕ) (z : ℂ) : ℝ :=
  if n=1 then -z.re else if n≤6 then
    support (ArithmeticWindow.innerRadius ArithmeticPair.window n)
      (ArithmeticWindow.leftRay ArithmeticPair.window n)
      (ArithmeticWindow.rightRay ArithmeticPair.window n) (-star z) else ‖z‖

theorem penalty_convex (n : ℕ) (hn : 1≤n) : ConvexOn ℝ Set.univ (penalty n) := by
  by_cases h1 : n=1
  · subst n
    refine ⟨convex_univ,?_⟩
    intro u hu v hv a b ha hb hab
    simp only [penalty,ite_true,Complex.add_re,Complex.smul_re,smul_eq_mul]
    ring_nf
    exact le_rfl
  by_cases h6 : n≤6
  · have hc := Certificates.ArithmeticWindowIntervals.support_convex
      ArithmeticPair.window ArithmeticPair.geometry n (by omega) h6
    refine ⟨convex_univ,?_⟩
    intro u hu v hv a b ha hb hab
    have h := hc.2 (Set.mem_univ (-star u)) (Set.mem_univ (-star v)) ha hb hab
    simpa [penalty,h1,h6,star_add,star_smul,smul_neg,add_comm] using h
  · have he : penalty n=(norm : ℂ → ℝ) := funext (fun _ => by simp [penalty,h1,h6])
    rw [he]
    exact convexOn_univ_norm

theorem penalty_sub_le (n : ℕ) (hn : 1≤n) (u v : ℂ) :
    penalty n u-penalty n v≤‖u-v‖ := by
  by_cases h1 : n=1
  · subst n
    have h := Complex.re_le_norm (v-u)
    simpa [penalty,norm_sub_rev,Complex.sub_re,add_comm] using h
  by_cases h6 : n≤6
  · have hp := ArithmeticPair.geometry
    have hratio : (ArithmeticPair.window.floor:ℝ)/(ArithmeticPair.window.radius:ℝ)∈Set.Icc 0 1 :=
      ⟨div_nonneg hp.floor_pos.le hp.radius_pos.le,(div_le_one hp.radius_pos).mpr hp.floor_le_radius⟩
    have h := support_sub_le
      (ρ:=ArithmeticWindow.innerRadius ArithmeticPair.window n)
      (l:=ArithmeticWindow.leftRay ArithmeticPair.window n)
      (r:=ArithmeticWindow.rightRay ArithmeticPair.window n)
      ⟨pow_nonneg hratio.1 _,pow_le_one₀ hratio.1 hratio.2⟩
      (by simp [ArithmeticWindow.leftRay,norm_pow])
      (by simp [ArithmeticWindow.rightRay,norm_pow])
      (hp.ray_cross_pos n (by omega) h6) (-star u) (-star v)
    have he : -star u-(-star v)=star (v-u) := by simp only [star_sub]; abel
    rw [he,norm_star,norm_sub_rev] at h
    simpa only [penalty,if_neg h1,if_pos h6] using h
  · simpa only [penalty,if_neg h1,if_neg h6] using norm_sub_norm_le u v

def known (c : Coefficients) (v : Fin 4 → ℝ) : ℝ :=
  (c.base+(v 0:ℂ)*c.x+(v 2:ℂ)*c.y).re
def term (c : Coefficients) (side : Bool) (n : ℕ) (v : Fin 4 → ℝ) : ℂ :=
  if side then factor (c.A side n) (c.B side n) (c.D side n) (c.E side n) n (v 2) (v 0) (v 3)
  else factor (c.A side n) (c.B side n) (c.D side n) (c.E side n) n (v 0) (v 2) (v 1)
def value (c : Coefficients) (v : Fin 4 → ℝ) : ℝ := known c v-
  (∑ i : Fin 7,(penalty (i.val+1) (term c false (i.val+1) v)+
    penalty (i.val+1) (term c true (i.val+1) v)))-ArithmeticPair.tail

theorem term_ofMoments (M : ℕ → ℤ → ℂ) (σ : ℕ → ℝ) (s : Bool) (n : ℕ) (v : Fin 4 → ℝ) :
    term (ofMoments M σ) s n v=
      if s then ArithmeticPair.factor M σ s (v 2) (v 0) (v 3) n
      else ArithmeticPair.factor M σ s (v 0) (v 2) (v 1) n := by
  cases s <;> simp [term,factor,polynomial,ofMoments,ArithmeticPair.factor,sub_eq_add_neg]

theorem value_ofMoments (M : ℕ → ℤ → ℂ) (σ : ℕ → ℝ) (v : Fin 4 → ℝ) :
    value (ofMoments M σ) v=ArithmeticPair.lower M σ (v 0) (v 1) (v 2) (v 3) := by
  simp only [value,term_ofMoments,Bool.false_eq_true,ite_false,ite_true]
  simp only [Fin.sum_univ_succ,Fin.sum_univ_zero,Fin.val_zero,Fin.val_succ]
  simp only [known,ofMoments,ArithmeticPair.lower,Complex.add_re,
    Finset.sum_range_succ,Finset.sum_range_zero,penalty,ArithmeticPair.adverse]
  norm_num
  ring

end
end Erdos513.ArithmeticPairCoefficients
