/- Algebraic sector propagation for actual finite curvature products.
Positive cross products of intermediate endpoint powers prevent angular
wrapping; no informal branch choice for complex arguments is used.
Section 11, Hexagon2611.00583v1. Prepared with AI assistance. -/
import Erdos513.ArithmeticSectorSupport
import Erdos513.ArithmeticRows
import Erdos513.CurvatureReflection

namespace Erdos513.ArithmeticSectorSupport
open CurvatureProfiles CurvatureCoefficientProducts
open scoped BigOperators
noncomputable section

theorem inSector_add {l r u v : ℂ} (hu : InSector l r u) (hv : InSector l r v) :
    InSector l r (u+v) := by
  simp only [InSector,cross_eq,Complex.add_re,Complex.add_im] at hu hv ⊢
  constructor <;> nlinarith

theorem cross_mul_left_unit {a : ℂ} (ha : ‖a‖=1) (b c : ℂ) :
    cross (a*b) (a*c)=cross b c := by
  have h := unit_coordinates ha
  simp only [cross_eq,Complex.mul_re,Complex.mul_im]
  linear_combination (b.re*c.im-b.im*c.re)*h

theorem mixed_power_sector {l r : ℂ} (hl : ‖l‖=1) (hr : ‖r‖=1)
    (N : ℕ) (hcross : ∀ j : ℕ, j≤N → 0≤cross (l^j) (r^j))
    (i : ℕ) (hi : i≤N) : InSector (l^N) (r^N) (l^i*r^(N-i)) := by
  have hli : ‖l^i‖=1 := by simp [norm_pow,hl]
  have hri : ‖r^(N-i)‖=1 := by simp [norm_pow,hr]
  constructor
  · rw [show l^N=l^i*l^(N-i) by rw [← pow_add,Nat.add_sub_of_le hi]]
    rw [cross_mul_left_unit hli]
    exact hcross (N-i) (by omega)
  · rw [mul_comm (l^i),show r^N=r^(N-i)*r^i by rw [← pow_add,Nat.sub_add_cancel hi]]
    rw [cross_mul_left_unit hri]
    exact hcross i hi

theorem multiply_sectors {l r u v : ℂ} (hl : ‖l‖=1) (hr : ‖r‖=1)
    (m n : ℕ) (hm : 0<cross (l^m) (r^m)) (hn : 0<cross (l^n) (r^n))
    (hcross : ∀ j : ℕ, j≤m+n → 0≤cross (l^j) (r^j))
    (hu : InSector (l^m) (r^m) u) (hv : InSector (l^n) (r^n) v) :
    InSector (l^(m+n)) (r^(m+n)) (u*v) := by
  obtain ⟨s,t,hs,ht,hu⟩ := cone_decomposition hm hu
  obtain ⟨a,b,ha,hb,hv⟩ := cone_decomposition hn hv
  have h0 := mixed_power_sector hl hr (m+n) hcross (m+n) le_rfl
  have h1 := mixed_power_sector hl hr (m+n) hcross m (by omega)
  have h2 := mixed_power_sector hl hr (m+n) hcross n (by omega)
  have h3 := mixed_power_sector hl hr (m+n) hcross 0 (by omega)
  simp only [Nat.sub_self,pow_zero,mul_one] at h0
  simp only [Nat.add_sub_cancel_left] at h1
  simp only [Nat.add_sub_cancel_right] at h2
  simp only [Nat.sub_zero,pow_zero,one_mul] at h3
  have hh := inSector_add (inSector_add (inSector_add
    (inSector_mul h0 (mul_nonneg hs ha)) (inSector_mul h1 (mul_nonneg hs hb)))
    (inSector_mul h2 (mul_nonneg ht ha))) (inSector_mul h3 (mul_nonneg ht hb))
  convert hh using 1
  rw [hu,hv,pow_add,pow_add]
  push_cast
  ring

theorem list_product_sector {l r : ℂ} (hl : ‖l‖=1) (hr : ‖r‖=1)
    (xs : List ℂ) (hx : ∀ z∈xs, InSector l r z)
    (hcross : ∀ j : ℕ, 1≤j → j≤xs.length → 0<cross (l^j) (r^j)) :
    InSector (l^xs.length) (r^xs.length) xs.prod := by
  induction xs with
  | nil => simp [InSector]
  | cons u xs ih =>
    have hu := hx u (by simp)
    have hxs : ∀ z∈xs, InSector l r z := fun z hz => hx z (by simp [hz])
    have hi := ih hxs (fun j hj hjn => hcross j hj (by simpa using Nat.le_succ_of_le hjn))
    by_cases hn : xs.length=0
    · have he : xs=[] := List.length_eq_zero_iff.mp hn
      simpa [he] using hu
    · have hm : 0<cross (l^1) (r^1) := hcross 1 (by omega) (by simp)
      have hn' := hcross xs.length (by omega) (by simp)
      have hall (j : ℕ) (hj : j≤1+xs.length) : 0≤cross (l^j) (r^j) := by
        by_cases hz : j=0
        · simp [hz]
        · exact (hcross j (by omega) (by simpa [List.length_cons,Nat.add_comm] using hj)).le
      have hh := multiply_sectors hl hr 1 xs.length hm hn' hall (by simpa using hu) hi
      simpa [Nat.add_comm] using hh

def outwardFactors (w : Curvatures) (k : ℤ) : ℕ → List ℂ
  | 0 => []
  | n+1 => List.replicate (n+1) (w k) ++ outwardFactors w (k+1) n

theorem outwardFactors_length (w : Curvatures) (k : ℤ) (n : ℕ) :
    (outwardFactors w k n).length=Theta.triangular n := by
  induction n generalizing k with
  | zero => simp [outwardFactors]
  | succ n ih => simp [outwardFactors,ih,Theta.triangular_succ,Nat.add_comm]

theorem outwardFactors_prod (w : Curvatures) (k : ℤ) (n : ℕ) :
    (outwardFactors w k n).prod=positiveProduct w k n := by
  induction n generalizing k with
  | zero => simp [outwardFactors,positiveProduct]
  | succ n ih => simp [outwardFactors,ih,positiveProduct_succ]

theorem outwardFactors_mem {w : Curvatures} {l r : ℂ}
    (hw : ∀ k, InSector l r (w k)) (k : ℤ) (n : ℕ) :
    ∀ z∈outwardFactors w k n, InSector l r z := by
  induction n generalizing k with
  | zero => simp [outwardFactors]
  | succ n ih =>
    intro z hz
    simp only [outwardFactors,List.mem_append] at hz
    rcases hz with hz | hz
    · have he : z=w k := (List.mem_replicate.mp hz).2
      simpa [he] using hw k
    · exact ih (k+1) z hz

theorem positiveProduct_sector {w : Curvatures} {l r : ℂ}
    (hl : ‖l‖=1) (hr : ‖r‖=1) (hw : ∀ j, InSector l r (w j)) (k : ℤ) (n : ℕ)
    (hcross : ∀ j : ℕ, 1≤j → j≤Theta.triangular n → 0<cross (l^j) (r^j)) :
    InSector (l^Theta.triangular n) (r^Theta.triangular n) (positiveProduct w k n) := by
  have h := list_product_sector hl hr (outwardFactors w k n) (outwardFactors_mem hw k n)
    (by simpa only [outwardFactors_length] using hcross)
  simpa only [outwardFactors_length,outwardFactors_prod] using h

theorem negativeProduct_sector {w : Curvatures} {l r : ℂ}
    (hl : ‖l‖=1) (hr : ‖r‖=1) (hw : ∀ j, InSector l r (w j)) (k : ℤ) (n : ℕ)
    (hcross : ∀ j : ℕ, 1≤j → j≤Theta.triangular n → 0<cross (l^j) (r^j)) :
    InSector (l^Theta.triangular n) (r^Theta.triangular n) (negativeProduct w k n) := by
  have h := positiveProduct_sector hl hr
    (w := CurvatureReflection.reflect w) (fun j => hw (-j-1)) (-k) n hcross
  simpa only [CurvatureReflection.positiveProduct_reflect,neg_neg] using h

theorem chi_square_cross (a b : ℝ) :
    cross ((ArithmeticRows.chi a)^2) ((ArithmeticRows.chi b)^2)=
      4*(b-a)*(1+a*b)*((1+a*b)^2-(b-a)^2)/((1+a^2)^2*(1+b^2)^2) := by
  have ha : 1+a^2≠0 := by positivity
  have hb : 1+b^2≠0 := by positivity
  simp only [cross_eq,pow_two,Complex.mul_re,Complex.mul_im]
  dsimp [ArithmeticRows.chi]
  field_simp
  ring

theorem chi_square_cross_nonneg {a b : ℝ} (ha : 0≤a) (hab : a≤b) (hb : b≤1) :
    0≤cross ((ArithmeticRows.chi a)^2) ((ArithmeticRows.chi b)^2) := by
  rw [chi_square_cross]
  have hb0 : 0≤b := ha.trans hab
  have hprod : 0≤a*b := mul_nonneg ha hb0
  have hdelta : 0≤b-a := by linarith
  have hsmall : b-a≤1+a*b := by nlinarith
  have hs : 0≤(1+a*b)^2-(b-a)^2 := by nlinarith
  exact div_nonneg (mul_nonneg (mul_nonneg (mul_nonneg (by norm_num) hdelta)
    (by linarith)) hs) (by positivity)

theorem chi_square_inSector {a b t : ℝ} (ha : 0≤a) (hb : b≤1)
    (ht : t∈Set.Icc a b) : InSector ((ArithmeticRows.chi a)^2)
      ((ArithmeticRows.chi b)^2) ((ArithmeticRows.chi t)^2) :=
  ⟨chi_square_cross_nonneg ha ht.1 (ht.2.trans hb),
    chi_square_cross_nonneg (ha.trans ht.1) ht.2 hb⟩

end
end Erdos513.ArithmeticSectorSupport
