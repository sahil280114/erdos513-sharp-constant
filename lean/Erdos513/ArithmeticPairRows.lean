/- The nine actual ordinary/corrected rows in the final adjacent-pair test.
Howe--Huffman--Kohlmeyer--Kruer, Hexagon 2611.00583v1.
Prepared with AI assistance. -/
import Erdos513.ArithmeticPairProducts

namespace Erdos513.ArithmeticPairRows
open ArithmeticRows CurvatureProfiles CurvatureLaurent ArithmeticPair
open ArithmeticSectorSupport ArithmeticPairProducts ArithmeticPairCaps
noncomputable section

def circle (w : Curvatures) (k : ℤ) (x y : ℝ) (g : ℕ) (z : ℂ) : ℂ :=
  if g=0 then laurent w k z else if leftGroup g then left w k (radius:ℝ) x (depth g) z
  else right w k (radius:ℝ) y (depth g) z

def penalty (w : Curvatures) (k : ℤ) (g : ℕ) : ℝ :=
  if g=4 then cap*(alpha w k 2*ArithmeticWindow.direction window 2).re-cap
  else if g=8 then cap*(beta w k 2*ArithmeticWindow.direction window 2).re-cap else 0

theorem product_majorants {w : Curvatures} (hw : boundedBy w (radius:ℝ))
    (hlo : ∀ j,(floor:ℝ)≤‖w j‖)
    (hphase : ∀ j,∃ t : ℝ,t∈Set.Icc (633/1000) (87/125) ∧ w j=(‖w j‖:ℂ)*(chi t)^2)
    (k : ℤ) :
    ‖alpha w k 2‖≤(alpha w k 2*ArithmeticWindow.direction window 2).re ∧
    ‖beta w k 2‖≤(beta w k 2*ArithmeticWindow.direction window 2).re := by
  have hs := products_sector hw hlo hphase k 2 (by omega) (by omega)
  have hl : ‖ArithmeticWindow.leftRay window 2‖=1 := by simp [ArithmeticWindow.leftRay,norm_pow]
  have hr : ‖ArithmeticWindow.rightRay window 2‖=1 := by simp [ArithmeticWindow.rightRay,norm_pow]
  have hc := geometry.ray_cross_pos 2 (by omega) (by norm_num [window,Certificates.ArithmeticWindowParameters.a11])
  have h0 := norm_le_linearMajorant hl hr hc hs.1.2.2
  have h1 := norm_le_linearMajorant hl hr hc hs.2.2.2
  rw [linearMajorant_eq_pair] at h0 h1
  exact ⟨h0,h1⟩

theorem corrected_row_le_cap {w : Curvatures} (hw : boundedBy w (radius:ℝ))
    (hlo : ∀ j,(floor:ℝ)≤‖w j‖)
    (hphase : ∀ j,∃ t : ℝ,t∈Set.Icc (633/1000) (87/125) ∧ w j=(‖w j‖:ℂ)*(chi t)^2)
    (hcap : ∀ k θ, ‖profile w k θ‖≤cap) (k : ℤ)
    {x y t s : ℝ} (hx : 0<x) (hy : 0<y)
    (hu : w (k-1)=(x:ℂ)*chi t^2) (hv : w k=(y:ℂ)*chi s^2)
    (g : ℕ) {z η : ℂ} (hz : ‖z‖=1) (hη : ‖η‖=1) :
    (star η*circle w k x y g z).re-penalty w k g≤cap := by
  have hre := Complex.re_le_norm (star η*circle w k x y g z)
  rw [norm_mul,norm_star,hη,one_mul] at hre
  have hC : 0≤cap := (norm_nonneg (profile w 0 0)).trans (hcap 0 0)
  by_cases h4 : g=4
  · subst g
    have h := norm_left_le_product radius_pos radius_lt_one hw
      (by norm_num [floor] : (0:ℝ)<floor) hlo hx hcap k 1
      (by norm_num [radius,floor]) (by simp [norm_pow] : ‖chi t^2‖=1) hz hu
    have hm := mul_le_mul_of_nonneg_left (product_majorants hw hlo hphase k).1 hC
    change ‖left w k (radius:ℝ) x 2 z‖≤cap*‖alpha w k 2‖ at h
    change (star η*left w k (radius:ℝ) x 2 z).re≤‖left w k (radius:ℝ) x 2 z‖ at hre
    change (star η*left w k (radius:ℝ) x 2 z).re-
      (cap*(alpha w k 2*ArithmeticWindow.direction window 2).re-cap)≤cap
    linarith
  by_cases h8 : g=8
  · subst g
    have h := norm_right_le_product radius_pos radius_lt_one hw
      (by norm_num [floor] : (0:ℝ)<floor) hlo hy hcap k 1
      (by norm_num [radius,floor]) (by simp [norm_pow] : ‖chi s^2‖=1) hz hv
    have hm := mul_le_mul_of_nonneg_left (product_majorants hw hlo hphase k).2 hC
    change ‖right w k (radius:ℝ) y 2 z‖≤cap*‖beta w k 2‖ at h
    change (star η*right w k (radius:ℝ) y 2 z).re≤‖right w k (radius:ℝ) y 2 z‖ at hre
    change (star η*right w k (radius:ℝ) y 2 z).re-
      (cap*(beta w k 2*ArithmeticWindow.direction window 2).re-cap)≤cap
    linarith
  rw [penalty,if_neg h4,if_neg h8,sub_zero]
  apply hre.trans
  unfold circle
  split
  · exact norm_laurent_unit_le radius_pos radius_lt_one hw hcap k hz
  · split
    · exact norm_left_le radius_pos radius_lt_one hw hx hcap k (depth g) (by simp [norm_pow]) hz hu
    · exact norm_right_le radius_pos radius_lt_one hw hy hcap k (depth g) (by simp [norm_pow]) hz hv

end
end Erdos513.ArithmeticPairRows
