/- Actual one-sided products in the Table K annular sectors.
Howe--Huffman--Kohlmeyer--Kruer, Hexagon 2611.00583v1.
Prepared with AI assistance. -/
import Erdos513.ArithmeticPair
import Erdos513.ArithmeticA1Analytic

namespace Erdos513.ArithmeticPairProducts
open CurvatureProfiles CurvatureCoefficientProducts CurvatureProductSectors
open ArithmeticRows ArithmeticSectorSupport ArithmeticPair
noncomputable section

theorem radius_pos : (0:ℝ)<radius := by norm_num [radius]
theorem radius_lt_one : (radius:ℝ)<1 := by norm_num [radius]

theorem alpha_one (w : Curvatures) (k : ℤ) : alpha w k 1=1 := by
  simp [alpha,scale,negativeProduct,Theta.triangular]
theorem beta_one (w : Curvatures) (k : ℤ) : beta w k 1=1 := by
  simp [beta,scale,positiveProduct,Theta.triangular]

theorem negative_eq_alpha (w : Curvatures) (k : ℤ) (n : ℕ) (hn : 1≤n) :
    negativeProduct w k n=w (k-1)^n*(radius:ℂ)^Theta.triangular (n-1)*alpha w k n := by
  obtain ⟨j,rfl⟩ := Nat.exists_eq_add_of_le hn
  rw [show 1+j=j+1 by omega,negativeProduct_succ]
  simp only [alpha,Nat.add_sub_cancel,scale,Complex.ofReal_inv,Complex.ofReal_pow]
  have hR : (radius:ℂ)≠0 := by norm_num [radius]
  push_cast
  field_simp

theorem positive_eq_beta (w : Curvatures) (k : ℤ) (n : ℕ) (hn : 1≤n) :
    positiveProduct w k n=w k^n*(radius:ℂ)^Theta.triangular (n-1)*beta w k n := by
  obtain ⟨j,rfl⟩ := Nat.exists_eq_add_of_le hn
  rw [show 1+j=j+1 by omega,positiveProduct_succ]
  simp only [beta,Nat.add_sub_cancel,scale,Complex.ofReal_inv,Complex.ofReal_pow]
  have hR : (radius:ℂ)≠0 := by norm_num [radius]
  push_cast
  field_simp

theorem norm_alpha_le {w : Curvatures} (hw : boundedBy w (radius:ℝ)) (k : ℤ) (n : ℕ) :
    ‖alpha w k n‖≤1 := by
  rw [alpha,norm_scale radius_pos]
  exact (div_le_one (pow_pos radius_pos _)).mpr
    (norm_negativeProduct_le radius_pos.le hw (k-1) (n-1))
theorem norm_beta_le {w : Curvatures} (hw : boundedBy w (radius:ℝ)) (k : ℤ) (n : ℕ) :
    ‖beta w k n‖≤1 := by
  rw [beta,norm_scale radius_pos]
  exact (div_le_one (pow_pos radius_pos _)).mpr
    (norm_positiveProduct_le radius_pos.le hw (k+1) (n-1))

theorem products_sector {w : Curvatures} (hw : boundedBy w (radius:ℝ))
    (hlo : ∀ j,(floor:ℝ)≤‖w j‖)
    (hphase : ∀ j,∃ t : ℝ,t∈Set.Icc (633/1000) (87/125) ∧ w j=(‖w j‖:ℂ)*(chi t)^2)
    (k : ℤ) (n : ℕ) (hn : 2≤n) (hn6 : n≤6) :
    Sector (ArithmeticWindow.innerRadius window n)
      (ArithmeticWindow.leftRay window n) (ArithmeticWindow.rightRay window n) (alpha w k n) ∧
    Sector (ArithmeticWindow.innerRadius window n)
      (ArithmeticWindow.leftRay window n) (ArithmeticWindow.rightRay window n) (beta w k n) := by
  have hs := phase_window_sector (by norm_num : (0:ℝ)≤633/1000)
    (by norm_num : (87/125:ℝ)≤1) hphase
  have hc (j : ℕ) (hj : 1≤j) (hjN : j≤Theta.triangular (n-1)) :
      0<cross ((chi (633/1000)^2)^j) ((chi (87/125)^2)^j) := by
    have hdegree : Theta.triangular (n-1)≤Theta.triangular (window.sectorN-1) :=
      ArithmeticWindow.triangular_mono (by norm_num [window,Certificates.ArithmeticWindowParameters.a11]; omega)
    have h := geometry.cross_pos j hj (hjN.trans hdegree)
    simpa [window,Certificates.ArithmeticWindowParameters.a11] using h
  have hl := negative_scaled_sector (by norm_num [floor] : (0:ℝ)≤floor) radius_pos
    hlo hw (by simp [norm_pow]) (by simp [norm_pow]) hs (k-1) (n-1) hc
  have hr := positive_scaled_sector (by norm_num [floor] : (0:ℝ)≤floor) radius_pos
    hlo hw (by simp [norm_pow]) (by simp [norm_pow]) hs (k+1) (n-1) hc
  simpa [alpha,beta,ArithmeticWindow.innerRadius,ArithmeticWindow.leftRay,
    ArithmeticWindow.rightRay,window,Certificates.ArithmeticWindowParameters.a11,radius,floor,
    ArithmeticWindow.ray_power _ n (by omega)] using And.intro hl hr

theorem real_pair_lower {w : Curvatures} (hw : boundedBy w (radius:ℝ))
    (hlo : ∀ j,(floor:ℝ)≤‖w j‖)
    (hphase : ∀ j,∃ t : ℝ,t∈Set.Icc (633/1000) (87/125) ∧ w j=(‖w j‖:ℂ)*(chi t)^2)
    (k : ℤ) (M : ℕ → ℤ → ℂ) (σ : ℕ → ℝ) (s : Bool) (x y t : ℝ) (n : ℕ) (hn : 2≤n) :
    -adverse M σ s x y t n≤
      ((if s then beta w k n else alpha w k n)*factor M σ s x y t n).re := by
  by_cases hn6 : n≤6
  · have hs := products_sector hw hlo hphase k n hn hn6
    have hz : Sector (ArithmeticWindow.innerRadius window n)
        (ArithmeticWindow.leftRay window n) (ArithmeticWindow.rightRay window n)
        (if s then beta w k n else alpha w k n) := by cases s <;> simp_all
    have h := point_le_support
      (by simp [ArithmeticWindow.leftRay,norm_pow])
      (by simp [ArithmeticWindow.rightRay,norm_pow])
      (geometry.ray_cross_pos n hn hn6) hz (u := -star (factor M σ s x y t n))
    rw [adverse_dot] at h
    simpa only [adverse,if_pos hn6,neg_neg] using neg_le_neg h
  · have hz : ‖if s then beta w k n else alpha w k n‖≤1 := by
      cases s
      · exact norm_alpha_le hw k n
      · exact norm_beta_le hw k n
    simpa [adverse,hn6] using ArithmeticA1Analytic.real_pair_lower hz (D:=factor M σ s x y t n)

end
end Erdos513.ArithmeticPairProducts
