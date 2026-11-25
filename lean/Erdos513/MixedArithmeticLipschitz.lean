/- Angular Lipschitz control for the arithmetic mixed test.
Howe--Huffman--Kohlmeyer--Kruer, Hexagon 2611.00583v1.
Prepared with AI assistance. -/
import Erdos513.MixedPolygonQuadrature

namespace Erdos513.MixedArithmeticLipschitz
open Complex MixedArithmeticPolynomial MixedArithmeticMean MixedArithmeticQuadrature
open scoped BigOperators
noncomputable section

theorem character_sub_le (n : ℤ) (x y : ℝ) :
    ‖Fejer.character n x-Fejer.character n y‖≤|(n:ℝ)| * |x-y| := by
  have h := SurrogateSamples.norm_phase_sub_le ((n:ℝ)*x) ((n:ℝ)*y)
  have he (t : ℝ) : Fejer.character n t=exp ((((n:ℝ)*t:ℝ):ℂ)*I) := by
    unfold Fejer.character
    push_cast
    rfl
  simpa only [he,←mul_sub,abs_mul] using h

theorem polynomial_sub_le {M : ℕ} (c : Fin M → ℂ) (freq : Fin M → ℤ) (x y : ℝ) :
    ‖MixedFourier.polynomial freq c x-MixedFourier.polynomial freq c y‖≤
      (∑ a,‖c a‖*|(freq a:ℝ)|)*|x-y| := by
  simp only [MixedFourier.polynomial,←Finset.sum_sub_distrib,←mul_sub]
  apply (norm_sum_le _ _).trans
  rw [Finset.sum_mul]
  apply Finset.sum_le_sum
  intro a _
  rw [norm_mul,mul_assoc]
  exact mul_le_mul_of_nonneg_left (character_sub_le (freq a) x y) (norm_nonneg _)

theorem angular_sub_le (x : ℝ) (γ z : ℂ) (hx : 0≤x) (hz : ‖z‖=1) (φ ψ : ℝ) :
    ‖polynomial x γ z (Fejer.character 1 φ)-polynomial x γ z (Fejer.character 1 ψ)‖≤
      (2*(x+‖γ‖)/3)*|φ-ψ| := by
  have h := polynomial_sub_le (wCoeff x γ z) wFreq φ ψ
  simp_rw [w_identity] at h
  have he : (∑ a,‖wCoeff x γ z a‖*|(wFreq a:ℝ)|)=
      ∑ a,‖wCoeff x γ z a‖*(wFreq a:ℝ)^2 := by
    apply Finset.sum_congr rfl
    intro a _
    fin_cases a <;> norm_num [wFreq]
  rw [he] at h
  exact h.trans (mul_le_mul_of_nonneg_right (w_energy x γ z hx hz) (abs_nonneg _))

theorem angular_one_lipschitz (x : ℝ) (γ z : ℂ) (hx : 0≤x) (hz : ‖z‖=1)
    (hball : x^2+‖γ‖^2≤1) (φ ψ : ℝ) :
    ‖polynomial x γ z (Fejer.character 1 φ)‖≤
      ‖polynomial x γ z (Fejer.character 1 ψ)‖+|φ-ψ| := by
  have hc : 2*(x+‖γ‖)/3≤1 := by nlinarith [norm_nonneg γ,sq_nonneg (x-‖γ‖)]
  have h := (norm_sub_norm_le _ _).trans ((angular_sub_le x γ z hx hz φ ψ).trans
    (mul_le_mul_of_nonneg_right hc (abs_nonneg (φ-ψ))))
  linarith only [h]

theorem polygon_upper {N : ℕ} [NeZero N] (p : Fin 3 → ℝ) (hx : 0≤p 0)
    (hball : (p 0)^2+‖gamma p‖^2≤1) (θ ω : ℝ) :
    (∑ k : ZMod N,‖evaluate p θ (ω+SurrogateGrid.gridStep N*(k.val:ℝ))‖)/(N:ℝ)≤
      fiber p θ+Real.pi/(N:ℝ) := by
  apply MixedPolygonQuadrature.rotated_grid_upper (f:=fun φ => ‖evaluate p θ φ‖) ?_ ?_ ?_ ω
  · exact continuous_evaluate.norm.comp (f:=fun φ : ℝ => (p,θ,φ))
      (continuous_const.prodMk (continuous_const.prodMk continuous_id))
  · intro φ
    simp only [evaluate,Fejer.periodic_character _ φ]
  · exact angular_one_lipschitz (p 0) (gamma p) (Fejer.character 1 θ) hx
      (Fejer.norm_character _ _) hball

end
end Erdos513.MixedArithmeticLipschitz
