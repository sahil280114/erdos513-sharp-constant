/-
Section12's weight and first-angular-derivative bounds for the actual
infinite sums. The source mathematics is due to Howe--Huffman--Kohlmeyer--Kruer,
Hexagon2611.00583v1. New formalization prepared with AI assistance.
-/
import Erdos513.Certificates.SpectralWeight
import Erdos513.Certificates.SpectralWeightIdentity
import Erdos513.RawCurvatureDerivative

namespace Erdos513.Certificates.SpectralWeight
open Erdos513.SpectralFormulas

noncomputable section

def gradient (w : ℂ) (y : ℝ) : ℝ := realGradient (Spectral.fullRaw w 1 y)

def activeWeight (w : ℂ) (y : ℝ) : ℝ :=
  -gradient w y/(gradient w 1-gradient w y)

/-- The certified scalar is the derivative of the full squared profile under
real curvature displacement. -/
theorem gradient_eq_real_derivative {w : ℂ} (hw : ‖w‖ < 1) (y : ℝ) :
    gradient w y =
      deriv (fun a : ℝ => Complex.normSq (RawSpectral.full .H (w+(a:ℂ)) 1 y)) 0 := by
  simpa [gradient,realGradient,Spectral.fullRaw] using
    (RawCurvatureDerivative.squared_norm_real_derivative hw 1 y).symm

theorem actual_domain (q t y : ℝ)
    (hq : q ∈ Set.Icc (28010/100000:ℝ) (28040/100000:ℝ))
    (ht : t ∈ Set.Icc (43450/100000:ℝ) (43472/100000:ℝ))
    (hy : y ∈ Set.Icc (633/1000:ℝ) (643/1000:ℝ)) :
    Domain (Spectral.environment q t 1 y
      (Spectral.actualNoise ((q:ℂ)*Theta.arc t) 1 y)) := by
  have h := Spectral.actual_environment_domain q t 1 y hq ht (by norm_num) hy
  refine ⟨h.qlo,h.qhi,h.tlo,h.thi,?_,h.xhi,h.ylo,h.yhi,h.tails,h.zero⟩
  simp [Spectral.environment]

theorem actual_five_inequalities (q t y : ℝ)
    (hq : q ∈ Set.Icc (28010/100000:ℝ) (28040/100000:ℝ))
    (ht : t ∈ Set.Icc (43450/100000:ℝ) (43472/100000:ℝ))
    (hy : y ∈ Set.Icc (633/1000:ℝ) (643/1000:ℝ)) :
    let w := (q:ℂ)*Theta.arc t
    0 < gradient w 1 ∧ 0 < -gradient w y ∧
    0 < (18/25)*(-gradient w y)-(7/25)*gradient w 1 ∧
    0 < (3/10)*gradient w 1-(7/10)*(-gradient w y) ∧
    0 < (36/25)-Complex.normSq (RawSpectral.full .Hp w 1 y) := by
  have h := five_finite_tests_positive
    (Spectral.environment q t 1 y (Spectral.actualNoise ((q:ℂ)*Theta.arc t) 1 y))
    (actual_domain q t y hq ht hy)
  rw [test_g0,test_neg_g1,test_weight_lower,test_weight_upper,test_Hp_square,
    Spectral.graph_zero_raw_eq_full,Spectral.graph_interior_raw_eq_full] at h
  simpa [gradient,Spectral.fullRaw] using h

/-- All numerical weight and first angular derivative assertions are proved
for the actual infinite series throughout the full parameter box. -/
theorem actual_weight_and_derivative_bounds (q t y : ℝ)
    (hq : q ∈ Set.Icc (28010/100000:ℝ) (28040/100000:ℝ))
    (ht : t ∈ Set.Icc (43450/100000:ℝ) (43472/100000:ℝ))
    (hy : y ∈ Set.Icc (633/1000:ℝ) (643/1000:ℝ)) :
    let w := (q:ℂ)*Theta.arc t
    0 < gradient w 1 ∧ gradient w y < 0 ∧
    (7/25:ℝ) < activeWeight w y ∧ activeWeight w y < (3/10:ℝ) ∧
    ‖RawSpectral.full .Hp w 1 y‖ < (6/5:ℝ) := by
  dsimp only
  obtain ⟨h0,h1,hlo,hhi,hp⟩ := actual_five_inequalities q t y hq ht hy
  have hd : 0 < gradient ((q:ℂ)*Theta.arc t) 1-gradient ((q:ℂ)*Theta.arc t) y := by
    linarith
  refine ⟨h0,by linarith,?_,?_,?_⟩
  · apply (lt_div_iff₀ hd).mpr
    linarith
  · apply (div_lt_iff₀ hd).mpr
    linarith
  · rw [Complex.normSq_eq_norm_sq] at hp
    nlinarith [norm_nonneg (RawSpectral.full .Hp ((q:ℂ)*Theta.arc t) 1 y)]

theorem activeWeight_mem (q t y : ℝ)
    (hq : q ∈ Set.Icc (28010/100000:ℝ) (28040/100000:ℝ))
    (ht : t ∈ Set.Icc (43450/100000:ℝ) (43472/100000:ℝ))
    (hy : y ∈ Set.Icc (633/1000:ℝ) (643/1000:ℝ)) :
    activeWeight ((q:ℂ)*Theta.arc t) y ∈ Set.Ioo (7/25:ℝ) (3/10:ℝ) := by
  have h := actual_weight_and_derivative_bounds q t y hq ht hy
  exact ⟨h.2.2.1,h.2.2.2.1⟩

/-- The chosen weight cancels the real-direction linear variation. Cancellation
in the other real direction still uses the minimax critical equations. -/
theorem activeWeight_cancels_gradient {w : ℂ} {y : ℝ}
    (h : gradient w 1-gradient w y ≠ 0) :
    activeWeight w y*gradient w 1+(1-activeWeight w y)*gradient w y = 0 := by
  unfold activeWeight
  field_simp [h]
  ring

end
end Erdos513.Certificates.SpectralWeight
