/-
Actual infinite-series lower margins for the two angular windows in Section12
of Howe--Huffman--Kohlmeyer--Kruer, Hexagon2611.00583v1.
All proposed norm upper bounds are checked and eliminated in the conclusion.
-/
import Erdos513.Certificates.SpectralWindows
import Erdos513.Certificates.SpectralWindowIdentity
import Erdos513.Certificates.SpectralInfinite

namespace Erdos513.Certificates.SpectralWindows

noncomputable section

def actualEnvironment (q t y : ℝ) (i : ℕ) : ℝ :=
  if i = 32 then (RawSecondDerivative.hSecondError ((q:ℂ)*Theta.arc t) y).re else
  if i = 33 then (RawSecondDerivative.hSecondError ((q:ℂ)*Theta.arc t) y).im else
  Spectral.environment q t 1 y (Spectral.actualNoise ((q:ℂ)*Theta.arc t) 1 y) i

theorem actual_environment_domain (q t y : ℝ)
    (hq : q ∈ Set.Icc (28010/100000:ℝ) (28040/100000:ℝ))
    (ht : t ∈ Set.Icc (43450/100000:ℝ) (43472/100000:ℝ))
    (hy : y ∈ Set.Icc (0:ℝ) 1) : BaseDomain (actualEnvironment q t y) := by
  have hw := RawSpectral.norm_curvature_le (t:=t) hq
  have hsecond := RawSecondDerivative.hSecondError_coordinates hw hy
  refine ⟨?_,?_,?_,?_,?_,?_,?_⟩
  · simpa [actualEnvironment,Spectral.environment] using hq.1
  · simpa [actualEnvironment,Spectral.environment] using hq.2
  · simpa [actualEnvironment,Spectral.environment] using ht.1
  · simpa [actualEnvironment,Spectral.environment] using ht.2
  · simp [actualEnvironment,Spectral.environment]
  · intro i hi hi34
    by_cases h32 : i = 32
    · subst i
      simpa [actualEnvironment] using abs_le.mp hsecond.1.le
    by_cases h33 : i = 33
    · subst i
      simpa [actualEnvironment] using abs_le.mp hsecond.2.le
    have hi32 : i < 32 := by omega
    have h0 : i ≠ 0 := by omega
    have h1 : i ≠ 1 := by omega
    have h2 : i ≠ 2 := by omega
    have h3 : i ≠ 3 := by omega
    have h := Spectral.actualNoise_bound hw (by norm_num : (1:ℝ) ∈ Set.Icc (-1:ℝ) 1)
      hy (i-4) (by omega)
    simpa [actualEnvironment,h32,h33,Spectral.environment,h0,h1,h2,h3,hi32] using abs_le.mp h
  · intro i hi
    have h32 : i ≠ 32 := by omega
    have h33 : i ≠ 33 := by omega
    have h0 : i ≠ 0 := by omega
    have h1 : i ≠ 1 := by omega
    have h2 : i ≠ 2 := by omega
    have h3 : i ≠ 3 := by omega
    have hi32 : ¬ i < 32 := by omega
    simp [actualEnvironment,h32,h33,Spectral.environment,h0,h1,h2,h3,hi32]

theorem actual_raw (q t y : ℝ) (k : Fin 11) :
    Spectral.graphInteriorRaw (augment (actualEnvironment q t y) k) =
      Spectral.fullRaw ((q:ℂ)*Theta.arc t) 1 y := by
  rw [Spectral.graph_interior_raw_eq_finite]
  ext <;> apply Complex.ext <;>
    simp [Spectral.finiteInputRaw,Spectral.fullRaw,Spectral.inputCurvature,
      augment,actualEnvironment,Spectral.environment,Spectral.actualNoise,
      RawSpectral.full_eq_finite_add_error,Complex.add_re,Complex.add_im]

theorem actual_hSecond (q t y : ℝ) (k : Fin 11) :
    graphHSecond (augment (actualEnvironment q t y) k) =
      RawSecondDerivative.hSecond ((q:ℂ)*Theta.arc t) y := by
  rw [graphHSecond_eq_finite_error,RawSecondDerivative.hSecond_eq_finite_add_error]
  apply Complex.ext <;>
    simp [Spectral.inputCurvature,augment,actualEnvironment,Spectral.environment,
      Complex.add_re,Complex.add_im]

/-- The constant-profile second derivative minus the precise perturbation
allowances. The amplitude cap A=171/100 is a fixed constant in this expression;
its application to a perturbed profile separately requires the base cap. -/
def baseCurvatureLower (w : ℂ) (y : ℝ) : ℝ :=
  2*(star (RawSpectral.full .H w 1 y)*RawSecondDerivative.hSecond w y).re+
    2*Complex.normSq (RawSpectral.full .Hp w 1 y)
    -4*(101/4000)*(91/10)*‖RawSpectral.full .Hp w 1 y‖
    -2*(101/4000)*((171/100)*34+(13/5)*‖RawSecondDerivative.hSecond w y‖+
      (101/4000)*(13/5)*34)

/-- The two window bounds apply to the true infinite H, Hp and Hpp. The
leaf-specific upper norm witnesses have been discharged and are absent from
the conclusion. -/
theorem actual_second_derivative_margin (kind : Window) (q t y : ℝ)
    (hq : q ∈ Set.Icc (28010/100000:ℝ) (28040/100000:ℝ))
    (ht : t ∈ Set.Icc (43450/100000:ℝ) (43472/100000:ℝ))
    (hy : ((windowRange kind).1:ℝ) ≤ y ∧ y ≤ ((windowRange kind).2:ℝ)) :
    -(curvatureBound kind:ℝ) < baseCurvatureLower ((q:ℂ)*Theta.arc t) y := by
  obtain ⟨k,hkind,hk⟩ := cover kind y hy
  have hd := actual_environment_domain q t y hq ht (window_subset_unit kind hy)
  have hk' : WithinLeaf k (actualEnvironment q t y 3) := by
    simpa [actualEnvironment,Spectral.environment] using hk
  obtain ⟨hu,hv,hp,hpp,hm⟩ := five_finite_tests_positive (actualEnvironment q t y) hd k hk'
  rw [test_upperHp] at hu
  rw [test_upperHpp] at hv
  rw [test_hp_square,actual_raw] at hp
  rw [test_hpp_square,actual_hSecond] at hpp
  rw [test_margin,actual_raw,actual_hSecond] at hm
  simp only [augment,show (34:ℕ) ≠ 35 by decide,show (34:ℕ) ≠ 36 by decide,
    show (35:ℕ) ≠ 34 by decide,show (35:ℕ) ≠ 36 by decide,
    show (36:ℕ) ≠ 34 by decide,show (36:ℕ) ≠ 35 by decide,
    ite_eq_left,ite_false,Spectral.fullRaw,hkind] at hu hv hp hpp hm
  have hpnorm : ‖RawSpectral.full .Hp ((q:ℂ)*Theta.arc t) 1 y‖ ≤ ((upperNorms k).1:ℝ) := by
    rw [Complex.normSq_eq_norm_sq] at hp
    nlinarith [norm_nonneg (RawSpectral.full .Hp ((q:ℂ)*Theta.arc t) 1 y)]
  have hppnorm : ‖RawSecondDerivative.hSecond ((q:ℂ)*Theta.arc t) y‖ ≤ ((upperNorms k).2:ℝ) := by
    rw [Complex.normSq_eq_norm_sq] at hpp
    nlinarith [norm_nonneg (RawSecondDerivative.hSecond ((q:ℂ)*Theta.arc t) y)]
  unfold baseCurvatureLower
  linarith

theorem zero_window_curvature_lower (q t y : ℝ)
    (hq : q ∈ Set.Icc (28010/100000:ℝ) (28040/100000:ℝ))
    (ht : t ∈ Set.Icc (43450/100000:ℝ) (43472/100000:ℝ))
    (hy : y ∈ Set.Icc (391/400:ℝ) 1) :
    (-6:ℝ) < baseCurvatureLower ((q:ℂ)*Theta.arc t) y := by
  simpa [curvatureBound] using actual_second_derivative_margin .zero q t y hq ht
    (by simpa [windowRange] using hy)

theorem interior_window_curvature_lower (q t y : ℝ)
    (hq : q ∈ Set.Icc (28010/100000:ℝ) (28040/100000:ℝ))
    (ht : t ∈ Set.Icc (43450/100000:ℝ) (43472/100000:ℝ))
    (hy : y ∈ Set.Icc (563/1000:ℝ) (713/1000:ℝ)) :
    (-14:ℝ) < baseCurvatureLower ((q:ℂ)*Theta.arc t) y := by
  simpa [curvatureBound] using actual_second_derivative_margin .interior q t y hq ht
    (by simpa [windowRange] using hy)

end
end Erdos513.Certificates.SpectralWindows
