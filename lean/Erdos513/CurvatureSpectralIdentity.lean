/-
The complete equality between the actual averaged cyclic quadratic test and
the actual infinite spectral form in Section 12 of
Howe--Huffman--Kohlmeyer--Kruer, Hexagon2611.00583v1.
New formalization prepared with AI assistance, November 2026.
Released under the Apache License 2.0.
-/
import Erdos513.CurvatureLinearFourier
import Erdos513.PeriodicMeanComparison
import Erdos513.SpectralCoercivity

namespace Erdos513.CyclicFourier

open Complex
open scoped BigOperators
open CurvatureVariations CurvatureMeanTest PeriodicMeanComparison
open SpectralFormulas SpectralCoercivity
local notation "cj" => (starRingEnd ℂ)

variable {N : ℕ} [NeZero N]

theorem full_H_coordinate (w : ℂ) (X y : ℝ) :
    RawSpectral.full .H w X y = RawSpectral.full .H w 1 y := rfl

theorem full_Hp_coordinate (w : ℂ) (X y : ℝ) :
    RawSpectral.full .Hp w X y = RawSpectral.full .Hp w 1 y := rfl

theorem full_energy_eq (w : ℂ) (X y : ℝ) :
    energy X (Certificates.Spectral.fullRaw w X y) = rawEnergy w X y := rfl

theorem full_quadraticPairing_eq (w : ℂ) (X : ℝ) {y : ℝ} (hy : y ∈ Set.Icc (0:ℝ) 1) :
    quadraticPairing (Certificates.Spectral.fullRaw w X y) =
      4*cj (baseProfile w (Real.arccos (Real.sqrt y)))*RawSpectral.full .Zraw w X y := by
  rw [ActiveAngles.baseProfile_eq_raw w hy]
  simp only [quadraticPairing,Certificates.Spectral.fullRaw,full_H_coordinate,Complex.star_def]
  ring

theorem full_valueForm_eq (w : ℂ) (X : ℝ) {y : ℝ} (hy : y ∈ Set.Icc (0:ℝ) 1) :
    valueForm X (Certificates.Spectral.fullRaw w X y) =
      rowMatrix X
        (2*cj (baseProfile w (Real.arccos (Real.sqrt y)))*RawSpectral.full .U w X y)
        ((2*cj (baseProfile w (Real.arccos (Real.sqrt y)))*RawSpectral.full .V w X y)*Complex.I) := by
  rw [ActiveAngles.baseProfile_eq_raw w hy]
  simp only [valueForm,Certificates.Spectral.fullRaw,full_H_coordinate,Complex.star_def]
  congr 1 <;> ring

theorem full_derivativeForm_eq (w : ℂ) (X y : ℝ) :
    derivativeForm X (Certificates.Spectral.fullRaw w X y) =
      rowMatrix X (derivativeRowU w X y) (derivativeRowV w X y) := by
  simp only [derivativeForm,Certificates.Spectral.fullRaw,full_H_coordinate,full_Hp_coordinate,
    derivativeRowU,derivativeRowV,Complex.star_def]
  congr 1 <;> ring

theorem complexValue_central (X : ℝ) (r : Raw) (a b : ℂ) :
    complexValue (centralForm X r) a b =
      (24/25)*energy X r*(normSq a+normSq b)+
        hermitianQuadratic (quadraticPairing r).re (-(quadraticPairing r).im)
          (-(quadraticPairing r).re) a b := by
  unfold complexValue centralForm hermitianQuadratic
  dsimp only
  ring

theorem quadraticMean_expand (w : ℂ) (v : ZMod N → ℂ) (x K c p q : ℝ) :
    quadraticMean w v x K c p q =
      realMean (fun k => MeanTest.pairing (baseProfile w x) (secondVariation w v x k))+
      ScalarComparison.centralRetention*realMean (fun k => normSq (firstVariation w v x k))+
      K*p*realMean (fun k => (linearValue w v x k)^2)+
      c*q*realMean (fun k => (deriv (fun z => linearValue w v z k) x)^2) := by
  simp only [quadraticMean,mean_eq_realMean,MeanTest.quadraticTest,
    ← Complex.normSq_eq_norm_sq,realMean_add,realMean_const_mul]
  rfl

theorem reflected_secondVariation_pairing {w : ℂ} {v : ZMod N → ℂ} {e y : ℝ}
    (he : 0 ≤ e) (hw : ‖w‖ ≤ SpectralTail.radius)
    (hfull : ∀ k, ‖w+v k‖ ≤ SpectralTail.radius) (hv : ∀ k, ‖v k‖ ≤ e)
    (hy : y ∈ Set.Icc (0:ℝ) 1) :
    (realMean (fun k => MeanTest.pairing (baseProfile w (Real.arccos (Real.sqrt y)))
        (secondVariation w v (Real.arccos (Real.sqrt y)) k))+
      realMean (fun k => MeanTest.pairing (baseProfile w (-Real.arccos (Real.sqrt y)))
        (secondVariation w v (-Real.arccos (Real.sqrt y)) k)))/2 =
      ∑ ω, hermitianQuadratic
        (quadraticPairing (Certificates.Spectral.fullRaw w (ZMod.stdAddChar ω).re y)).re
        (-(quadraticPairing (Certificates.Spectral.fullRaw w (ZMod.stdAddChar ω).re y)).im)
        (-(quadraticPairing (Certificates.Spectral.fullRaw w (ZMod.stdAddChar ω).re y)).re)
        (coefficient (fun k => ((v k).re:ℂ)) ω) (coefficient (fun k => ((v k).im:ℂ)) ω) := by
  have hneg : realMean (fun k => MeanTest.pairing (baseProfile w (-Real.arccos (Real.sqrt y)))
      (secondVariation w v (-Real.arccos (Real.sqrt y)) k)) =
      realMean (fun k => MeanTest.pairing (baseProfile w (Real.arccos (Real.sqrt y)))
        (secondVariation w v (Real.arccos (Real.sqrt y)) k)) := by
    unfold secondVariation
    rw [ActiveAngles.baseProfile_even,realMean_pairing,realMean_pairing,
      mean_quadraticSeries_neg he hw hfull hv]
  rw [hneg]
  simp_rw [full_quadraticPairing_eq w _ hy]
  have h := quadraticSeries_pairing_real_components he hw hfull hv hy
    (baseProfile w (Real.arccos (Real.sqrt y)))
  change (realMean (fun k => MeanTest.pairing (baseProfile w (Real.arccos (Real.sqrt y)))
      (quadraticSeries w v forward backward (Real.arccos (Real.sqrt y)) k))+
    realMean (fun k => MeanTest.pairing (baseProfile w (Real.arccos (Real.sqrt y)))
      (quadraticSeries w v forward backward (Real.arccos (Real.sqrt y)) k)))/2 = _
  linarith only [h]

/-- Every summand of the source quadratic test is identified with its actual
infinite Fourier form, after the required reflection average. -/
theorem reflected_quadraticMean_eq_spectral {w : ℂ} {v : ZMod N → ℂ} {e y : ℝ}
    (he : 0 ≤ e) (hw : ‖w‖ ≤ SpectralTail.radius)
    (hfull : ∀ k, ‖w+v k‖ ≤ SpectralTail.radius) (hv : ∀ k, ‖v k‖ ≤ e)
    (hy : y ∈ Set.Icc (0:ℝ) 1) (K c p q : ℝ) :
    (quadraticMean w v (Real.arccos (Real.sqrt y)) K c p q+
      quadraticMean w v (-Real.arccos (Real.sqrt y)) K c p q)/2 =
      ∑ ω, complexValue (spectralForm (ZMod.stdAddChar ω).re (K*p) (c*q)
        (Certificates.Spectral.fullRaw w (ZMod.stdAddChar ω).re y))
        (coefficient (fun k => ((v k).re:ℂ)) ω) (coefficient (fun k => ((v k).im:ℂ)) ω) := by
  have hp := reflected_secondVariation_pairing he hw hfull hv hy
  have he' := reflected_linearSeries_real_component_energy he hw hfull hv hy
  have hv' := reflected_linearValue_square he hw hfull hv hy
  have hd := reflected_linearValue_deriv_square he hw hfull hv hy
  change (realMean (fun k => normSq (firstVariation w v (Real.arccos (Real.sqrt y)) k))+
    realMean (fun k => normSq (firstVariation w v (-Real.arccos (Real.sqrt y)) k)))/2 = _ at he'
  simp_rw [← full_valueForm_eq w _ hy] at hv'
  simp_rw [← full_derivativeForm_eq] at hd
  have hrearrange : (quadraticMean w v (Real.arccos (Real.sqrt y)) K c p q+
      quadraticMean w v (-Real.arccos (Real.sqrt y)) K c p q)/2 =
      (realMean (fun k => MeanTest.pairing (baseProfile w (Real.arccos (Real.sqrt y)))
          (secondVariation w v (Real.arccos (Real.sqrt y)) k))+
        realMean (fun k => MeanTest.pairing (baseProfile w (-Real.arccos (Real.sqrt y)))
          (secondVariation w v (-Real.arccos (Real.sqrt y)) k)))/2+
      ScalarComparison.centralRetention*((realMean (fun k => normSq (firstVariation w v (Real.arccos (Real.sqrt y)) k))+
        realMean (fun k => normSq (firstVariation w v (-Real.arccos (Real.sqrt y)) k)))/2)+
      K*p*((realMean (fun k => (linearValue w v (Real.arccos (Real.sqrt y)) k)^2)+
        realMean (fun k => (linearValue w v (-Real.arccos (Real.sqrt y)) k)^2))/2)+
      c*q*((realMean (fun k => (deriv (fun z => linearValue w v z k) (Real.arccos (Real.sqrt y)))^2)+
        realMean (fun k => (deriv (fun z => linearValue w v z k) (-Real.arccos (Real.sqrt y)))^2))/2) := by
    rw [quadraticMean_expand,quadraticMean_expand]
    ring
  rw [hrearrange,hp,he',hv',hd]
  simp only [ScalarComparison.centralRetention,Finset.mul_sum,← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro ω _
  rw [spectralForm,complexValue_add,complexValue_add,complexValue_scale,complexValue_scale,
    complexValue_central,full_energy_eq]
  unfold complexValue
  ring

/-- At the zero angle, reflection averaging is the original quadratic mean. -/
theorem quadraticMean_zero_eq_spectral {w : ℂ} {v : ZMod N → ℂ} {e : ℝ}
    (he : 0 ≤ e) (hw : ‖w‖ ≤ SpectralTail.radius)
    (hfull : ∀ k, ‖w+v k‖ ≤ SpectralTail.radius) (hv : ∀ k, ‖v k‖ ≤ e)
    (K c p q : ℝ) :
    quadraticMean w v 0 K c p q =
      ∑ ω, complexValue (spectralForm (ZMod.stdAddChar ω).re (K*p) (c*q)
        (Certificates.Spectral.fullRaw w (ZMod.stdAddChar ω).re 1))
        (coefficient (fun k => ((v k).re:ℂ)) ω) (coefficient (fun k => ((v k).im:ℂ)) ω) := by
  have h := reflected_quadraticMean_eq_spectral he hw hfull hv
    (by norm_num : (1:ℝ) ∈ Set.Icc 0 1) K c p q
  simp only [Real.sqrt_one,Real.arccos_one,neg_zero] at h
  linarith only [h]

/-- The full source weighted quadratic mean equals the actual infinite
Fourier energy. All product, differentiation, conjugation, reflection, and
Fourier identities are discharged for every positive cyclic period. -/
theorem weightedQuadraticMean_eq_fourierEnergy {w : ℂ} {v : ZMod N → ℂ} {e y : ℝ}
    (he : 0 ≤ e) (hw : ‖w‖ ≤ SpectralTail.radius)
    (hfull : ∀ k, ‖w+v k‖ ≤ SpectralTail.radius) (hv : ∀ k, ‖v k‖ ≤ e)
    (hy : y ∈ Set.Icc (0:ℝ) 1) (weight : ℝ) :
    weightedQuadraticMean w v y weight = fourierEnergy w y weight v := by
  rw [weightedQuadraticMean,fourierEnergy_weighted,quadraticMean_zero_eq_spectral he hw hfull hv]
  simp only [zeroForm,interiorForm]
  rw [← reflected_quadraticMean_eq_spectral he hw hfull hv hy (1/5) (17/500) (7/10) (3/4)]
  ring

end Erdos513.CyclicFourier
