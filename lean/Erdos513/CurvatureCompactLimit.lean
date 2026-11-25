/-
Compact extraction of genuine capped curvature models from finite arithmetic
Fourier samples whose fixed coefficient windows eventually match the actual
curvature products. The limit argument is the one in Section11 of
Howe--Huffman--Kohlmeyer--Kruer, Hexagon2611.00583v1.
Prepared with AI assistance.
-/
import Erdos513.CurvatureBesselLimit
import Erdos513.CurvatureCoefficientProducts
import Mathlib.Topology.Sequences

namespace Erdos513.CurvatureCompactLimit

open CurvatureProfiles CurvatureFourierLimit CurvatureBesselLimit
open CurvatureCoefficientProducts Fejer Filter
open scoped Topology

noncomputable section

/-- A genuine finite arithmetic projection on one capped circle. -/
structure Sample (C : ℝ) where
  function : ℂ → ℂ
  entire : Differentiable ℂ function
  radius : ℝ
  radius_pos : 0<radius
  normalizer : ℂ
  normalizer_ne : normalizer≠0
  cap : Mt51a.maxModulus function radius≤C*‖normalizer‖
  lower : ℤ
  step : ℕ
  step_pos : 0<step
  angle : ℝ

def Sample.value {C : ℝ} (s : Sample C) (j : ℤ) : ℂ :=
  Analytic.normalizedCoefficient s.function s.radius s.normalizer
    (s.lower+(s.step:ℤ)*j)*Fejer.character j s.angle

def samplesApproximation {b : ℤ → ℂ} {C : ℝ} (s : ℕ → Sample C)
    (hlim : ∀ j, Tendsto (fun m => (s m).value j) atTop (𝓝 (b j))) :
    EntireFourierApproximation b C where
  function m := (s m).function
  entire m := (s m).entire
  radius m := (s m).radius
  radius_pos m := (s m).radius_pos
  normalizer m := (s m).normalizer
  normalizer_ne m := (s m).normalizer_ne
  cap m := (s m).cap
  lower m := (s m).lower
  step m := (s m).step
  step_pos m := (s m).step_pos
  angle m := (s m).angle
  converges := hlim

theorem continuous_coefficient (k j : ℤ) :
    Continuous (fun w : Curvatures => coefficient w k j) := by
  unfold coefficient
  split_ifs
  · exact continuous_positiveProduct k (j.toNat-1)
  · exact continuous_negativeProduct k (-j).toNat

/-- Fixed finite product windows pass to a joint compact limit. The only
matching premise concerns genuine finite samples, and the infinite-series
norm cap follows from the proved Bessel/Fejer limit theorem. -/
theorem exists_capped_bilateral_limit {C : ℝ} (hC : C^2<3)
    (u : ℕ → Curvatures) (hu : ∀ m, boundedBy (u m) 1)
    (sample : ℕ → ℤ → Sample C)
    (hmatch : ∀ k j, ∀ᶠ m in atTop, (sample m k).value j=coefficient (u m) k j) :
    ∃ w : Curvatures, boundedBy w (Real.sqrt (C^2-2)) ∧
      (∀ k x, ‖profile w k x‖≤C) ∧
      ∃ φ : ℕ → ℕ, StrictMono φ ∧ Tendsto (u ∘ φ) atTop (𝓝 w) := by
  obtain ⟨w,hw,φ,hφ,hlim⟩ := (isCompact_boundedBy 1).tendsto_subseq hu
  have hc (k j : ℤ) : Tendsto (fun m => (sample (φ m) k).value j) atTop
      (𝓝 (coefficient w k j)) := by
    have hp := ((continuous_coefficient k j).tendsto w).comp hlim
    have he : (fun m => (sample (φ m) k).value j)=ᶠ[atTop]
        (fun m => coefficient (u (φ m)) k j) :=
      hφ.tendsto_atTop.eventually (hmatch k j)
    exact hp.congr' he.symm
  have ha (k : ℤ) : Nonempty (EntireFourierApproximation (coefficient w k) C) :=
    ⟨samplesApproximation (fun m => sample (φ m) k) (hc k)⟩
  have hb := profiles_capped_of_approximations hC ha
  exact ⟨w,hb.1,hb.2,φ,hφ,hlim⟩

def arithmeticCoefficients (f : ℂ → ℂ) (r : ℝ) (n : ℕ) (d : ℕ) (j : ℤ) : ℂ :=
  Mt51a.cc f r ((n:ℤ)+(d:ℤ)*j)

/-- At a genuine double knot, the angular gauge making both tied terms one
is realized by a sample with the actual cap and arithmetic frequencies. -/
theorem exists_sample_of_tie {f : ℂ → ℂ} (hf : Differentiable ℂ f)
    {r : ℝ} (hr : 0<r) {n d : ℕ} (hd : 0<d)
    (h0 : Mt51a.IsMax f r n) (h1 : Mt51a.IsMax f r (n+d)) {C : ℝ}
    (hcap : Mt51a.maxModulus f r≤C*Mt51a.maxTerm f r) :
    ∃ s : Sample C, s.function=f ∧ s.radius=r ∧ s.lower=(n:ℤ) ∧ s.step=d ∧
      ∀ j, s.value j=gaugedCoefficient (arithmeticCoefficients f r n d) 0 j := by
  let a := arithmeticCoefficients f r n d
  have ha0 : a 0=Mt51a.cc f r (n:ℤ) := by simp [a,arithmeticCoefficients]
  have ha1 : a 1=Mt51a.cc f r ((n+d:ℕ):ℤ) := by simp [a,arithmeticCoefficients]
  have ha0ne : a 0≠0 := by rw [ha0]; exact Analytic.cc_ne_zero_of_isMax hr h0
  have htie : ‖a (0+1)‖=‖a 0‖ := by
    rw [zero_add,ha0,ha1,Analytic.norm_cc_eq_maxTerm_of_isMax hr.le h0,
      Analytic.norm_cc_eq_maxTerm_of_isMax hr.le h1]
  obtain ⟨β,hβ⟩ := exists_gauge_angle a 0 ha0ne htie
  let s : Sample C := {
    function := f
    entire := hf
    radius := r
    radius_pos := hr
    normalizer := Mt51a.cc f r (n:ℤ)
    normalizer_ne := Analytic.cc_ne_zero_of_isMax hr h0
    cap := by rwa [Analytic.norm_cc_eq_maxTerm_of_isMax hr.le h0]
    lower := (n:ℤ)
    step := d
    step_pos := hd
    angle := β }
  refine ⟨s,rfl,rfl,rfl,rfl,fun j => ?_⟩
  rw [hβ j]
  simp only [Sample.value,s,Analytic.normalizedCoefficient,a,arithmeticCoefficients,
    zero_add,mul_zero,add_zero]

end
end Erdos513.CurvatureCompactLimit
