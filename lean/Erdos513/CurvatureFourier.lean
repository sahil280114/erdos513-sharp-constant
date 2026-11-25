/-
The actual first product variation and its infinite cyclic Fourier multiplier.
This connects the production curvature-profile definitions to the raw `U,V`
series of Section 12 of Howe--Huffman--Kohlmeyer--Kruer, Hexagon2611.00583v1.
New formalization prepared with AI assistance, November 2026.
Released under the Apache License 2.0.
-/
import Erdos513.CyclicFourierSpectral
import Erdos513.CurvatureVariations
import Erdos513.RawSpectralAnalytic

namespace Erdos513.CyclicFourier

open scoped BigOperators
open CurvatureVariations CyclicProducts VariationSeries RawSpectralAnalytic

variable {N : ℕ} [NeZero N]

theorem coefficient_finset_sum {ι : Type*} (s : Finset ι) (v : ι → ZMod N → ℂ) (ω : ZMod N) :
    coefficient (fun k => ∑ i ∈ s, v i k) ω = ∑ i ∈ s, coefficient (v i) ω := by
  simp only [coefficient_apply,Finset.mul_sum]
  rw [Finset.sum_comm]

/-- Fourier transformation commutes with an actually summable series on the
finite cyclic domain. The summability hypothesis is pointwise and explicit. -/
theorem coefficient_tsum (v : ℕ → ZMod N → ℂ)
    (hs : ∀ k, Summable (fun n => v n k)) (ω : ZMod N) :
    coefficient (fun k => ∑' n, v n k) ω = ∑' n, coefficient (v n) ω := by
  rw [coefficient_apply]
  simp_rw [← tsum_mul_left]
  rw [← Summable.tsum_finsetSum (fun k _ => (hs k).mul_left (ZMod.stdAddChar (-(k*ω))))]
  rw [← tsum_mul_left]
  apply tsum_congr
  intro n
  exact (coefficient_apply (v n) ω).symm

theorem coefficient_weightedLinear_shift (w : ℂ) (v : ZMod N → ℂ)
    (s : ℕ → ZMod N) (n : ℕ) (ω : ZMod N) :
    coefficient (weightedLinear w v (fun r => Equiv.addRight (s r)) n) ω =
      w^(Theta.triangular n-1)*
        (∑ r ∈ Finset.range n, ((n-r:ℕ):ℂ)*ZMod.stdAddChar (s r*ω))*coefficient v ω := by
  have hf : weightedLinear w v (fun r => Equiv.addRight (s r)) n =
      fun k => w^(Theta.triangular n-1)*
        ∑ r ∈ Finset.range n, ((n-r:ℕ):ℂ)*shift v (s r) k := by
    funext k
    rw [weightedLinear_eq]
    rfl
  rw [hf,coefficient_const_mul,coefficient_finset_sum]
  simp_rw [coefficient_const_mul,coefficient_shift]
  rw [mul_assoc,Finset.sum_mul]
  congr 1
  apply Finset.sum_congr rfl
  intro r _
  ring

/-- Exact Fourier symbol of one production first-variation term. -/
theorem coefficient_linearTerm (w : ℂ) (v : ZMod N → ℂ) (n : ℕ) (x : ℝ) (ω : ZMod N) :
    coefficient (linearTerm w v forward backward n x) ω =
      Complex.exp (((-frequencyAngle ω/2:ℝ):ℂ)*Complex.I)*
        ((Real.cos (frequencyAngle ω/2):ℂ)*
          cosineTerm w 1 (fun m => 2*SpectralPolynomials.pCoeff m (ZMod.stdAddChar ω).re) n x-
         (Real.sin (frequencyAngle ω/2):ℂ)*
          sineTerm w 1 (fun m => 2*SpectralPolynomials.sCoeff m (ZMod.stdAddChar ω).re) n x)*
        coefficient v ω := by
  change coefficient (fun k => plusWeight n 0 x*weightedLinear w v forward n k+
    minusWeight n 0 x*weightedLinear w v backward n k) ω = _
  rw [coefficient_add,coefficient_const_mul,coefficient_const_mul]
  change plusWeight n 0 x*coefficient (weightedLinear w v (fun r => Equiv.addRight (r:ZMod N)) n) ω+
    minusWeight n 0 x*coefficient (weightedLinear w v (fun r => Equiv.addRight (-1-(r:ZMod N))) n) ω = _
  rw [coefficient_weightedLinear_shift,coefficient_weightedLinear_shift]
  have hsum :
      plusWeight n 0 x*(w^(Theta.triangular n-1)*
        (∑ r ∈ Finset.range n, ((n-r:ℕ):ℂ)*ZMod.stdAddChar ((r:ZMod N)*ω))*coefficient v ω)+
      minusWeight n 0 x*(w^(Theta.triangular n-1)*
        (∑ r ∈ Finset.range n, ((n-r:ℕ):ℂ)*ZMod.stdAddChar ((-1-(r:ZMod N))*ω))*coefficient v ω) =
      w^(Theta.triangular n-1)*
        (∑ r ∈ Finset.range n, ((n-r:ℕ):ℂ)*
          (plusWeight n 0 x*ZMod.stdAddChar ((r:ZMod N)*ω)+
            minusWeight n 0 x*ZMod.stdAddChar ((-1-(r:ZMod N))*ω)))*coefficient v ω := by
    simp only [Finset.mul_sum,Finset.sum_mul,mul_add,add_mul,Finset.sum_add_distrib]
    congr 1 <;> apply Finset.sum_congr rfl <;> intro r _ <;> ring
  rw [hsum]
  have hp : plusWeight n 0 x = Complex.exp (((frequency n*x:ℝ):ℂ)*Complex.I) := by
    simp only [plusWeight,pow_zero,one_mul,CurvatureProfiles.phase,frequency]
  have hm : minusWeight n 0 x = Complex.exp (((-(frequency n*x):ℝ):ℂ)*Complex.I) := by
    simp only [minusWeight,pow_zero,one_mul,CurvatureProfiles.phase,frequency,mul_neg]
  rw [hp,hm,weighted_paired_shift_symbol]
  simp only [cosineTerm,sineTerm]
  push_cast
  ring

/-- The actual infinite first variation has the computed multiplier. The
series exchange uses the proved summability of the production variation. -/
theorem coefficient_linearSeries {w : ℂ} {v : ZMod N → ℂ} {e : ℝ}
    (he : 0 ≤ e) (hw : ‖w‖ ≤ SpectralTail.radius)
    (hfull : ∀ k, ‖w+v k‖ ≤ SpectralTail.radius) (hv : ∀ k, ‖v k‖ ≤ e)
    (x : ℝ) (ω : ZMod N) :
    coefficient (linearSeries w v forward backward x) ω =
      Complex.exp (((-frequencyAngle ω/2:ℝ):ℂ)*Complex.I)*
        ((Real.cos (frequencyAngle ω/2):ℂ)*
          cosineSeries w 1 (fun n => 2*SpectralPolynomials.pCoeff n (ZMod.stdAddChar ω).re) x-
         (Real.sin (frequencyAngle ω/2):ℂ)*
          sineSeries w 1 (fun n => 2*SpectralPolynomials.sCoeff n (ZMod.stdAddChar ω).re) x)*
        coefficient v ω := by
  have hu := summable_cosineTerms 1 (by omega) hw
    (coefficient_p_bound (frequencyCoordinate_mem ω)) x
  have hs := summable_sineTerms 1 (by omega) hw
    (coefficient_s_bound (frequencyCoordinate_mem ω)) x
  have hu1 : Summable (fun n : ℕ =>
      cosineTerm w 1 (fun m => 2*SpectralPolynomials.pCoeff m (ZMod.stdAddChar ω).re) (n+1) x) :=
    (summable_nat_add_iff 1).2 hu
  have hs1 : Summable (fun n : ℕ =>
      sineTerm w 1 (fun m => 2*SpectralPolynomials.sCoeff m (ZMod.stdAddChar ω).re) (n+1) x) :=
    (summable_nat_add_iff 1).2 hs
  have hu0 : cosineTerm w 1 (fun m => 2*SpectralPolynomials.pCoeff m (ZMod.stdAddChar ω).re) 0 x = 0 := by
    simp [cosineTerm,SpectralPolynomials.pCoeff]
  have hs0 : sineTerm w 1 (fun m => 2*SpectralPolynomials.sCoeff m (ZMod.stdAddChar ω).re) 0 x = 0 := by
    simp [sineTerm,SpectralPolynomials.sCoeff]
  have huSum : (∑' n : ℕ, cosineTerm w 1
      (fun m => 2*SpectralPolynomials.pCoeff m (ZMod.stdAddChar ω).re) (n+1) x) =
      cosineSeries w 1 (fun m => 2*SpectralPolynomials.pCoeff m (ZMod.stdAddChar ω).re) x := by
    have h := hu.tsum_eq_zero_add
    rw [hu0,zero_add] at h
    exact h.symm
  have hsSum : (∑' n : ℕ, sineTerm w 1
      (fun m => 2*SpectralPolynomials.sCoeff m (ZMod.stdAddChar ω).re) (n+1) x) =
      sineSeries w 1 (fun m => 2*SpectralPolynomials.sCoeff m (ZMod.stdAddChar ω).re) x := by
    have h := hs.tsum_eq_zero_add
    rw [hs0,zero_add] at h
    exact h.symm
  change coefficient (fun k => ∑' n : ℕ, linearTerm w v forward backward (n+1) x k) ω = _
  rw [coefficient_tsum _ (fun k => summable_linearTerm he hw hfull hv forward backward x k)]
  simp_rw [coefficient_linearTerm]
  rw [tsum_mul_right,tsum_mul_left,
    (hu1.mul_left _).tsum_sub (hs1.mul_left _),tsum_mul_left,tsum_mul_left,huSum,hsSum]

/-- At the actual nonnegative active angle, the multiplier is expressed in the
same convergent `RawSpectral.U,V` series used by the matrix certificates. -/
theorem coefficient_linearSeries_raw {w : ℂ} {v : ZMod N → ℂ} {e y : ℝ}
    (he : 0 ≤ e) (hw : ‖w‖ ≤ SpectralTail.radius)
    (hfull : ∀ k, ‖w+v k‖ ≤ SpectralTail.radius) (hv : ∀ k, ‖v k‖ ≤ e)
    (hy : y ∈ Set.Icc (0:ℝ) 1) (ω : ZMod N) :
    coefficient (linearSeries w v forward backward (Real.arccos (Real.sqrt y))) ω =
      Complex.exp (((-frequencyAngle ω/2:ℝ):ℂ)*Complex.I)*
        ((Real.cos (frequencyAngle ω/2):ℂ)*RawSpectral.full .U w (ZMod.stdAddChar ω).re y-
         (Real.sin (frequencyAngle ω/2):ℂ)*RawSpectral.full .V w (ZMod.stdAddChar ω).re y)*
        coefficient v ω := by
  rw [raw_U_eq_cosineSeries w _ hy,raw_V_eq_sineSeries w _ hy]
  exact coefficient_linearSeries he hw hfull hv _ ω

theorem cosineSeries_neg (w : ℂ) (loss : ℕ) (a : ℕ → ℝ) (x : ℝ) :
    cosineSeries w loss a (-x) = cosineSeries w loss a x := by
  simp only [cosineSeries,cosineTerm,mul_neg,Real.cos_neg]

theorem sineSeries_neg (w : ℂ) (loss : ℕ) (a : ℕ → ℝ) (x : ℝ) :
    sineSeries w loss a (-x) = -sineSeries w loss a x := by
  simp only [sineSeries,sineTerm,mul_neg,Real.sin_neg,Complex.ofReal_neg,tsum_neg]

theorem normSq_half_phase (ω : ZMod N) :
    Complex.normSq (Complex.exp (((-frequencyAngle ω/2:ℝ):ℂ)*Complex.I)) = 1 := by
  rw [Complex.normSq_eq_norm_sq,Complex.norm_exp_ofReal_mul_I,one_pow]

/-- Actual squared first-variation energy, after removing the unit half-phase. -/
theorem linearSeries_parseval {w : ℂ} {v : ZMod N → ℂ} {e : ℝ}
    (he : 0 ≤ e) (hw : ‖w‖ ≤ SpectralTail.radius)
    (hfull : ∀ k, ‖w+v k‖ ≤ SpectralTail.radius) (hv : ∀ k, ‖v k‖ ≤ e) (x : ℝ) :
    realMean (fun k => Complex.normSq (linearSeries w v forward backward x k)) =
      ∑ ω, Complex.normSq
        ((Real.cos (frequencyAngle ω/2):ℂ)*
          cosineSeries w 1 (fun n => 2*SpectralPolynomials.pCoeff n (ZMod.stdAddChar ω).re) x-
         (Real.sin (frequencyAngle ω/2):ℂ)*
          sineSeries w 1 (fun n => 2*SpectralPolynomials.sCoeff n (ZMod.stdAddChar ω).re) x)*
        Complex.normSq (coefficient v ω) := by
  rw [parseval_normSq]
  simp_rw [coefficient_linearSeries he hw hfull hv,Complex.normSq_mul,normSq_half_phase,one_mul]

theorem reflected_square_identity (θ : ℝ) (U V : ℂ) :
    (Complex.normSq ((Real.cos (θ/2):ℂ)*U-(Real.sin (θ/2):ℂ)*V)+
      Complex.normSq ((Real.cos (θ/2):ℂ)*U+(Real.sin (θ/2):ℂ)*V))/2 =
      Complex.normSq U*((1+Real.cos θ)/2)+Complex.normSq V*((1-Real.cos θ)/2) := by
  have hc := Real.cos_two_mul (θ/2)
  rw [show 2*(θ/2)=θ by ring] at hc
  have hs := Real.sin_sq_add_cos_sq (θ/2)
  simp only [Complex.normSq_apply,Complex.sub_re,Complex.sub_im,Complex.add_re,Complex.add_im,
    Complex.mul_re,Complex.mul_im,Complex.ofReal_re,Complex.ofReal_im,zero_mul,add_zero,sub_zero]
  have h1 : Real.cos (θ/2)^2 = (1+Real.cos θ)/2 := by linarith
  have h2 : Real.sin (θ/2)^2 = (1-Real.cos θ)/2 := by linarith
  linear_combination
    (U.re^2+U.im^2)*h1 + (V.re^2+V.im^2)*h2

noncomputable def rawEnergy (w : ℂ) (X y : ℝ) : ℝ :=
  Complex.normSq (RawSpectral.full .U w X y)*((1+X)/2)+
    Complex.normSq (RawSpectral.full .V w X y)*((1-X)/2)

/-- The reflection-averaged energy of the actual infinite first variation is
exactly the raw scalar spectral energy times the actual Fourier mode energy. -/
theorem reflected_linearSeries_energy {w : ℂ} {v : ZMod N → ℂ} {e y : ℝ}
    (he : 0 ≤ e) (hw : ‖w‖ ≤ SpectralTail.radius)
    (hfull : ∀ k, ‖w+v k‖ ≤ SpectralTail.radius) (hv : ∀ k, ‖v k‖ ≤ e)
    (hy : y ∈ Set.Icc (0:ℝ) 1) :
    (realMean (fun k => Complex.normSq
        (linearSeries w v forward backward (Real.arccos (Real.sqrt y)) k))+
      realMean (fun k => Complex.normSq
        (linearSeries w v forward backward (-Real.arccos (Real.sqrt y)) k)))/2 =
      ∑ ω, rawEnergy w (ZMod.stdAddChar ω).re y*Complex.normSq (coefficient v ω) := by
  rw [linearSeries_parseval he hw hfull hv,linearSeries_parseval he hw hfull hv]
  simp_rw [cosineSeries_neg,sineSeries_neg,mul_neg,sub_neg_eq_add]
  rw [← Finset.sum_add_distrib,Finset.sum_div]
  apply Finset.sum_congr rfl
  intro ω _
  rw [← raw_U_eq_cosineSeries w _ hy,← raw_V_eq_sineSeries w _ hy]
  calc
    _ = ((Complex.normSq ((Real.cos (frequencyAngle ω/2):ℂ)*RawSpectral.full .U w (ZMod.stdAddChar ω).re y-
            (Real.sin (frequencyAngle ω/2):ℂ)*RawSpectral.full .V w (ZMod.stdAddChar ω).re y)+
          Complex.normSq ((Real.cos (frequencyAngle ω/2):ℂ)*RawSpectral.full .U w (ZMod.stdAddChar ω).re y+
            (Real.sin (frequencyAngle ω/2):ℂ)*RawSpectral.full .V w (ZMod.stdAddChar ω).re y))/2)*
          Complex.normSq (coefficient v ω) := by ring
    _ = _ := by rw [reflected_square_identity,← character_re_eq_cos]; rfl

theorem frequencyCoordinate_neg (ω : ZMod N) :
    (ZMod.stdAddChar (-ω)).re = (ZMod.stdAddChar ω).re := by
  rw [AddChar.map_neg_eq_conj]
  rfl

/-- The actual reflected first-variation energy is the scalar `E I` form on
the two real components of the deviation, including self-opposite modes. -/
theorem reflected_linearSeries_real_component_energy {w : ℂ} {v : ZMod N → ℂ} {e y : ℝ}
    (he : 0 ≤ e) (hw : ‖w‖ ≤ SpectralTail.radius)
    (hfull : ∀ k, ‖w+v k‖ ≤ SpectralTail.radius) (hv : ∀ k, ‖v k‖ ≤ e)
    (hy : y ∈ Set.Icc (0:ℝ) 1) :
    (realMean (fun k => Complex.normSq
        (linearSeries w v forward backward (Real.arccos (Real.sqrt y)) k))+
      realMean (fun k => Complex.normSq
        (linearSeries w v forward backward (-Real.arccos (Real.sqrt y)) k)))/2 =
      ∑ ω, rawEnergy w (ZMod.stdAddChar ω).re y*
        (Complex.normSq (coefficient (fun k => ((v k).re:ℂ)) ω)+
          Complex.normSq (coefficient (fun k => ((v k).im:ℂ)) ω)) := by
  rw [reflected_linearSeries_energy he hw hfull hv hy]
  have h := even_weight_real_component_energy (fun k => (v k).re) (fun k => (v k).im)
    (fun ω => rawEnergy w (ZMod.stdAddChar ω).re y)
    (fun ω => by rw [frequencyCoordinate_neg])
  have heq : (fun k => ((v k).re:ℂ)+Complex.I*((v k).im:ℂ)) = v := by
    funext k
    apply Complex.ext <;> simp
  rw [heq] at h
  exact h

theorem rms_sq_eq_realMean_normSq (v : ZMod N → ℂ) :
    ProductAverages.rms v^2 = realMean (fun k => Complex.normSq (v k)) := by
  rw [ProductAverages.rms_sq]
  simp only [realMean,ZMod.card,Complex.normSq_eq_norm_sq,div_eq_mul_inv,mul_comm]

/-- Averaging the actual first variation is the constant-perturbation
variation, expressed by the zero-frequency raw `U` series. -/
theorem mean_linearSeries_raw {w : ℂ} {v : ZMod N → ℂ} {e y : ℝ}
    (he : 0 ≤ e) (hw : ‖w‖ ≤ SpectralTail.radius)
    (hfull : ∀ k, ‖w+v k‖ ≤ SpectralTail.radius) (hv : ∀ k, ‖v k‖ ≤ e)
    (hy : y ∈ Set.Icc (0:ℝ) 1) :
    mean (linearSeries w v forward backward (Real.arccos (Real.sqrt y))) =
      RawSpectral.full .U w 1 y*mean v := by
  have h := coefficient_linearSeries_raw he hw hfull hv hy (0:ZMod N)
  simpa [frequencyAngle] using h

end Erdos513.CyclicFourier
