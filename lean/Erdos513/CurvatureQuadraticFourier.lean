/-
The actual second product variation and its cyclic Fourier pairing.
This connects production curvature variations to the convergent `Zraw` series
of Section 12 of Howe--Huffman--Kohlmeyer--Kruer, Hexagon2611.00583v1.
New formalization prepared with AI assistance, November 2026.
Released under the Apache License 2.0.
-/
import Erdos513.CurvatureFourier
import Erdos513.CyclicQuadraticSymbols
import Erdos513.CurvatureMeanTest

namespace Erdos513.CyclicFourier

open Complex
open scoped BigOperators
open CurvatureVariations CyclicProducts VariationSeries RawSpectralAnalytic
local notation "cj" => (starRingEnd ℂ)

variable {N : ℕ} [NeZero N]

theorem mean_finset_sum {ι : Type*} (s : Finset ι) (v : ι → ZMod N → ℂ) :
    mean (fun k => ∑ i ∈ s, v i k) = ∑ i ∈ s, mean (v i) := by
  simpa only [coefficient_zero] using coefficient_finset_sum s v (0:ZMod N)

theorem mean_sub (v w : ZMod N → ℂ) :
    mean (fun k => v k-w k) = mean v-mean w := by
  simp only [mean,Finset.sum_sub_distrib,mul_sub]

theorem mean_shift (v : ZMod N → ℂ) (r : ZMod N) : mean (shift v r) = mean v := by
  simpa using coefficient_shift v r 0

theorem mean_tsum (v : ℕ → ZMod N → ℂ) (hs : ∀ k, Summable (fun n => v n k)) :
    mean (fun k => ∑' n, v n k) = ∑' n, mean (v n) := by
  simpa only [coefficient_zero] using coefficient_tsum v hs (0:ZMod N)

/-- The finite weighted shift sum, before multiplying by a base-power. -/
noncomputable def weightedShift (v : ZMod N → ℂ) (s : ℕ → ZMod N) (n : ℕ) (k : ZMod N) : ℂ :=
  ∑ r ∈ Finset.range n, ((n-r:ℕ):ℂ)*v (k+s r)

noncomputable def weightedSymbol (s : ℕ → ZMod N) (n : ℕ) (ω : ZMod N) : ℂ :=
  ∑ r ∈ Finset.range n, ((n-r:ℕ):ℂ)*ZMod.stdAddChar (s r*ω)

theorem coefficient_weightedShift (v : ZMod N → ℂ) (s : ℕ → ZMod N) (n : ℕ) (ω : ZMod N) :
    coefficient (weightedShift v s n) ω = weightedSymbol s n ω*coefficient v ω := by
  unfold weightedShift weightedSymbol
  rw [coefficient_finset_sum]
  simp_rw [coefficient_const_mul]
  change (∑ r ∈ Finset.range n, ((n-r:ℕ):ℂ)*coefficient (shift v (s r)) ω) = _
  simp_rw [coefficient_shift]
  rw [Finset.sum_mul]
  apply Finset.sum_congr rfl
  intro r _
  ring

theorem weightedSymbol_neg (s : ℕ → ZMod N) (n : ℕ) (ω : ZMod N) :
    weightedSymbol s n (-ω) = cj (weightedSymbol s n ω) := by
  simp only [weightedSymbol,map_sum,map_mul,map_natCast,mul_neg,AddChar.map_neg_eq_conj]

theorem mean_weightedShift_sq (v : ZMod N → ℂ) (s : ℕ → ZMod N) (n : ℕ) :
    mean (fun k => (weightedShift v s n k)^2) =
      ∑ ω, coefficient v (-ω)*coefficient v ω*(normSq (weightedSymbol s n ω):ℂ) := by
  simp only [pow_two]
  rw [mean_mul]
  simp_rw [coefficient_weightedShift,weightedSymbol_neg]
  apply Finset.sum_congr rfl
  intro ω _
  rw [normSq_eq_conj_mul_self]
  ring

theorem mean_weighted_shift_diagonal (v : ZMod N → ℂ) (s : ℕ → ZMod N) (n : ℕ) :
    mean (fun k => ∑ r ∈ Finset.range n, ((n-r:ℕ):ℂ)*(v (k+s r))^2) =
      (Theta.triangular n:ℂ)*(∑ ω, coefficient v (-ω)*coefficient v ω) := by
  rw [mean_finset_sum]
  simp_rw [mean_const_mul]
  have hmean (r : ℕ) : mean (fun k => (v (k+s r))^2) =
      ∑ ω, coefficient v (-ω)*coefficient v ω := by
    change mean (shift (fun k => (v k)^2) (s r)) = _
    rw [mean_shift]
    simpa only [pow_two] using mean_mul v v
  simp_rw [hmean]
  rw [← Finset.sum_mul]
  congr 1
  exact_mod_cast CurvatureProfiles.sum_weights n

/-- The actual second product coefficient has the bilinear Fourier multiplier
given by the squared shift symbol minus its diagonal multiplicity. -/
theorem mean_weightedQuadratic_shift (w : ℂ) (v : ZMod N → ℂ)
    (s : ℕ → ZMod N) (n : ℕ) :
    2*mean (weightedQuadratic w v (fun r => Equiv.addRight (s r)) n) =
      w^(Theta.triangular n-2)*
        ∑ ω, coefficient v (-ω)*coefficient v ω*
          ((normSq (weightedSymbol s n ω):ℂ)-(Theta.triangular n:ℂ)) := by
  rw [← mean_const_mul]
  have he : (fun k => 2*weightedQuadratic w v (fun r => Equiv.addRight (s r)) n k) =
      fun k => w^(Theta.triangular n-2)*
        ((weightedShift v s n k)^2-
          ∑ r ∈ Finset.range n, ((n-r:ℕ):ℂ)*(v (k+s r))^2) := by
    funext k
    rw [weightedQuadratic_eq_square_sub_diagonal]
    rfl
  rw [he,mean_const_mul,mean_sub,mean_weightedShift_sq,mean_weighted_shift_diagonal]
  congr 1
  simp only [Finset.sum_sub_distrib,Finset.sum_mul,Finset.mul_sum,mul_sub]
  congr 1
  apply Finset.sum_congr rfl
  intro ω _
  ring

theorem weightedSymbol_backward (n : ℕ) (ω : ZMod N) :
    weightedSymbol (fun r => -1-(r:ZMod N)) n ω =
      ZMod.stdAddChar (-ω)*cj (weightedSymbol (fun r => (r:ZMod N)) n ω) := by
  have hc (r : ℕ) : ZMod.stdAddChar ((-1-(r:ZMod N))*ω) =
      ZMod.stdAddChar (-ω)*cj (ZMod.stdAddChar ((r:ZMod N)*ω)) := by
    rw [← AddChar.map_neg_eq_conj,← AddChar.map_add_eq_mul]
    congr 1
    ring
  simp only [weightedSymbol,map_sum,map_mul,map_natCast,Finset.mul_sum,hc]
  apply Finset.sum_congr rfl
  intro r _
  ring

theorem normSq_weightedSymbol_backward (n : ℕ) (ω : ZMod N) :
    normSq (weightedSymbol (fun r => -1-(r:ZMod N)) n ω) =
      normSq (weightedSymbol (fun r => (r:ZMod N)) n ω) := by
  rw [weightedSymbol_backward,normSq_mul,CyclicMoments.normSq_stdAddChar,one_mul]
  simp

theorem mean_weightedQuadratic_of_kCoeff (w : ℂ) (v : ZMod N → ℂ)
    (s : ℕ → ZMod N) (n : ℕ)
    (hs : ∀ ω, normSq (weightedSymbol s n ω)-(Theta.triangular n:ℝ) =
      2*SpectralPolynomials.kCoeff n (ZMod.stdAddChar ω).re) :
    mean (weightedQuadratic w v (fun r => Equiv.addRight (s r)) n) =
      w^(Theta.triangular n-2)*
        ∑ ω, coefficient v (-ω)*coefficient v ω*
          (SpectralPolynomials.kCoeff n (ZMod.stdAddChar ω).re:ℂ) := by
  apply mul_left_cancel₀ (by norm_num : (2:ℂ) ≠ 0)
  rw [mean_weightedQuadratic_shift]
  have hc (ω : ZMod N) : (normSq (weightedSymbol s n ω):ℂ)-(Theta.triangular n:ℂ) =
      2*(SpectralPolynomials.kCoeff n (ZMod.stdAddChar ω).re:ℂ) := by
    exact_mod_cast hs ω
  simp_rw [hc]
  simp only [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro ω _
  ring

/-- Actual forward-product quadratic mean, with the exact `K_n` coefficient. -/
theorem mean_weightedQuadratic_forward (w : ℂ) (v : ZMod N → ℂ) (n : ℕ) :
    mean (weightedQuadratic w v forward n) =
      w^(Theta.triangular n-2)*
        ∑ ω, coefficient v (-ω)*coefficient v ω*
          (SpectralPolynomials.kCoeff n (ZMod.stdAddChar ω).re:ℂ) := by
  apply mean_weightedQuadratic_of_kCoeff
  intro ω
  exact (kCoeff_eq_weighted_character_square n ω).symm

/-- The reflected product has the identical quadratic mean, including the
unit shift by `-1` in its actual production definition. -/
theorem mean_weightedQuadratic_backward (w : ℂ) (v : ZMod N → ℂ) (n : ℕ) :
    mean (weightedQuadratic w v backward n) =
      w^(Theta.triangular n-2)*
        ∑ ω, coefficient v (-ω)*coefficient v ω*
          (SpectralPolynomials.kCoeff n (ZMod.stdAddChar ω).re:ℂ) := by
  apply mean_weightedQuadratic_of_kCoeff
  intro ω
  rw [normSq_weightedSymbol_backward]
  exact (kCoeff_eq_weighted_character_square n ω).symm

/-- The exact mean of one production quadratic variation term. -/
theorem mean_quadraticTerm (w : ℂ) (v : ZMod N → ℂ) (n : ℕ) (x : ℝ) :
    mean (quadraticTerm w v forward backward n x) =
      2*∑ ω, coefficient v (-ω)*coefficient v ω*
        cosineTerm w 2 (fun m => SpectralPolynomials.kCoeff m (ZMod.stdAddChar ω).re) n x := by
  change mean (fun k => plusWeight n 0 x*weightedQuadratic w v forward n k+
    minusWeight n 0 x*weightedQuadratic w v backward n k) = _
  rw [mean_add,mean_const_mul,mean_const_mul,
    mean_weightedQuadratic_forward,mean_weightedQuadratic_backward,← add_mul]
  have hp : plusWeight n 0 x+minusWeight n 0 x = (2*Real.cos (frequency n*x):ℂ) := by
    simpa only [plusWeight,minusWeight,pow_zero,one_mul,frequency] using CurvatureProfiles.phase_pair n x
  rw [hp]
  simp only [cosineTerm,Finset.mul_sum,ofReal_mul,ofReal_ofNat]
  apply Finset.sum_congr rfl
  intro ω _
  ring

theorem coefficient_k_bound {X : ℝ} (hX : X ∈ Set.Icc (-1:ℝ) 1) (n : ℕ) :
    |SpectralPolynomials.kCoeff n X| ≤ 2*((n:ℝ)+1)^6 := by
  have h := SpectralPolynomials.abs_kCoeff_le n hX
  nlinarith [pow_nonneg (by positivity : (0:ℝ) ≤ (n:ℝ)+1) 6]

/-- The actual infinite quadratic variation, averaged over the cyclic domain,
pairs opposite Fourier modes against its convergent cosine series. -/
theorem mean_quadraticSeries {w : ℂ} {v : ZMod N → ℂ} {e : ℝ}
    (he : 0 ≤ e) (hw : ‖w‖ ≤ SpectralTail.radius)
    (hfull : ∀ k, ‖w+v k‖ ≤ SpectralTail.radius) (hv : ∀ k, ‖v k‖ ≤ e) (x : ℝ) :
    mean (quadraticSeries w v forward backward x) =
      2*∑ ω, coefficient v (-ω)*coefficient v ω*
        cosineSeries w 2 (fun n => SpectralPolynomials.kCoeff n (ZMod.stdAddChar ω).re) x := by
  have hs (ω : ZMod N) := summable_cosineTerms 2 (by omega) hw
    (coefficient_k_bound (frequencyCoordinate_mem ω)) x
  have hs1 (ω : ZMod N) : Summable (fun n : ℕ => cosineTerm w 2
      (fun m => SpectralPolynomials.kCoeff m (ZMod.stdAddChar ω).re) (n+1) x) :=
    (summable_nat_add_iff 1).2 (hs ω)
  have hsum (ω : ZMod N) : (∑' n : ℕ, cosineTerm w 2
      (fun m => SpectralPolynomials.kCoeff m (ZMod.stdAddChar ω).re) (n+1) x) =
      cosineSeries w 2 (fun m => SpectralPolynomials.kCoeff m (ZMod.stdAddChar ω).re) x := by
    have h := (hs ω).tsum_eq_zero_add
    have hz : cosineTerm w 2 (fun m => SpectralPolynomials.kCoeff m (ZMod.stdAddChar ω).re) 0 x = 0 := by
      simp [cosineTerm,SpectralPolynomials.kCoeff]
    rw [hz,zero_add] at h
    exact h.symm
  change mean (fun k => ∑' n : ℕ, quadraticTerm w v forward backward (n+1) x k) = _
  rw [mean_tsum _ (fun k => summable_quadraticTerm he hw hfull hv forward backward x k)]
  simp_rw [mean_quadraticTerm]
  rw [tsum_mul_left,Summable.tsum_finsetSum (fun ω _ => (hs1 ω).mul_left _)]
  simp_rw [tsum_mul_left,hsum]

theorem raw_Zraw_eq_cosineSeries (w : ℂ) (X : ℝ) {y : ℝ} (hy : y ∈ Set.Icc (0:ℝ) 1) :
    RawSpectral.full .Zraw w X y =
      cosineSeries w 2 (fun n => SpectralPolynomials.kCoeff n X) (Real.arccos (Real.sqrt y)) := by
  apply tsum_congr
  intro n
  simp only [RawSpectral.term,RawSpectral.coefficient,RawSpectral.degreeLoss,cosineTerm,frequency,
    SpectralPolynomials.cosTerm_eq_cos n hy]
  push_cast
  ring

/-- The actual quadratic variation has exactly the `Zraw` pairing used in the
spectral matrix, with no assumed Fourier representation. -/
theorem mean_quadraticSeries_raw {w : ℂ} {v : ZMod N → ℂ} {e y : ℝ}
    (he : 0 ≤ e) (hw : ‖w‖ ≤ SpectralTail.radius)
    (hfull : ∀ k, ‖w+v k‖ ≤ SpectralTail.radius) (hv : ∀ k, ‖v k‖ ≤ e)
    (hy : y ∈ Set.Icc (0:ℝ) 1) :
    mean (quadraticSeries w v forward backward (Real.arccos (Real.sqrt y))) =
      2*∑ ω, coefficient v (-ω)*coefficient v ω*RawSpectral.full .Zraw w (ZMod.stdAddChar ω).re y := by
  simp_rw [raw_Zraw_eq_cosineSeries w _ hy]
  exact mean_quadraticSeries he hw hfull hv _

theorem mean_quadraticSeries_neg {w : ℂ} {v : ZMod N → ℂ} {e : ℝ}
    (he : 0 ≤ e) (hw : ‖w‖ ≤ SpectralTail.radius)
    (hfull : ∀ k, ‖w+v k‖ ≤ SpectralTail.radius) (hv : ∀ k, ‖v k‖ ≤ e) (x : ℝ) :
    mean (quadraticSeries w v forward backward (-x)) =
      mean (quadraticSeries w v forward backward x) := by
  rw [mean_quadraticSeries he hw hfull hv,mean_quadraticSeries he hw hfull hv]
  simp_rw [cosineSeries_neg]

theorem realMean_re (v : ZMod N → ℂ) :
    realMean (fun k => (v k).re) = (mean v).re := by
  simp [mean,realMean,Complex.mul_re]

theorem realMean_const_mul (a : ℝ) (v : ZMod N → ℝ) :
    realMean (fun k => a*v k) = a*realMean v := by
  simp only [realMean,← Finset.mul_sum]
  ring

theorem realMean_pairing (H : ℂ) (v : ZMod N → ℂ) :
    realMean (fun k => MeanTest.pairing H (v k)) = MeanTest.pairing H (mean v) := by
  unfold MeanTest.pairing
  rw [realMean_const_mul,realMean_re,mean_const_mul]

theorem coefficient_components (v : ZMod N → ℂ) (ω : ZMod N) :
    coefficient v ω = coefficient (fun k => ((v k).re:ℂ)) ω+
      Complex.I*coefficient (fun k => ((v k).im:ℂ)) ω := by
  have he : v = fun k => ((v k).re:ℂ)+Complex.I*((v k).im:ℂ) := by
    funext k
    apply Complex.ext <;> simp
  conv_lhs => rw [he,coefficient_add,coefficient_const_mul]

theorem real_component_bilinear_pair (Z a b : ℂ) :
    (Z*((cj a+Complex.I*cj b)*(a+Complex.I*b))).re =
      hermitianQuadratic Z.re (-Z.im) (-Z.re) a b := by
  simp only [hermitianQuadratic,normSq_apply,add_re,add_im,mul_re,mul_im,
    I_re,I_im,conj_re,conj_im,zero_mul,one_mul,zero_sub,zero_add]
  ring

theorem coefficient_bilinear_pair (v : ZMod N → ℂ) (Z : ℂ) (ω : ZMod N) :
    (Z*(coefficient v (-ω)*coefficient v ω)).re =
      hermitianQuadratic Z.re (-Z.im) (-Z.re)
        (coefficient (fun k => ((v k).re:ℂ)) ω)
        (coefficient (fun k => ((v k).im:ℂ)) ω) := by
  rw [coefficient_components v (-ω),coefficient_components v ω,
    real_coefficient_neg,real_coefficient_neg]
  exact real_component_bilinear_pair _ _ _

/-- Exact real pairing of the actual second variation with a constant base
value, expressed on the actual two real Fourier components. -/
theorem quadraticSeries_pairing_real_components {w : ℂ} {v : ZMod N → ℂ} {e y : ℝ}
    (he : 0 ≤ e) (hw : ‖w‖ ≤ SpectralTail.radius)
    (hfull : ∀ k, ‖w+v k‖ ≤ SpectralTail.radius) (hv : ∀ k, ‖v k‖ ≤ e)
    (hy : y ∈ Set.Icc (0:ℝ) 1) (H : ℂ) :
    realMean (fun k => MeanTest.pairing H
      (quadraticSeries w v forward backward (Real.arccos (Real.sqrt y)) k)) =
      ∑ ω, hermitianQuadratic
        (4*cj H*RawSpectral.full .Zraw w (ZMod.stdAddChar ω).re y).re
        (-(4*cj H*RawSpectral.full .Zraw w (ZMod.stdAddChar ω).re y).im)
        (-(4*cj H*RawSpectral.full .Zraw w (ZMod.stdAddChar ω).re y).re)
        (coefficient (fun k => ((v k).re:ℂ)) ω)
        (coefficient (fun k => ((v k).im:ℂ)) ω) := by
  rw [realMean_pairing,mean_quadraticSeries_raw he hw hfull hv hy]
  have heq : cj H*(2*∑ ω, coefficient v (-ω)*coefficient v ω*
      RawSpectral.full .Zraw w (ZMod.stdAddChar ω).re y) =
      ∑ ω, (2*cj H*RawSpectral.full .Zraw w (ZMod.stdAddChar ω).re y)*
        (coefficient v (-ω)*coefficient v ω) := by
    simp only [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro ω _
    ring
  change 2*(cj H*(2*∑ ω, coefficient v (-ω)*coefficient v ω*
    RawSpectral.full .Zraw w (ZMod.stdAddChar ω).re y)).re = _
  rw [heq]
  simp only [Complex.re_sum,Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro ω _
  rw [← coefficient_bilinear_pair]
  norm_num [Complex.mul_re,Complex.mul_im]
  ring

end Erdos513.CyclicFourier
