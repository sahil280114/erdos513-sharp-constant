/-
Termwise angular differentiation of the actual raw spectral series.
The source formulas are from Section12 of Howe--Huffman--Kohlmeyer--Kruer,
Hexagon2611.00583v1. New formalization prepared with AI assistance.
-/
import Erdos513.RawSpectral
import Mathlib.Analysis.Calculus.SmoothSeries
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.Analysis.Complex.RealDeriv

namespace Erdos513.RawSpectralAnalytic

open scoped BigOperators

noncomputable section

def frequency (n : ℕ) : ℝ := 2*(n:ℝ)+1

def cosineTerm (w : ℂ) (loss : ℕ) (a : ℕ → ℝ) (n : ℕ) (x : ℝ) : ℂ :=
  w^(Theta.triangular n-loss)*((a n*Real.cos (frequency n*x):ℝ):ℂ)

def sineTerm (w : ℂ) (loss : ℕ) (a : ℕ → ℝ) (n : ℕ) (x : ℝ) : ℂ :=
  w^(Theta.triangular n-loss)*((a n*Real.sin (frequency n*x):ℝ):ℂ)

def cosineDerivative (w : ℂ) (loss : ℕ) (a : ℕ → ℝ) (n : ℕ) (x : ℝ) : ℂ :=
  w^(Theta.triangular n-loss)*((-a n*frequency n*Real.sin (frequency n*x):ℝ):ℂ)

def sineDerivative (w : ℂ) (loss : ℕ) (a : ℕ → ℝ) (n : ℕ) (x : ℝ) : ℂ :=
  w^(Theta.triangular n-loss)*((a n*frequency n*Real.cos (frequency n*x):ℝ):ℂ)

def cosineSeries (w : ℂ) (loss : ℕ) (a : ℕ → ℝ) (x : ℝ) : ℂ :=
  ∑' n : ℕ, cosineTerm w loss a n x

def sineSeries (w : ℂ) (loss : ℕ) (a : ℕ → ℝ) (x : ℝ) : ℂ :=
  ∑' n : ℕ, sineTerm w loss a n x

theorem summable_majorant : Summable SpectralTail.majorant :=
  (summable_nat_add_iff 9).mp SpectralTail.summable_majorant_shift

theorem norm_power_mul_le (n loss : ℕ) (hloss : loss ≤ 3) {w : ℂ} {b : ℝ}
    (hw : ‖w‖ ≤ SpectralTail.radius)
    (hb : |b| ≤ 2*((n:ℝ)+1)^6*(frequency n)^2) :
    ‖w^(Theta.triangular n-loss)*(b:ℂ)‖ ≤ SpectralTail.majorant n := by
  have hp : ‖w‖^(Theta.triangular n-loss) ≤ SpectralTail.radius^(Theta.triangular n-3) := by
    calc
      _ ≤ SpectralTail.radius^(Theta.triangular n-loss) := pow_le_pow_left₀ (norm_nonneg _) hw _
      _ ≤ _ := pow_le_pow_of_le_one SpectralTail.radius_pos.le SpectralTail.radius_lt_one.le
        (Nat.sub_le_sub_left hloss _)
  rw [norm_mul,norm_pow,Complex.norm_real,Real.norm_eq_abs]
  exact (mul_le_mul hp hb (abs_nonneg _) (pow_nonneg SpectralTail.radius_pos.le _)).trans_eq
    (by unfold SpectralTail.majorant frequency; ring)

theorem coefficient_bound (n j : ℕ) (hj : j ≤ 2) {a b : ℝ}
    (ha : |a| ≤ 2*((n:ℝ)+1)^6) (hb : |b| ≤ 1) :
    |a*(frequency n)^j*b| ≤ 2*((n:ℝ)+1)^6*(frequency n)^2 := by
  have hn0 : (0:ℝ) ≤ n := Nat.cast_nonneg n
  have hf1 : 1 ≤ frequency n := by unfold frequency; linarith
  rw [abs_mul,abs_mul,abs_of_nonneg (pow_nonneg (by linarith : 0 ≤ frequency n) j)]
  calc
    _ ≤ (2*((n:ℝ)+1)^6)*(frequency n)^2*1 := by
      gcongr
    _ = _ := by ring

theorem cosineTerm_hasDerivAt (w : ℂ) (loss : ℕ) (a : ℕ → ℝ) (n : ℕ) (x : ℝ) :
    HasDerivAt (cosineTerm w loss a n) (cosineDerivative w loss a n x) x := by
  have h := ((((hasDerivAt_id x).const_mul (frequency n)).cos).const_mul (a n)).ofReal_comp.const_mul
    (w^(Theta.triangular n-loss))
  convert h using 1
  · ext z
    simp [cosineTerm]
  · simp only [cosineDerivative,id_eq,mul_one]
    push_cast
    ring

theorem sineTerm_hasDerivAt (w : ℂ) (loss : ℕ) (a : ℕ → ℝ) (n : ℕ) (x : ℝ) :
    HasDerivAt (sineTerm w loss a n) (sineDerivative w loss a n x) x := by
  have h := ((((hasDerivAt_id x).const_mul (frequency n)).sin).const_mul (a n)).ofReal_comp.const_mul
    (w^(Theta.triangular n-loss))
  convert h using 1
  · ext z
    simp [sineTerm]
  · simp only [sineDerivative,id_eq,mul_one]
    push_cast
    ring

theorem summable_cosineTerms (loss : ℕ) (hloss : loss ≤ 3) {w : ℂ} {a : ℕ → ℝ}
    (hw : ‖w‖ ≤ SpectralTail.radius) (ha : ∀ n, |a n| ≤ 2*((n:ℝ)+1)^6) (x : ℝ) :
    Summable (fun n => cosineTerm w loss a n x) := by
  apply summable_majorant.of_norm_bounded
  intro n
  unfold cosineTerm
  apply norm_power_mul_le n loss hloss hw
  simpa using coefficient_bound n 0 (by omega) (ha n) (Real.abs_cos_le_one (frequency n*x))

theorem summable_sineTerms (loss : ℕ) (hloss : loss ≤ 3) {w : ℂ} {a : ℕ → ℝ}
    (hw : ‖w‖ ≤ SpectralTail.radius) (ha : ∀ n, |a n| ≤ 2*((n:ℝ)+1)^6) (x : ℝ) :
    Summable (fun n => sineTerm w loss a n x) := by
  apply summable_majorant.of_norm_bounded
  intro n
  unfold sineTerm
  apply norm_power_mul_le n loss hloss hw
  simpa using coefficient_bound n 0 (by omega) (ha n) (Real.abs_sin_le_one (frequency n*x))

theorem hasDerivAt_cosineSeries (loss : ℕ) (hloss : loss ≤ 3) {w : ℂ} {a : ℕ → ℝ}
    (hw : ‖w‖ ≤ SpectralTail.radius) (ha : ∀ n, |a n| ≤ 2*((n:ℝ)+1)^6) (x : ℝ) :
    HasDerivAt (cosineSeries w loss a) (∑' n, cosineDerivative w loss a n x) x := by
  apply hasDerivAt_tsum summable_majorant (cosineTerm_hasDerivAt w loss a)
    _ (summable_cosineTerms loss hloss hw ha 0) x
  intro n z
  unfold cosineDerivative
  apply norm_power_mul_le n loss hloss hw
  have h := coefficient_bound n 1 (by omega) (ha n) (Real.abs_sin_le_one (frequency n*z))
  simpa [pow_one,abs_mul,abs_neg] using h

theorem hasDerivAt_sineSeries (loss : ℕ) (hloss : loss ≤ 3) {w : ℂ} {a : ℕ → ℝ}
    (hw : ‖w‖ ≤ SpectralTail.radius) (ha : ∀ n, |a n| ≤ 2*((n:ℝ)+1)^6) (x : ℝ) :
    HasDerivAt (sineSeries w loss a) (∑' n, sineDerivative w loss a n x) x := by
  apply hasDerivAt_tsum summable_majorant (sineTerm_hasDerivAt w loss a)
    _ (summable_sineTerms loss hloss hw ha 0) x
  intro n z
  unfold sineDerivative
  apply norm_power_mul_le n loss hloss hw
  simpa using coefficient_bound n 1 (by omega) (ha n) (Real.abs_cos_le_one (frequency n*z))

theorem coefficient_two_bound (n : ℕ) : |(2:ℝ)| ≤ 2*((n:ℝ)+1)^6 := by
  have hn0 : (0:ℝ) ≤ n := Nat.cast_nonneg n
  have h : (1:ℝ) ≤ ((n:ℝ)+1)^6 := one_le_pow₀ (by linarith)
  norm_num
  linarith

theorem coefficient_p_bound {X : ℝ} (hX : X ∈ Set.Icc (-1:ℝ) 1) (n : ℕ) :
    |2*SpectralPolynomials.pCoeff n X| ≤ 2*((n:ℝ)+1)^6 := by
  have hn0 : (0:ℝ) ≤ n := Nat.cast_nonneg n
  rw [abs_mul,abs_of_pos (by norm_num : (0:ℝ)<2)]
  gcongr
  exact (SpectralPolynomials.abs_pCoeff_le n hX).trans
    (pow_le_pow_right₀ (by linarith) (by omega))

theorem coefficient_s_bound {X : ℝ} (hX : X ∈ Set.Icc (-1:ℝ) 1) (n : ℕ) :
    |2*SpectralPolynomials.sCoeff n X| ≤ 2*((n:ℝ)+1)^6 := by
  have hn0 : (0:ℝ) ≤ n := Nat.cast_nonneg n
  rw [abs_mul,abs_of_pos (by norm_num : (0:ℝ)<2)]
  gcongr
  exact (SpectralPolynomials.abs_sCoeff_le n hX).trans
    (pow_le_pow_right₀ (by linarith) (by omega))

theorem cosineSeries_eq_profile (w : ℂ) (k : ℤ) :
    cosineSeries w 0 (fun _ => 2) = CurvatureProfiles.profile (fun _ => w) k := by
  funext x
  rw [CurvatureProfiles.profile_const]
  apply tsum_congr
  intro n
  simp only [cosineTerm,frequency,Nat.sub_zero,Complex.ofReal_mul,Complex.ofReal_ofNat]
  ring

/-- `Hp` is the actual angular derivative of the constant-curvature profile. -/
theorem profile_hasDerivAt_rawHp {w : ℂ} (hw : ‖w‖ ≤ SpectralTail.radius)
    (X : ℝ) {y : ℝ} (hy : y ∈ Set.Icc (0:ℝ) 1) (k : ℤ) :
    HasDerivAt (CurvatureProfiles.profile (fun _ => w) k)
      (RawSpectral.full .Hp w X y) (Real.arccos (Real.sqrt y)) := by
  have h := hasDerivAt_cosineSeries 0 (by omega) hw coefficient_two_bound (Real.arccos (Real.sqrt y))
  rw [cosineSeries_eq_profile w k] at h
  convert h using 1
  apply tsum_congr
  intro n
  simp only [RawSpectral.term,RawSpectral.coefficient,RawSpectral.degreeLoss,
    cosineDerivative,frequency,Nat.sub_zero,SpectralPolynomials.sinTerm_eq_sin n hy]

/-- The real-angle Fourier cosine sum equals the raw `U` series. -/
theorem raw_U_eq_cosineSeries (w : ℂ) (X : ℝ) {y : ℝ} (hy : y ∈ Set.Icc (0:ℝ) 1) :
    RawSpectral.full .U w X y =
      cosineSeries w 1 (fun n => 2*SpectralPolynomials.pCoeff n X) (Real.arccos (Real.sqrt y)) := by
  apply tsum_congr
  intro n
  simp only [RawSpectral.term,RawSpectral.coefficient,RawSpectral.degreeLoss,cosineTerm,frequency,
    SpectralPolynomials.cosTerm_eq_cos n hy]
  push_cast
  ring

/-- The real-angle Fourier sine sum equals the raw `V` series. -/
theorem raw_V_eq_sineSeries (w : ℂ) (X : ℝ) {y : ℝ} (hy : y ∈ Set.Icc (0:ℝ) 1) :
    RawSpectral.full .V w X y =
      sineSeries w 1 (fun n => 2*SpectralPolynomials.sCoeff n X) (Real.arccos (Real.sqrt y)) := by
  apply tsum_congr
  intro n
  simp only [RawSpectral.term,RawSpectral.coefficient,RawSpectral.degreeLoss,sineTerm,frequency,
    SpectralPolynomials.sinTerm_eq_sin n hy]
  push_cast
  ring

/-- `Up` is the actual angular derivative of the Fourier cosine sum. -/
theorem U_hasDerivAt_rawUp {w : ℂ} (hw : ‖w‖ ≤ SpectralTail.radius)
    {X y : ℝ} (hX : X ∈ Set.Icc (-1:ℝ) 1) (hy : y ∈ Set.Icc (0:ℝ) 1) :
    HasDerivAt (cosineSeries w 1 (fun n => 2*SpectralPolynomials.pCoeff n X))
      (RawSpectral.full .Up w X y) (Real.arccos (Real.sqrt y)) := by
  have h := hasDerivAt_cosineSeries 1 (by omega) hw (coefficient_p_bound hX) (Real.arccos (Real.sqrt y))
  convert h using 1
  apply tsum_congr
  intro n
  simp only [RawSpectral.term,RawSpectral.coefficient,RawSpectral.degreeLoss,cosineDerivative,frequency,
    SpectralPolynomials.sinTerm_eq_sin n hy]
  push_cast
  ring

/-- `Vp` is the actual angular derivative of the Fourier sine sum. -/
theorem V_hasDerivAt_rawVp {w : ℂ} (hw : ‖w‖ ≤ SpectralTail.radius)
    {X y : ℝ} (hX : X ∈ Set.Icc (-1:ℝ) 1) (hy : y ∈ Set.Icc (0:ℝ) 1) :
    HasDerivAt (sineSeries w 1 (fun n => 2*SpectralPolynomials.sCoeff n X))
      (RawSpectral.full .Vp w X y) (Real.arccos (Real.sqrt y)) := by
  have h := hasDerivAt_sineSeries 1 (by omega) hw (coefficient_s_bound hX) (Real.arccos (Real.sqrt y))
  convert h using 1
  apply tsum_congr
  intro n
  simp only [RawSpectral.term,RawSpectral.coefficient,RawSpectral.degreeLoss,sineDerivative,frequency,
    SpectralPolynomials.cosTerm_eq_cos n hy]
  push_cast
  ring

end
end Erdos513.RawSpectralAnalytic
