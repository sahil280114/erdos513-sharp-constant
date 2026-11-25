/-
The actual infinite raw spectral series in Section12 of the sharp
maximum-term manuscript of Howe--Huffman--Kohlmeyer--Kruer.
The tail errors below are the differences of these convergent complex sums
and their first nine terms. They are not independent assumed errors.
-/
import Erdos513.SpectralPolynomials
import Erdos513.SpectralTail
import Erdos513.CurvatureProfiles
import Mathlib.Analysis.Normed.Group.InfiniteSum

namespace Erdos513.RawSpectral

open scoped BigOperators
open SpectralPolynomials

noncomputable section

inductive Kind
  | H | Hp | U | V | Up | Vp | Zraw
  deriving DecidableEq, Repr

def degreeLoss : Kind → ℕ
  | .H | .Hp => 0
  | .U | .V | .Up | .Vp => 1
  | .Zraw => 2

def coefficient (kind : Kind) (n : ℕ) (X y : ℝ) : ℝ :=
  match kind with
  | .H => 2*cosTerm n y
  | .Hp => -2*(2*(n:ℝ)+1)*sinTerm n y
  | .U => 2*cosTerm n y*pCoeff n X
  | .V => 2*sinTerm n y*sCoeff n X
  | .Up => -2*(2*(n:ℝ)+1)*sinTerm n y*pCoeff n X
  | .Vp => 2*(2*(n:ℝ)+1)*cosTerm n y*sCoeff n X
  | .Zraw => cosTerm n y*kCoeff n X

def term (kind : Kind) (w : ℂ) (X y : ℝ) (n : ℕ) : ℂ :=
  w^(Theta.triangular n-degreeLoss kind)*(coefficient kind n X y:ℂ)

def full (kind : Kind) (w : ℂ) (X y : ℝ) : ℂ :=
  ∑' n : ℕ, term kind w X y n

def finitePart (kind : Kind) (w : ℂ) (X y : ℝ) : ℂ :=
  ∑ n ∈ Finset.range 9, term kind w X y n

def error (kind : Kind) (w : ℂ) (X y : ℝ) : ℂ :=
  full kind w X y - finitePart kind w X y

theorem degreeLoss_le (kind : Kind) : degreeLoss kind ≤ 3 := by cases kind <;> decide

theorem scalar_product_bound (n j : ℕ) (hj : j ≤ 2) (a p : ℝ)
    (ha : |a| ≤ 1) (hp : |p| ≤ ((n:ℝ)+1)^6) :
    |2*(2*(n:ℝ)+1)^j*a*p| ≤ 2*((n:ℝ)+1)^6*(2*(n:ℝ)+1)^2 := by
  have hn0 : (0:ℝ) ≤ n := Nat.cast_nonneg n
  have hf : 0 ≤ 2*(n:ℝ)+1 := by positivity
  have hjp : (2*(n:ℝ)+1)^j ≤ (2*(n:ℝ)+1)^2 :=
    pow_le_pow_right₀ (by linarith) hj
  rw [abs_mul, abs_mul, abs_mul, abs_of_pos (by norm_num : (0:ℝ)<2),
    abs_of_nonneg (pow_nonneg hf j)]
  calc
    _ ≤ 2*(2*(n:ℝ)+1)^2*1*((n:ℝ)+1)^6 := by gcongr
    _ = _ := by ring

theorem abs_coefficient_le (kind : Kind) (n : ℕ)
    {X y : ℝ} (hX : X ∈ Set.Icc (-1:ℝ) 1) (hy : y ∈ Set.Icc (0:ℝ) 1) :
    |coefficient kind n X y| ≤ 2*((n:ℝ)+1)^6*(2*(n:ℝ)+1)^2 := by
  have hn0 : (0:ℝ) ≤ n := Nat.cast_nonneg n
  have hn1 : (1:ℝ) ≤ (n:ℝ)+1 := by linarith
  have h1 : |(1:ℝ)| ≤ ((n:ℝ)+1)^6 := by simpa using one_le_pow₀ hn1
  have h36 : ((n:ℝ)+1)^3 ≤ ((n:ℝ)+1)^6 := pow_le_pow_right₀ hn1 (by omega)
  have hc := abs_cosTerm_le_one n hy
  have hs := abs_sinTerm_le_one n hy
  have hp := (abs_pCoeff_le n hX).trans h36
  have hq := (abs_sCoeff_le n hX).trans h36
  cases kind with
  | H => simpa [coefficient] using scalar_product_bound n 0 (by omega) _ 1 hc h1
  | Hp =>
      have h := scalar_product_bound n 1 (by omega) _ 1 hs h1
      simpa [coefficient, abs_mul, abs_neg] using h
  | U => simpa [coefficient] using scalar_product_bound n 0 (by omega) _ _ hc hp
  | V => simpa [coefficient] using scalar_product_bound n 0 (by omega) _ _ hs hq
  | Up =>
      have h := scalar_product_bound n 1 (by omega) _ _ hs hp
      simpa [coefficient, abs_mul, abs_neg] using h
  | Vp => simpa [coefficient] using scalar_product_bound n 1 (by omega) _ _ hc hq
  | Zraw =>
      have hk := abs_kCoeff_le n hX
      have hf : (1:ℝ) ≤ (2*(n:ℝ)+1)^2 := one_le_pow₀ (by linarith)
      calc
        _ = |cosTerm n y| * |kCoeff n X| := abs_mul _ _
        _ ≤ 1*((n:ℝ)+1)^6 := mul_le_mul hc hk (abs_nonneg _) (by norm_num)
        _ ≤ _ := by nlinarith [mul_le_mul_of_nonneg_left hf (by positivity : 0≤((n:ℝ)+1)^6)]

theorem norm_term_le_majorant (kind : Kind) (n : ℕ)
    {w : ℂ} {X y : ℝ} (hw : ‖w‖ ≤ SpectralTail.radius)
    (hX : X ∈ Set.Icc (-1:ℝ) 1) (hy : y ∈ Set.Icc (0:ℝ) 1) :
    ‖term kind w X y n‖ ≤ SpectralTail.majorant n := by
  have hcoef := abs_coefficient_le kind n hX hy
  have hpow : ‖w‖^(Theta.triangular n-degreeLoss kind) ≤
      SpectralTail.radius^(Theta.triangular n-3) := by
    calc
      _ ≤ SpectralTail.radius^(Theta.triangular n-degreeLoss kind) :=
        pow_le_pow_left₀ (norm_nonneg _) hw _
      _ ≤ _ := pow_le_pow_of_le_one SpectralTail.radius_pos.le
        SpectralTail.radius_lt_one.le (Nat.sub_le_sub_left (degreeLoss_le kind) _)
  rw [term, norm_mul, norm_pow, Complex.norm_real, Real.norm_eq_abs]
  calc
    _ ≤ SpectralTail.radius^(Theta.triangular n-3)*
        (2*((n:ℝ)+1)^6*(2*(n:ℝ)+1)^2) :=
      mul_le_mul hpow hcoef (abs_nonneg _) (pow_nonneg SpectralTail.radius_pos.le _)
    _ = _ := by unfold SpectralTail.majorant; ring

theorem summable_tail (kind : Kind) {w : ℂ} {X y : ℝ}
    (hw : ‖w‖ ≤ SpectralTail.radius)
    (hX : X ∈ Set.Icc (-1:ℝ) 1) (hy : y ∈ Set.Icc (0:ℝ) 1) :
    Summable (fun n : ℕ => term kind w X y (n+9)) :=
  SpectralTail.summable_majorant_shift.of_norm_bounded (fun _n => norm_term_le_majorant kind _ hw hX hy)

theorem summable_terms (kind : Kind) {w : ℂ} {X y : ℝ}
    (hw : ‖w‖ ≤ SpectralTail.radius)
    (hX : X ∈ Set.Icc (-1:ℝ) 1) (hy : y ∈ Set.Icc (0:ℝ) 1) :
    Summable (term kind w X y) :=
  (summable_nat_add_iff 9).mp (summable_tail kind hw hX hy)

theorem error_eq_tail (kind : Kind) {w : ℂ} {X y : ℝ}
    (hw : ‖w‖ ≤ SpectralTail.radius)
    (hX : X ∈ Set.Icc (-1:ℝ) 1) (hy : y ∈ Set.Icc (0:ℝ) 1) :
    error kind w X y = ∑' n : ℕ, term kind w X y (n+9) := by
  have h := (summable_terms kind hw hX hy).sum_add_tsum_nat_add 9
  change finitePart kind w X y + ∑' n : ℕ, term kind w X y (n+9) = full kind w X y at h
  unfold error
  rw [← h]
  ring

/-- The actual omitted complex tails satisfy the finite certificate's allowance. -/
theorem norm_error_lt (kind : Kind) {w : ℂ} {X y : ℝ}
    (hw : ‖w‖ ≤ SpectralTail.radius)
    (hX : X ∈ Set.Icc (-1:ℝ) 1) (hy : y ∈ Set.Icc (0:ℝ) 1) :
    ‖error kind w X y‖ < (1/10^12:ℝ) := by
  rw [error_eq_tail kind hw hX hy]
  exact (tsum_of_norm_bounded SpectralTail.summable_majorant_shift.hasSum
    (fun n => norm_term_le_majorant kind _ hw hX hy)).trans_lt SpectralTail.majorant_tail_lt

theorem error_coordinates (kind : Kind) {w : ℂ} {X y : ℝ}
    (hw : ‖w‖ ≤ SpectralTail.radius)
    (hX : X ∈ Set.Icc (-1:ℝ) 1) (hy : y ∈ Set.Icc (0:ℝ) 1) :
    |(error kind w X y).re| < (1/10^12:ℝ) ∧
      |(error kind w X y).im| < (1/10^12:ℝ) := by
  have h := norm_error_lt kind hw hX hy
  exact ⟨(Complex.abs_re_le_norm _).trans_lt h, (Complex.abs_im_le_norm _).trans_lt h⟩

theorem full_eq_finite_add_error (kind : Kind) (w : ℂ) (X y : ℝ) :
    full kind w X y = finitePart kind w X y + error kind w X y := by
  unfold error
  ring

theorem norm_curvature_le {q t : ℝ}
    (hq : q ∈ Set.Icc (28010/100000:ℝ) (28040/100000:ℝ)) :
    ‖(q:ℂ)*Theta.arc t‖ ≤ SpectralTail.radius := by
  have hq0 : 0 ≤ q := by linarith [hq.1]
  simp only [norm_mul,Theta.norm_arc,Complex.norm_real,Real.norm_eq_abs,
    abs_of_nonneg hq0,mul_one]
  unfold SpectralTail.radius
  linarith [hq.2]

/-- The raw value sum is the actual constant-curvature bilateral profile. -/
theorem full_H_eq_profile (w : ℂ) (X : ℝ) {y : ℝ}
    (hy : y ∈ Set.Icc (0:ℝ) 1) (k : ℤ) :
    full .H w X y = CurvatureProfiles.profile (fun _ => w) k (Real.arccos (Real.sqrt y)) := by
  rw [CurvatureProfiles.profile_const]
  apply tsum_congr
  intro n
  simp only [term,degreeLoss,coefficient,Nat.sub_zero,cosTerm_eq_cos n hy,Complex.ofReal_mul,
    Complex.ofReal_ofNat]
  ring

end
end Erdos513.RawSpectral
