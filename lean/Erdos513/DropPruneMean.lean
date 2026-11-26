/- The angular mean of the model norm of the known-coefficient test vector
`X+z+ξz², Yz³`: Parseval for the test polynomial and for its square gives the
mean and the variance of the squared norm, and the pointwise majorant of
`DropPruneScalar` integrates to the paper's bound.
Original mathematics: Will Howe, Grant Huffman, Jensen Kohlmeyer, Liam Kruer,
Hexagon 2611.00583v1, Section 10 (tex 570-575). Reused Lean foundations:
Tejasvi Singh Tomar (Apache-2.0). Prepared with AI assistance. -/
import Erdos513.DropPruneScalar
import Erdos513.DropPruneMiddle

namespace Erdos513.DropPrune
open Complex SurrogateDModels DropParameters ThreeKnotProfiles
open SurrogateNorms SurrogateCoefficientMean
open MixedArithmeticMean (average average_mono average_add average_mul average_const)
open scoped BigOperators
noncomputable section

variable {f : ℂ → ℂ}

theorem character_nat (k : ℕ) (θ : ℝ) : Fejer.character (k:ℤ) θ=Fejer.character 1 θ^k := by
  induction k with
  | zero => simp
  | succ k ih => rw [Nat.cast_add_one,Fejer.character_add,ih,pow_succ]

theorem polynomial_three (u : Fin 3 → ℂ) (θ : ℝ) :
    PlateauFourier.polynomial u θ=u 0+u 1*Fejer.character 1 θ+u 2*Fejer.character 1 θ^2 := by
  simp only [PlateauFourier.polynomial,character_nat,Fin.sum_univ_three]
  show u 0*Fejer.character 1 θ^0+u 1*Fejer.character 1 θ^1+u 2*Fejer.character 1 θ^2=_
  ring

theorem polynomial_five (w : Fin 5 → ℂ) (θ : ℝ) :
    PlateauFourier.polynomial w θ=w 0+w 1*Fejer.character 1 θ+w 2*Fejer.character 1 θ^2+
      w 3*Fejer.character 1 θ^3+w 4*Fejer.character 1 θ^4 := by
  simp only [PlateauFourier.polynomial,character_nat,Fin.sum_univ_five]
  show w 0*Fejer.character 1 θ^0+w 1*Fejer.character 1 θ^1+w 2*Fejer.character 1 θ^2+
    w 3*Fejer.character 1 θ^3+w 4*Fejer.character 1 θ^4=_
  ring

/-- Coefficients of the square of a three-term polynomial. -/
def squareCoefficients (u : Fin 3 → ℂ) : Fin 5 → ℂ :=
  ![u 0^2,2*u 0*u 1,2*u 0*u 2+u 1^2,2*u 1*u 2,u 2^2]

theorem sq_polynomial_three (u : Fin 3 → ℂ) (θ : ℝ) :
    PlateauFourier.polynomial u θ*PlateauFourier.polynomial u θ=
      PlateauFourier.polynomial (squareCoefficients u) θ := by
  rw [polynomial_three,polynomial_five]
  show _=u 0^2+2*u 0*u 1*Fejer.character 1 θ+(2*u 0*u 2+u 1^2)*Fejer.character 1 θ^2+
    2*u 1*u 2*Fejer.character 1 θ^3+u 2^2*Fejer.character 1 θ^4
  ring

/-- Parseval: the mean of the squared modulus. -/
theorem average_normSq_three (u : Fin 3 → ℂ) :
    average (fun θ => ‖PlateauFourier.polynomial u θ‖^2)=‖u 0‖^2+‖u 1‖^2+‖u 2‖^2 := by
  have h := PlateauFourier.meanSq_polynomial u
  rw [Fin.sum_univ_three] at h
  exact h

/-- Parseval for the squared polynomial: the mean of the fourth power of the modulus. -/
theorem average_normSq_sq_three (u : Fin 3 → ℂ) :
    average (fun θ => (‖PlateauFourier.polynomial u θ‖^2)^2)=
      ‖u 0^2‖^2+‖2*u 0*u 1‖^2+‖2*u 0*u 2+u 1^2‖^2+‖2*u 1*u 2‖^2+‖u 2^2‖^2 := by
  have h := PlateauFourier.meanSq_polynomial (squareCoefficients u)
  rw [Fin.sum_univ_five] at h
  have e : (fun θ => (‖PlateauFourier.polynomial u θ‖^2)^2)=
      fun θ => ‖PlateauFourier.polynomial (squareCoefficients u) θ‖^2 := by
    funext θ
    rw [←sq_polynomial_three,norm_mul]
    ring
  rw [e]
  exact h

theorem average_quadratic {g : ℝ → ℝ} (hg : Continuous g) (c0 c1 c2 : ℝ) :
    average (fun θ => c0+c1*g θ+c2*(g θ)^2)=
      c0+c1*average g+c2*average (fun θ => (g θ)^2) := by
  rw [average_add (f:=fun θ => c0+c1*g θ) (g:=fun θ => c2*(g θ)^2)
      (continuous_const.add (continuous_const.mul hg)) (continuous_const.mul (hg.pow 2)),
    average_add (f:=fun _ => c0) (g:=fun θ => c1*g θ) continuous_const
      (continuous_const.mul hg),average_const,average_mul,average_mul]

theorem average_le_of_quadratic {F g : ℝ → ℝ} (hF : Continuous F) (hg : Continuous g)
    (c0 c1 c2 : ℝ) (h : ∀ θ, F θ≤c0+c1*g θ+c2*(g θ)^2) :
    average F≤c0+c1*average g+c2*average (fun θ => (g θ)^2) := by
  rw [←average_quadratic hg]
  exact average_mono hF ((continuous_const.add (continuous_const.mul hg)).add
    (continuous_const.mul (hg.pow 2))) h

/-- The three coefficients `Xφ₀, φ₁, φ₂` of the first component of the test vector. -/
def fCoefficients (K : LocalKnots f) (X : ℝ) : Fin 3 → ℂ :=
  ![(X:ℂ)*phase f (K.index 0),phase f (K.index 1),phase f (K.index 2)]

theorem evaluate_testVector_zero (K : LocalKnots f) (X Y θ : ℝ) :
    evaluate (testVector K X Y) θ 0=PlateauFourier.polynomial (fCoefficients K X) θ := rfl

theorem evaluate_testVector_one (K : LocalKnots f) (X Y θ : ℝ) :
    evaluate (testVector K X Y) θ 1=(Y:ℂ)*phase f (K.index 3) := by
  have h : evaluate (testVector K X Y) θ 1=
      PlateauFourier.polynomial ![(Y:ℂ)*phase f (K.index 3),0,0] θ := rfl
  rw [h,polynomial_three]
  show (Y:ℂ)*phase f (K.index 3)+0*Fejer.character 1 θ+0*Fejer.character 1 θ^2=_
  ring

theorem norm_fCoefficients (K : LocalKnots f) {X : ℝ} (hX : 0≤X) :
    ‖fCoefficients K X 0‖=X ∧ ‖fCoefficients K X 1‖=1 ∧ ‖fCoefficients K X 2‖=1 := by
  refine ⟨?_,norm_phase_index K 1,norm_phase_index K 2⟩
  show ‖(X:ℂ)*phase f (K.index 0)‖=X
  rw [norm_mul,norm_phase_index,mul_one,Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg hX]

/-- The middle coefficient of the squared polynomial carries the phase `ξ`. -/
theorem norm_cross (K : LocalKnots f) (X : ℝ) :
    ‖2*fCoefficients K X 0*fCoefficients K X 2+fCoefficients K X 1^2‖^2=
      4*X^2+1+4*X*(xi K).re := by
  show ‖2*((X:ℂ)*phase f (K.index 0))*phase f (K.index 2)+phase f (K.index 1)^2‖^2=_
  have h1 := norm_phase_index K 1
  have hne := phase_ne_zero K 1
  have hxi : phase f (K.index 0)*phase f (K.index 2)=xi K*phase f (K.index 1)^2 := by
    rw [xi,div_mul_cancel₀ _ (pow_ne_zero 2 hne)]
  have e : 2*((X:ℂ)*phase f (K.index 0))*phase f (K.index 2)+phase f (K.index 1)^2=
      phase f (K.index 1)^2*(2*(X:ℂ)*xi K+1) := by
    linear_combination (2*(X:ℂ))*hxi
  have hsq : (xi K).re*(xi K).re+(xi K).im*(xi K).im=1 := by
    rw [←Complex.normSq_apply,←Complex.sq_norm,norm_xi,one_pow]
  rw [e,norm_mul,norm_pow,h1,one_pow,one_mul,Complex.sq_norm,Complex.normSq_apply]
  simp only [Complex.add_re,Complex.add_im,Complex.mul_re,Complex.mul_im,Complex.ofReal_re,
    Complex.ofReal_im,Complex.one_re,Complex.one_im,Complex.re_ofNat,Complex.im_ofNat]
  linear_combination (4*X^2)*hsq

/-- The angular mean of the model norm of the known-coefficient test vector is
at most the paper's bound `√N-V/(2√N(√M+√N)²)-η(2+X²)Y²/M^{3/2}`. -/
theorem value_testVector_le (K : LocalKnots f) (m : Model) {X Y : ℝ} (hX : 0≤X)
    (hY : 0≤Y) :
    value (sampleNorm m) (testVector K X Y)≤knownBound (eta m) X Y (xi K).re := by
  obtain ⟨hu0,hu1,hu2⟩ := norm_fCoefficients K hX
  have hg : Continuous (fun θ : ℝ => ‖PlateauFourier.polynomial (fCoefficients K X) θ‖^2) :=
    (PlateauFourier.continuous_polynomial _).norm.pow 2
  have hpt : ∀ θ, (sampleNorm m).complex (evaluate (testVector K X Y) θ)≤
      domC0 X (Real.sqrt (knownN X Y)) (Real.sqrt (knownM X Y))+
      domC1 (eta m) X Y (knownM X Y) (Real.sqrt (knownN X Y)) (Real.sqrt (knownM X Y))*
        ‖PlateauFourier.polynomial (fCoefficients K X) θ‖^2+
      domC2 (Real.sqrt (knownN X Y)) (Real.sqrt (knownM X Y))*
        (‖PlateauFourier.polynomial (fCoefficients K X) θ‖^2)^2 := by
    intro θ
    have hz0 : ‖evaluate (testVector K X Y) θ 0‖≤2+X := by
      rw [evaluate_testVector_zero]
      refine (PlateauFourier.norm_polynomial_le _ θ).trans (le_of_eq ?_)
      rw [Fin.sum_univ_three,hu0,hu1,hu2]
      ring
    have hz1 : ‖evaluate (testVector K X Y) θ 1‖=Y := by
      rw [evaluate_testVector_one,norm_mul,norm_phase_index,mul_one,Complex.norm_real,
        Real.norm_eq_abs,abs_of_nonneg hY]
    have h := pointwise_le m (evaluate (testVector K X Y) θ) hz0 hz1
    rw [evaluate_testVector_zero,dominating_eq] at h
    exact h
  have h := average_le_of_quadratic
    (F:=fun θ => (sampleNorm m).complex (evaluate (testVector K X Y) θ))
    (g:=fun θ => ‖PlateauFourier.polynomial (fCoefficients K X) θ‖^2)
    ((sampleNorm m).continuous_complex.comp (continuous_evaluate (testVector K X Y))) hg
    _ _ _ hpt
  rw [average_normSq_three,average_normSq_sq_three,norm_cross] at h
  simp only [norm_pow,norm_mul,Complex.norm_ofNat,hu0,hu1,hu2] at h
  have e := dominating_mean (eta m:ℝ) X Y (knownM X Y) (Real.sqrt (knownN X Y))
    (Real.sqrt (knownM X Y)) (xi K).re
  unfold knownBound knownV
  rw [←e]
  refine h.trans (le_of_eq ?_)
  ring

end
end Erdos513.DropPrune
