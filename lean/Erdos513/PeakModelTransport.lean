/- Attenuated three-knot duality for an abstract integer-mode column model.
A model with denominator `h` whose column `v` has scaled mode `μ` and actual
frequency `j` (relative to `K.index 1`) with `(E/h)·μ = j+hi-lo`, `E=K.gap 1`,
`lo,hi ≥ 0`, satisfies the hypotheses of
`LocalKnotsDuality.attenuated_margin_nonpos` with the two-sided attenuation
`((r₀/r₂)^hi, (r₀/r₁)^lo (r₁/r₂)^hi, (r₀/r₂)^lo)`: it equals 1 at the first knot
when `hi=0` (class `H` of Section 9.2) and at the last knot when `lo=0`
(class `G`, and Section 10).
Original mathematics: Will Howe, Grant Huffman, Jensen Kohlmeyer, Liam Kruer,
Hexagon 2611.00583v1, Sections 8 and 9.2. Reused Lean foundations: Tejasvi Singh
Tomar (Apache-2.0). Prepared with AI assistance. -/
import Erdos513.PeakModelParameters

namespace Erdos513.PeakModelTransport
open Complex SurrogateNorms SurrogateCoefficientMean SurrogateTransport SurrogateMonomialRows
open SurrogateFourierDuality LocalKnotsDuality DropModelParameters PeakModelParameters
open scoped BigOperators
noncomputable section

variable {f : ℂ → ℂ}

/-! ### Two-sided attenuation -/

/-- Attenuation of a residue class at the three knots: exponent `lo` about the
first knot and `hi` about the last knot. -/
def atten (K : LocalKnots f) (lo hi : ℝ) : Fin 3 → ℝ :=
  ![(K.radius 0/K.radius 1)^hi*(K.radius 1/K.radius 2)^hi,
    (K.radius 0/K.radius 1)^lo*(K.radius 1/K.radius 2)^hi,
    (K.radius 0/K.radius 1)^lo*(K.radius 1/K.radius 2)^lo]

theorem atten_zero (K : LocalKnots f) (lo hi : ℝ) : atten K lo hi 0=
    (K.radius 0/K.radius 1)^hi*(K.radius 1/K.radius 2)^hi := rfl
theorem atten_one (K : LocalKnots f) (lo hi : ℝ) : atten K lo hi 1=
    (K.radius 0/K.radius 1)^lo*(K.radius 1/K.radius 2)^hi := rfl
theorem atten_two (K : LocalKnots f) (lo hi : ℝ) : atten K lo hi 2=
    (K.radius 0/K.radius 1)^lo*(K.radius 1/K.radius 2)^lo := rfl

theorem atten_nonneg (K : LocalKnots f) (lo hi : ℝ) (l : Fin 3) : 0≤atten K lo hi l := by
  have hAl := Real.rpow_nonneg (ratio01_pos K).le lo
  have hAh := Real.rpow_nonneg (ratio01_pos K).le hi
  have hBl := Real.rpow_nonneg (ratio12_pos K).le lo
  have hBh := Real.rpow_nonneg (ratio12_pos K).le hi
  fin_cases l
  · exact mul_nonneg hAh hBh
  · exact mul_nonneg hAl hBh
  · exact mul_nonneg hAl hBl

theorem mul_le_one_of_le_one {x y : ℝ} (hx : x≤1) (hy0 : 0≤y) (hy : y≤1) : x*y≤1 := by
  have h := mul_le_mul hx hy hy0 zero_le_one
  rw [one_mul] at h
  exact h

theorem atten_le_one (K : LocalKnots f) {lo hi : ℝ} (hlo : 0≤lo) (hhi : 0≤hi) (l : Fin 3) :
    atten K lo hi l≤1 := by
  have hBl0 := Real.rpow_nonneg (ratio12_pos K).le lo
  have hBh0 := Real.rpow_nonneg (ratio12_pos K).le hi
  have hAl := Real.rpow_le_one (ratio01_pos K).le (ratio01_lt_one K).le hlo
  have hAh := Real.rpow_le_one (ratio01_pos K).le (ratio01_lt_one K).le hhi
  have hBl := Real.rpow_le_one (ratio12_pos K).le (ratio12_lt_one K).le hlo
  have hBh := Real.rpow_le_one (ratio12_pos K).le (ratio12_lt_one K).le hhi
  fin_cases l
  · exact mul_le_one_of_le_one hAh hBh0 hBh
  · exact mul_le_one_of_le_one hAl hBh0 hBh
  · exact mul_le_one_of_le_one hAl hBl0 hBl

/-- No attenuation at the first knot when `hi=0`. -/
theorem atten_first (K : LocalKnots f) (lo : ℝ) : atten K lo 0 0=1 := by
  rw [atten_zero,Real.rpow_zero,Real.rpow_zero,one_mul]

/-- No attenuation at the middle knot of an unattenuated class. -/
theorem atten_middle (K : LocalKnots f) : atten K 0 0 1=1 := by
  rw [atten_one,Real.rpow_zero,Real.rpow_zero,one_mul]

/-- No attenuation at the last knot when `lo=0`. -/
theorem atten_last (K : LocalKnots f) (hi : ℝ) : atten K 0 hi 2=1 := by
  rw [atten_two,Real.rpow_zero,Real.rpow_zero,one_mul]

/-! ### The attenuated transport identity -/

theorem rpow_zpow_mul_rpow {x : ℝ} (hx : 0<x) (e : ℝ) (n m : ℤ) (s t : ℝ)
    (h : e*(n:ℝ)+s=(m:ℝ)+t) : (x^e)^n*x^s=x^m*x^t := by
  rw [← Real.rpow_intCast,← Real.rpow_mul hx.le,← Real.rpow_add hx,h,Real.rpow_add hx,
    Real.rpow_intCast]

/-- If `(E/h)·μ = j+hi-lo`, the attenuated actual coefficients at frequency `j`
transport by the model factors of mode `μ` at parameters `(a K h,b K h)`. -/
theorem attenuated_transport (K : LocalKnots f) {h : ℕ} (hh : 0<h) (μ j : ℤ) (lo hi : ℝ)
    (hscale : (K.gap 1:ℝ)/(h:ℝ)*(μ:ℝ)=(j:ℝ)+hi-lo) (l : Fin 3) :
    ((atten K lo hi (ThreeKnotTransport.pivot h μ):ℝ):ℂ)*
        knotCoefficients K j (ThreeKnotTransport.pivot h μ)*
      (ThreeKnotTransport.factors (a K h) (b K h) h μ l:ℂ)=
      (atten K lo hi l:ℂ)*knotCoefficients K j l := by
  have hh' : (h:ℝ)≠0 := by exact_mod_cast hh.ne'
  have hdh : (K.gap 1:ℝ)/(h:ℝ)*(h:ℝ)=(K.gap 1:ℝ) := div_mul_cancel₀ _ hh'
  have eA := rpow_zpow_mul_rpow (ratio01_pos K) ((K.gap 1:ℝ)/(h:ℝ)) (-μ) (-j) hi lo
    (by push_cast; linear_combination (-1:ℝ)*hscale)
  have eB := rpow_zpow_mul_rpow (ratio12_pos K) ((K.gap 1:ℝ)/(h:ℝ)) ((h:ℤ)-μ)
    ((K.gap 1:ℤ)-j) hi lo (by push_cast; linear_combination hdh-hscale)
  have r01 : atten K lo hi 1*(K.radius 0/K.radius 1)^(-j)=(a K h)^(-μ)*atten K lo hi 0 := by
    rw [atten_one,atten_zero]
    unfold PeakModelParameters.a
    linear_combination (-((K.radius 1/K.radius 2)^hi))*eA
  have r12 : atten K lo hi 2*(K.radius 1/K.radius 2)^((K.gap 1:ℤ)-j)=
      (b K h)^((h:ℤ)-μ)*atten K lo hi 1 := by
    rw [atten_two,atten_one]
    unfold PeakModelParameters.b
    linear_combination (-((K.radius 0/K.radius 1)^lo))*eB
  have h01 : ((atten K lo hi 1:ℝ):ℂ)*knotCoefficients K j 1=
      (((a K h)^(-μ):ℝ):ℂ)*(((atten K lo hi 0:ℝ):ℂ)*knotCoefficients K j 0) := by
    have ht : knotCoefficients K j 1=
        (((K.radius 0/K.radius 1)^(-j):ℝ):ℂ)*knotCoefficients K j 0 :=
      ThreeKnotProfiles.same_anchor_transport (K.radius_pos 0) (K.radius_pos 1)
        (isMax_zero_one K) (isMax_one_one K) j
    rw [ht,← mul_assoc,← Complex.ofReal_mul,r01,Complex.ofReal_mul,mul_assoc]
  have h12 : ((atten K lo hi 2:ℝ):ℂ)*knotCoefficients K j 2=
      (((b K h)^((h:ℤ)-μ):ℝ):ℂ)*(((atten K lo hi 1:ℝ):ℂ)*knotCoefficients K j 1) := by
    have ht : knotCoefficients K j 2=
        (((K.radius 1/K.radius 2)^((K.gap 1:ℤ)-j):ℝ):ℂ)*knotCoefficients K j 1 := by
      have h := ThreeKnotProfiles.shared_anchor_transport (K.radius_pos 1) (K.radius_pos 2)
        (isMax_one_two K) (isMax_two_two K) (K.index 1) j
      rw [← gap_one_cast K] at h
      exact h
    rw [ht,← mul_assoc,← Complex.ofReal_mul,r12,Complex.ofReal_mul,mul_assoc]
  have h := ThreeKnotTransport.factors_transport (a K h) (b K h) h μ (a_pos K h).ne'
    (b_pos K h).ne' (fun l => ((atten K lo hi l:ℝ):ℂ)*knotCoefficients K j l) h01 h12 l
  exact h.symm

/-- An anchor: a pivot knot at which the class is not attenuated and the
frequency sits on an active index has that index's unit phase as amplitude. -/
theorem anchor_amplitude (K : LocalKnots f) (att : Fin 3 → ℝ) (j : ℤ) (p l : Fin 3)
    (i : Fin 4) (hp : p=l) (hatt : att l=1) (hmax : Mt51a.IsMax f (K.radius l) (K.index i))
    (hj : j=(K.index i:ℤ)-(K.index 1:ℤ)) :
    ((att p:ℝ):ℂ)*knotCoefficients K j p=ThreeKnotProfiles.phase f (K.index i) := by
  rw [hp,hatt,hj,knotCoefficients_of_isMax K l hmax,Complex.ofReal_one,one_mul]

/-- A unit complex number is `exp(i·arg)`, so its powers are characters. -/
theorem character_arg (w : ℂ) (hw : ‖w‖=1) (n : ℕ) :
    Fejer.character (n:ℤ) (Complex.arg w)=w^n := by
  have h := Complex.norm_mul_exp_arg_mul_I w
  rw [hw,Complex.ofReal_one,one_mul] at h
  unfold Fejer.character
  rw [Int.cast_natCast,mul_assoc,Complex.exp_nat_mul,h]

/-! ### Duality for an abstract column model -/

variable {ι : Type*} [Fintype ι] {M : ℕ}

/-- The attenuated three-knot duality for a column model with integer scaled
modes: for unit anchor phases agreeing with the attenuated actual pivot
coefficients on the known columns, every complex raw row has nonpositive
transported margin at the actual parameters `(a K h,b K h)`. -/
theorem model_margin_nonpos (hf : Differentiable ℂ f) (K : LocalKnots f)
    (F : MagnitudeNorm ι) (r : ι → ℤ) (hcyc : CyclicCap (D:=K.gap 1) F r)
    (cs : ι × Fin M → Column) {h : ℕ} (hh : 0<h) (mode : ι × Fin M → ℤ)
    (hpiv : ∀ v, (cs v).pivot=ThreeKnotTransport.pivot h (mode v))
    (hpow : ∀ v, (cs v).powers=SurrogateDModels.exponents h (mode v))
    (lo hi : ι → ℝ) (hlo : ∀ i, 0≤lo i) (hhi : ∀ i, 0≤hi i)
    (hscale : ∀ v, (K.gap 1:ℝ)/(h:ℝ)*(mode v:ℝ)=
      (frequencies (D:=K.gap 1) r v:ℝ)+hi v.1-lo v.1)
    (phase : ι × Fin M → ℂ) (hphase : ∀ v, ‖phase v‖=1)
    (hknown : ∀ v, (cs v).known=true →
      ((atten K (lo v.1) (hi v.1) (cs v).pivot:ℝ):ℂ)*
        knotCoefficients K (frequencies (D:=K.gap 1) r v) (cs v).pivot=phase v)
    {C : ℝ} (hcap : K.Capped C) (raw : Fin 3 → ι × Fin M → ℂ) :
    SurrogateMonomialRows.numerator cs (a K h) (b K h) raw-
      C*∑ l, value F (WithLp.toLp 2 (testRows (fun v => factors (cs v) (a K h) (b K h))
        (fun v => (cs v).pivot) (fun v => (cs v).known) phase raw l))≤0 := by
  have hfac : ∀ v k, factors (cs v) (a K h) (b K h) k=
      ThreeKnotTransport.factors (a K h) (b K h) h (mode v) k := by
    intro v k
    unfold SurrogateMonomialRows.factors
    rw [hpow v]
    exact DropModelTransport.exponents_factors h (mode v) (a K h) (b K h) k
  refine attenuated_margin_nonpos (D:=K.gap 1) hf K r F hcyc
    (fun v => factors (cs v) (a K h) (b K h)) (fun v => (cs v).pivot) (fun v => (cs v).known)
    phase (fun v => ((atten K (lo v.1) (hi v.1) (cs v).pivot:ℝ):ℂ)*
      knotCoefficients K (frequencies (D:=K.gap 1) r v) (cs v).pivot) raw
    (fun i l => atten K (lo i) (hi i) l) (fun i l => atten_nonneg K _ _ l)
    (fun i l => atten_le_one K (hlo i) (hhi i) l) ?_ hphase hknown ?_ hcap
  · intro v
    rw [hfac,hpiv]
    exact ThreeKnotTransport.factor_pivot _ _ _ _
  · intro v l
    rw [hfac,hpiv]
    exact attenuated_transport K hh (mode v) (frequencies (D:=K.gap 1) r v) (lo v.1) (hi v.1)
      (hscale v) l

end
end Erdos513.PeakModelTransport
