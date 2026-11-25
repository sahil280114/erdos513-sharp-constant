/- Three-knot Fourier duality for `LocalKnots`, with componentwise attenuation.
Port of `ThreeKnotTransport`, `ThreeKnotDuality` and `ThreeKnotAnchors` from a
global knot sequence to three local knots: radii `K.radius 0,1,2`, frequencies
relative to `K.index 1`, middle gap `K.gap 1`. The dual bound accepts model
transport factors together with real attenuations in `[0,1]` that are constant
on each residue component (paper Sections 8, 9.2 and 10).
Original mathematics: Will Howe, Grant Huffman, Jensen Kohlmeyer, Liam Kruer,
Hexagon 2611.00583v1. Reused Lean foundations: Tejasvi Singh Tomar (Apache-2.0).
Prepared with AI assistance. -/
import Erdos513.LocalKnots
import Erdos513.ThreeKnotTransport
import Erdos513.SurrogateNormsTransport

namespace Erdos513.LocalKnotsDuality
open Complex MeasureTheory ThreeKnotTransport ThreeKnotProfiles
open SurrogateNorms SurrogateCoefficientMean SurrogateTransport SurrogateFourierDuality
open scoped BigOperators Real
noncomputable section

/-- Normalized coefficients at the three knots, in the frame of `K.index 1`. -/
def knotCoefficients {f : ℂ → ℂ} (K : LocalKnots f) (j : ℤ) (l : Fin 3) : ℂ :=
  ThreeKnotProfiles.coefficient f (K.radius l) (K.index 1) j

section Transport
variable {f : ℂ → ℂ}

theorem isMax_zero_zero (K : LocalKnots f) : Mt51a.IsMax f (K.radius 0) (K.index 0) :=
  K.lower_active 0
theorem isMax_zero_one (K : LocalKnots f) : Mt51a.IsMax f (K.radius 0) (K.index 1) :=
  K.upper_active 0
theorem isMax_one_one (K : LocalKnots f) : Mt51a.IsMax f (K.radius 1) (K.index 1) :=
  K.lower_active 1
theorem isMax_one_two (K : LocalKnots f) : Mt51a.IsMax f (K.radius 1) (K.index 2) :=
  K.upper_active 1
theorem isMax_two_two (K : LocalKnots f) : Mt51a.IsMax f (K.radius 2) (K.index 2) :=
  K.lower_active 2
theorem isMax_two_three (K : LocalKnots f) : Mt51a.IsMax f (K.radius 2) (K.index 3) :=
  K.upper_active 2

theorem gap_zero_cast (K : LocalKnots f) : (K.gap 0:ℤ)=(K.index 1:ℤ)-(K.index 0:ℤ) :=
  K.gap_cast 0
theorem gap_one_cast (K : LocalKnots f) : (K.gap 1:ℤ)=(K.index 2:ℤ)-(K.index 1:ℤ) :=
  K.gap_cast 1
theorem gap_two_cast (K : LocalKnots f) : (K.gap 2:ℤ)=(K.index 3:ℤ)-(K.index 2:ℤ) :=
  K.gap_cast 2

/-- The three-pivot transport formula at the three local knots. -/
theorem actual_transport (K : LocalKnots f) (j : ℤ) (l : Fin 3) :
    knotCoefficients K j l=knotCoefficients K j (pivot (K.gap 1) j)*
      (factors (K.radius 0/K.radius 1) (K.radius 1/K.radius 2) (K.gap 1) j l:ℂ) := by
  apply factors_transport
  · exact div_ne_zero (K.radius_pos 0).ne' (K.radius_pos 1).ne'
  · exact div_ne_zero (K.radius_pos 1).ne' (K.radius_pos 2).ne'
  · exact ThreeKnotProfiles.same_anchor_transport (K.radius_pos 0) (K.radius_pos 1)
      (isMax_zero_one K) (isMax_one_one K) j
  · have h := shared_anchor_transport (K.radius_pos 1) (K.radius_pos 2)
      (isMax_one_two K) (isMax_two_two K) (K.index 1) j
    rw [←gap_one_cast K] at h
    exact h

/-- A coefficient sitting on an index that is active at its knot is that
index's unit phase. -/
theorem knotCoefficients_of_isMax (K : LocalKnots f) (l : Fin 3) {m : ℕ}
    (hm : Mt51a.IsMax f (K.radius l) m) :
    knotCoefficients K ((m:ℤ)-(K.index 1:ℤ)) l=ThreeKnotProfiles.phase f m :=
  anchor_unit (K.radius_pos l) hm (K.index 1)

theorem tied_lower (K : LocalKnots f) :
    knotCoefficients K (-(K.gap 0:ℤ)) 0=ThreeKnotProfiles.phase f (K.index 0) := by
  have h := knotCoefficients_of_isMax K 0 (isMax_zero_zero K)
  rwa [show (K.index 0:ℤ)-(K.index 1:ℤ)=-(K.gap 0:ℤ) by rw [gap_zero_cast K]; ring] at h
theorem tied_zero_zero (K : LocalKnots f) :
    knotCoefficients K 0 0=ThreeKnotProfiles.phase f (K.index 1) := by
  have h := knotCoefficients_of_isMax K 0 (isMax_zero_one K)
  rwa [sub_self] at h
theorem tied_zero_one (K : LocalKnots f) :
    knotCoefficients K 0 1=ThreeKnotProfiles.phase f (K.index 1) := by
  have h := knotCoefficients_of_isMax K 1 (isMax_one_one K)
  rwa [sub_self] at h
theorem tied_gap_one (K : LocalKnots f) :
    knotCoefficients K (K.gap 1:ℤ) 1=ThreeKnotProfiles.phase f (K.index 2) := by
  have h := knotCoefficients_of_isMax K 1 (isMax_one_two K)
  rwa [←gap_one_cast K] at h
theorem tied_gap_two (K : LocalKnots f) :
    knotCoefficients K (K.gap 1:ℤ) 2=ThreeKnotProfiles.phase f (K.index 2) := by
  have h := knotCoefficients_of_isMax K 2 (isMax_two_two K)
  rwa [←gap_one_cast K] at h
theorem tied_upper (K : LocalKnots f) :
    knotCoefficients K ((K.gap 1:ℤ)+(K.gap 2:ℤ)) 2=ThreeKnotProfiles.phase f (K.index 3) := by
  have h := knotCoefficients_of_isMax K 2 (isMax_two_three K)
  rwa [show (K.index 3:ℤ)-(K.index 1:ℤ)=(K.gap 1:ℤ)+(K.gap 2:ℤ) by
    rw [gap_one_cast K,gap_two_cast K]; ring] at h

theorem pivot_lower (K : LocalKnots f) : pivot (K.gap 1) (-(K.gap 0:ℤ))=0 := by
  have h : -(K.gap 0:ℤ)≤0 := by omega
  simp only [pivot,if_pos h]
theorem pivot_zero (K : LocalKnots f) : pivot (K.gap 1) 0=0 := by
  simp only [pivot,le_refl,if_true]
theorem pivot_gap (K : LocalKnots f) : pivot (K.gap 1) (K.gap 1:ℤ)=1 := by
  have hE : (0:ℤ)<K.gap 1 := by exact_mod_cast K.gap_pos 1
  simp only [pivot,not_le.mpr hE,if_false,le_refl,if_true]
theorem pivot_upper (K : LocalKnots f) : pivot (K.gap 1) ((K.gap 1:ℤ)+(K.gap 2:ℤ))=2 := by
  have hE : (0:ℤ)<K.gap 1 := by exact_mod_cast K.gap_pos 1
  have hF : (0:ℤ)<K.gap 2 := by exact_mod_cast K.gap_pos 2
  have h0 : ¬(K.gap 1:ℤ)+(K.gap 2:ℤ)≤0 := by omega
  have h1 : ¬(K.gap 1:ℤ)+(K.gap 2:ℤ)≤K.gap 1 := by omega
  simp only [pivot,h0,h1,if_false]

theorem pivot_coefficient_lower (K : LocalKnots f) :
    knotCoefficients K (-(K.gap 0:ℤ)) (pivot (K.gap 1) (-(K.gap 0:ℤ)))=
      ThreeKnotProfiles.phase f (K.index 0) := by rw [pivot_lower K,tied_lower K]
theorem pivot_coefficient_zero (K : LocalKnots f) :
    knotCoefficients K 0 (pivot (K.gap 1) 0)=ThreeKnotProfiles.phase f (K.index 1) := by
  rw [pivot_zero K,tied_zero_zero K]
theorem pivot_coefficient_gap (K : LocalKnots f) :
    knotCoefficients K (K.gap 1:ℤ) (pivot (K.gap 1) (K.gap 1:ℤ))=
      ThreeKnotProfiles.phase f (K.index 2) := by rw [pivot_gap K,tied_gap_one K]
theorem pivot_coefficient_upper (K : LocalKnots f) :
    knotCoefficients K ((K.gap 1:ℤ)+(K.gap 2:ℤ)) (pivot (K.gap 1) ((K.gap 1:ℤ)+(K.gap 2:ℤ)))=
      ThreeKnotProfiles.phase f (K.index 3) := by rw [pivot_upper K,tied_upper K]

/-- The four frequencies (relative to `K.index 1`) of the tied indices. -/
def known (K : LocalKnots f) (j : ℤ) : Bool :=
  decide (j=-(K.gap 0:ℤ) ∨ j=0 ∨ j=(K.gap 1:ℤ) ∨ j=(K.gap 1:ℤ)+(K.gap 2:ℤ))

/-- All four exposed coefficients have unit magnitude at their chosen pivot. -/
theorem norm_pivot_of_known (K : LocalKnots f) (j : ℤ) (hj : known K j=true) :
    ‖knotCoefficients K j (pivot (K.gap 1) j)‖=1 := by
  simp only [known,decide_eq_true_eq] at hj
  rcases hj with rfl|rfl|rfl|rfl
  · rw [pivot_coefficient_lower K]; exact norm_phase (isMax_zero_zero K).1
  · rw [pivot_coefficient_zero K]; exact norm_phase (isMax_zero_one K).1
  · rw [pivot_coefficient_gap K]; exact norm_phase (isMax_one_two K).1
  · rw [pivot_coefficient_upper K]; exact norm_phase (isMax_two_three K).1

def canonicalPhase (K : LocalKnots f) (j : ℤ) : ℂ :=
  if known K j then knotCoefficients K j (pivot (K.gap 1) j) else 1

theorem canonicalPhase_of_known (K : LocalKnots f) (j : ℤ) (hj : known K j=true) :
    canonicalPhase K j=knotCoefficients K j (pivot (K.gap 1) j) := if_pos hj

theorem norm_canonicalPhase (K : LocalKnots f) (j : ℤ) : ‖canonicalPhase K j‖=1 := by
  by_cases hj : known K j=true
  · simpa [canonicalPhase,hj] using norm_pivot_of_known K j hj
  · simp [canonicalPhase,hj]

end Transport

variable {ι : Type*} [Fintype ι] {M D : ℕ} [NeZero D]

def frequencies (r : ι → ℤ) (v : ι × Fin M) : ℤ := r v.1+(D:ℤ)*(v.2.val:ℤ)

/-- Coordinatewise monotonicity of a magnitude norm: real factors in `[0,1]`
on the components do not increase it. -/
theorem complex_scale_le (F : MagnitudeNorm ι) (s : ι → ℝ) (hs0 : ∀ i, 0≤s i)
    (hs1 : ∀ i, s i≤1) (z : ι → ℂ) : F.complex (fun i => (s i:ℂ)*z i)≤F.complex z := by
  have hle : (fun i : ι => ‖(s i:ℂ)*z i‖)≤(fun i : ι => ‖z i‖) := by
    intro i
    change ‖(s i:ℂ)*z i‖≤‖z i‖
    rw [norm_mul,Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg (hs0 i)]
    exact mul_le_of_le_one_left (norm_nonneg _) (hs1 i)
  change F.value (fun i : ι => ‖(s i:ℂ)*z i‖)≤F.value (fun i : ι => ‖z i‖)
  exact F.monotone (fun _ => norm_nonneg _) (fun _ => norm_nonneg _) hle

theorem evaluate_scale (s : ι → ℝ) (q : ι × Fin M → ℂ) (θ : ℝ) (i : ι) :
    SurrogateCoefficientMean.evaluate
        (WithLp.toLp 2 (fun a : ι × Fin M => (s a.1:ℂ)*q a)) θ i=
      (s i:ℂ)*SurrogateCoefficientMean.evaluate (WithLp.toLp 2 q) θ i := by
  change (∑ n : Fin M, ((s i:ℂ)*q (i,n))*Fejer.character (n:ℤ) θ)=
    (s i:ℂ)*∑ n : Fin M, q (i,n)*Fejer.character (n:ℤ) θ
  rw [Finset.mul_sum]
  exact Finset.sum_congr rfl (fun n _ => mul_assoc _ _ _)

/-- The surrogate circle mean does not increase when every residue component
of the coefficient row is multiplied by a real factor in `[0,1]`. -/
theorem value_scale_le (F : MagnitudeNorm ι) (s : ι → ℝ) (hs0 : ∀ i, 0≤s i)
    (hs1 : ∀ i, s i≤1) (q : ι × Fin M → ℂ) :
    SurrogateCoefficientMean.value F
        (WithLp.toLp 2 (fun a : ι × Fin M => (s a.1:ℂ)*q a))≤
      SurrogateCoefficientMean.value F (WithLp.toLp 2 q) := by
  have hp := (F.continuous_complex.comp (SurrogateCoefficientMean.continuous_evaluate
    (WithLp.toLp 2 (fun a : ι × Fin M => (s a.1:ℂ)*q a)))).intervalIntegrable
      (μ:=volume) (0:ℝ) (2*π)
  have hq := (F.continuous_complex.comp (SurrogateCoefficientMean.continuous_evaluate
    (WithLp.toLp 2 q))).intervalIntegrable (μ:=volume) (0:ℝ) (2*π)
  have hm : (∫ θ in (0:ℝ)..2*π, F.complex (SurrogateCoefficientMean.evaluate
      (WithLp.toLp 2 (fun a : ι × Fin M => (s a.1:ℂ)*q a)) θ))≤
      ∫ θ in (0:ℝ)..2*π, F.complex (SurrogateCoefficientMean.evaluate (WithLp.toLp 2 q) θ) := by
    refine intervalIntegral.integral_mono_on (by positivity) hp hq ?_
    intro θ _
    have he : SurrogateCoefficientMean.evaluate
        (WithLp.toLp 2 (fun a : ι × Fin M => (s a.1:ℂ)*q a)) θ=
        fun i => (s i:ℂ)*SurrogateCoefficientMean.evaluate (WithLp.toLp 2 q) θ i :=
      funext (evaluate_scale s q θ)
    exact (congrArg F.complex he).trans_le (complex_scale_le F s hs0 hs1 _)
  exact mul_le_mul_of_nonneg_left hm (inv_nonneg.mpr (by positivity : (0:ℝ)≤2*π))

/-- Knotwise dual bound with the component attenuation absorbed into the row. -/
theorem attenuated_re_pairing_le {f : ℂ → ℂ} (hf : Differentiable ℂ f) (K : LocalKnots f)
    (r : ι → ℤ) (F : MagnitudeNorm ι) (hcyclic : CyclicCap (D:=D) F r)
    (s : ι → ℝ) (hs0 : ∀ i, 0≤s i) (hs1 : ∀ i, s i≤1) (q : ι × Fin M → ℂ) (l : Fin 3)
    {C : ℝ} (hcap : K.Capped C) :
    (∑ a : ι × Fin M, (starRingEnd ℂ) (q a)*
      ((s a.1:ℂ)*knotCoefficients K (frequencies (D:=D) r a) l)).re≤
      C*SurrogateCoefficientMean.value F (WithLp.toLp 2 q) := by
  have hprof : ∀ θ, ‖profile f (K.radius l) (K.index 1) θ‖≤C :=
    profile_cap hf.continuous (K.radius_pos l) (K.lower_active l) (hcap l) (K.index 1)
  have hC : 0≤C := (norm_nonneg _).trans (hprof 0)
  have h := SurrogateFourierDuality.re_pairing_le F
    (WithLp.toLp 2 (fun a : ι × Fin M => (s a.1:ℂ)*q a)) r hcyclic
    (continuous_profile hf.continuous (K.radius l) (K.index 1)) hprof
  simp only [coeff_profile hf (K.radius_pos l)] at h
  refine le_trans (le_of_eq ?_)
    (h.trans (mul_le_mul_of_nonneg_left (value_scale_le F s hs0 hs1 q) hC))
  rw [Fintype.sum_prod_type]
  congr 1
  apply Finset.sum_congr rfl
  intro i _
  apply Finset.sum_congr rfl
  intro n _
  change (starRingEnd ℂ) (q (i,n))*((s i:ℂ)*
      ThreeKnotProfiles.coefficient f (K.radius l) (K.index 1) (r i+(D:ℤ)*(n.val:ℤ)))=
    (starRingEnd ℂ) ((s i:ℂ)*q (i,n))*
      ThreeKnotProfiles.coefficient f (K.radius l) (K.index 1) (r i+(D:ℤ)*(n.val:ℤ))
  rw [map_mul,Complex.conj_ofReal]
  ring

/-- Every capped local three-knot configuration has nonpositive transported
margin for model factors `g`, provided the virtual pivot amplitudes times the
model factors are the actual coefficients attenuated by componentwise real
factors in `[0,1]`. The analytic duality and the monotonicity of the surrogate
norm are discharged here. -/
theorem attenuated_margin_nonpos {f : ℂ → ℂ} (hf : Differentiable ℂ f) (K : LocalKnots f)
    (r : ι → ℤ) (F : MagnitudeNorm ι) (hcyclic : CyclicCap (D:=D) F r)
    (g : ι × Fin M → Fin 3 → ℝ) (pivot : ι × Fin M → Fin 3)
    (known : ι × Fin M → Bool) (phase amplitude : ι × Fin M → ℂ)
    (raw : Fin 3 → ι × Fin M → ℂ) (atten : ι → Fin 3 → ℝ)
    (hatten0 : ∀ i l, 0≤atten i l) (hatten1 : ∀ i l, atten i l≤1)
    (hpivot : ∀ v, g v (pivot v)=1) (hphase : ∀ v, ‖phase v‖=1)
    (hknown : ∀ v, known v=true → amplitude v=phase v)
    (hmodel : ∀ v l, amplitude v*(g v l:ℂ)=
      (atten v.1 l:ℂ)*knotCoefficients K (frequencies (D:=D) r v) l)
    {C : ℝ} (hcap : K.Capped C) :
    SurrogateTransport.numerator g known raw-
      C*∑ l, SurrogateCoefficientMean.value F
        (WithLp.toLp 2 (SurrogateTransport.testRows g pivot known phase raw l))≤0 := by
  refine transported_margin_nonpos g pivot known phase amplitude raw hpivot hphase hknown
    (fun l => SurrogateCoefficientMean.value F
      (WithLp.toLp 2 (SurrogateTransport.testRows g pivot known phase raw l))) C (fun l => ?_)
  have hsum : (∑ a : ι × Fin M, (starRingEnd ℂ) (testRows g pivot known phase raw l a)*
      (amplitude a*(g a l:ℂ)))=
      ∑ a : ι × Fin M, (starRingEnd ℂ) (testRows g pivot known phase raw l a)*
        ((atten a.1 l:ℂ)*knotCoefficients K (frequencies (D:=D) r a) l) :=
    Finset.sum_congr rfl (fun a _ => by rw [hmodel a l])
  exact (congrArg Complex.re hsum).le.trans
    (attenuated_re_pairing_le hf K r F hcyclic (fun i => atten i l)
      (fun i => hatten0 i l) (fun i => hatten1 i l) _ l hcap)

def radialFactors {f : ℂ → ℂ} (K : LocalKnots f) (r : ι → ℤ)
    (v : ι × Fin M) : Fin 3 → ℝ :=
  factors (K.radius 0/K.radius 1) (K.radius 1/K.radius 2)
    (K.gap 1) (frequencies (D:=D) r v)
def pivots {f : ℂ → ℂ} (K : LocalKnots f) (r : ι → ℤ) (v : ι × Fin M) : Fin 3 :=
  ThreeKnotTransport.pivot (K.gap 1) (frequencies (D:=D) r v)
def amplitudes {f : ℂ → ℂ} (K : LocalKnots f) (r : ι → ℤ) (v : ι × Fin M) : ℂ :=
  knotCoefficients K (frequencies (D:=D) r v) (pivots (D:=D) K r v)
def rows {f : ℂ → ℂ} (K : LocalKnots f) (r : ι → ℤ)
    (known : ι × Fin M → Bool) (phase : ι × Fin M → ℂ)
    (raw : Fin 3 → ι × Fin M → ℂ) (l : Fin 3) : Coefficients ι M :=
  WithLp.toLp 2 (testRows (radialFactors (D:=D) K r) (pivots (D:=D) K r) known phase raw l)

/-- The unattenuated case: actual radial factors, actual pivot amplitudes.
This is `ThreeKnotDuality.actual_margin_nonpos` for local knots. -/
theorem actual_margin_nonpos {f : ℂ → ℂ} (hf : Differentiable ℂ f) (K : LocalKnots f)
    (r : ι → ℤ) (F : MagnitudeNorm ι) (hcyclic : CyclicCap (D:=D) F r)
    (known : ι × Fin M → Bool) (phase : ι × Fin M → ℂ)
    (raw : Fin 3 → ι × Fin M → ℂ)
    (hphase : ∀ v,‖phase v‖=1)
    (hknown : ∀ v,known v=true → amplitudes (D:=D) K r v=phase v)
    {C : ℝ} (hcap : K.Capped C) :
    SurrogateTransport.numerator (radialFactors (D:=D) K r) known raw-
      C*∑ l,SurrogateCoefficientMean.value F (rows (D:=D) K r known phase raw l)≤0 := by
  refine attenuated_margin_nonpos hf K r F hcyclic (radialFactors (D:=D) K r)
    (pivots (D:=D) K r) known phase (amplitudes (D:=D) K r) raw (fun _ _ => 1)
    (fun _ _ => zero_le_one) (fun _ _ => le_rfl) (fun v => factor_pivot _ _ _ _)
    hphase hknown ?_ hcap
  intro v l
  change amplitudes (D:=D) K r v*(radialFactors (D:=D) K r v l:ℂ)=
    ((1:ℝ):ℂ)*knotCoefficients K (frequencies (D:=D) r v) l
  rw [Complex.ofReal_one,one_mul]
  exact (actual_transport K (frequencies (D:=D) r v) l).symm

end
end Erdos513.LocalKnotsDuality
