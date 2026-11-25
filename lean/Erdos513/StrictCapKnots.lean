/-
Starting the sharp-upper-bound contradiction from the original limit inferior.
The maximum term, maximum modulus and exposed knots are the existing actual
analytic objects. This does not assert the remaining local exclusions.
Original reduction: Howe--Huffman--Kohlmeyer--Kruer, Hexagon 2611.00583v1.
Prepared with AI assistance.
-/
import Erdos513.ExposedSequence
import Erdos513.MixedTransport

namespace Erdos513.StrictCapKnots
open Filter Analytic MixedTransport
noncomputable section

/-- A violation of the proposed reciprocal bound yields an eventual norm cap
strictly below A. No real limsup of an unbounded reciprocal is substituted. -/
theorem exists_eventual_cap {f : ℂ → ℂ} (hf : Mt51a.IsTranscendentalEntire f)
    {A : ℝ} (hA : 0<A) (h : A⁻¹<lowerRatio f) :
    ∃ C R₀ : ℝ,0<C ∧ C<A ∧ 0<R₀ ∧
      ∀ r,R₀≤r → Mt51a.maxModulus f r≤C*Mt51a.maxTerm f r := by
  obtain ⟨b,hAb,hb⟩ := exists_between h
  have hb0 : 0<b := (inv_pos.mpr hA).trans hAb
  have he : ∀ᶠ r : ℝ in atTop,b<ratio f r :=
    eventually_lt_of_lt_liminf hb (ratio_bounded_below hf)
  obtain ⟨R,hR⟩ := eventually_atTop.mp he
  refine ⟨b⁻¹,max R 1,inv_pos.mpr hb0,?_,by positivity,?_⟩
  · have hi := (inv_lt_inv₀ hb0 (inv_pos.mpr hA)).mpr hAb
    simpa only [inv_inv] using hi
  · intro r hr
    have hr0 : 0<r := lt_of_lt_of_le (by norm_num : (0:ℝ)<1)
      ((le_max_right R 1).trans hr)
    have hratio := hR r ((le_max_left R 1).trans hr)
    have hm : b*Mt51a.maxModulus f r<Mt51a.maxTerm f r :=
      (lt_div_iff₀ (Mt51a.maxModulus_pos hf hr0)).mp hratio
    have hh := mul_le_mul_of_nonneg_left hm.le (inv_nonneg.mpr hb0.le)
    simpa only [←mul_assoc,inv_mul_cancel₀ hb0.ne',one_mul] using hh

/-- All knots lie beyond the eventual-cap threshold, are cofinal, and retain
exactly the same strict cap. This supplies the input to the gap reduction. -/
theorem exists_knots_of_liminf_gt {f : ℂ → ℂ} (hf : Mt51a.IsTranscendentalEntire f)
    {A : ℝ} (hA : 0<A) (hA3 : A<Real.sqrt 3) (h : A⁻¹<lowerRatio f) :
    ∃ C : ℝ,0<C ∧ C<A ∧ C^2<3 ∧ ∃ a : Knots f,
      Tendsto a.radius atTop atTop ∧
      ∀ j,Mt51a.maxModulus f (a.radius j)≤C*Mt51a.maxTerm f (a.radius j) := by
  obtain ⟨C,R₀,hC,hCA,hR₀,hcap⟩ := exists_eventual_cap hf hA h
  have hC3 : C<Real.sqrt 3 := hCA.trans hA3
  obtain ⟨R,N,hR,hRm,hNm,hcofinal,htie,_⟩ :=
    Analytic.exists_consecutive_exposed_sequence_of_cap hf hR₀ hC3 hcap
  let a : Knots f := {
    radius := R
    index := N
    radius_pos := fun j => (hR j).2
    radius_mono := hRm
    index_mono := hNm
    lower_active := fun j => (htie j (N j)).mpr (Or.inl rfl)
    upper_active := fun j => (htie j (N (j+1))).mpr (Or.inr rfl) }
  refine ⟨C,hC,hCA,?_,a,hcofinal,fun j => hcap (R j) (hR j).1⟩
  nlinarith [Real.sq_sqrt (show (0:ℝ)≤3 by norm_num),Real.sqrt_nonneg (3:ℝ)]

end
end Erdos513.StrictCapKnots
