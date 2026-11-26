/- The Section 9 model inequality for the six three-component Table S models
at an actual local configuration. With `d,E,D` the three gaps, the classes
`F,H,G` have frequencies `En`, `En-d`, `En+E+D` relative to `K.index 1`; class
`H` is attenuated about the first knot and class `G` about the last knot, so
that the transport frequencies become `n`, `n-r/h`, `n+1+s₁/h`. The four
anchors `F₀,F₁,H₀,G₀` are gauged to 1 by a rotation and one unit constant per
class. The cyclic cap and the two ceiling conditions are hypotheses.
Original mathematics: Will Howe, Grant Huffman, Jensen Kohlmeyer, Liam Kruer,
Hexagon 2611.00583v1, Sections 9.2-9.3 (with Section 8). Reused Lean
foundations: Tejasvi Singh Tomar (Apache-2.0). Prepared with AI assistance. -/
import Erdos513.PeakModelTransport

namespace Erdos513.PeakModelThree
open Complex SurrogateNorms SurrogateCoefficientMean SurrogateTransport SurrogateMonomialRows
open SurrogateFourierDuality LocalKnotsDuality DropModelGauge
open PeakModelParameters PeakModelTransport SurrogateSModels.Three
open scoped BigOperators
noncomputable section

variable {f : ℂ → ℂ}

theorem fin3_cases (x : Fin 3) : x=0 ∨ x=1 ∨ x=2 := by
  revert x
  decide

theorem height_pos (μ : Model) : 0<height μ := by cases μ <;> decide
theorem ceilingG_pos (μ : Model) : 0<ceilingG μ := by cases μ <;> decide

/-! ### Residues and shifts -/

/-- Frequency, relative to `K.index 1`, of mode index 0 (`n=-9`) of each
residue class: `F ↦ -9E`, `H ↦ -9E-d`, `G ↦ -9E+E+D`. -/
def classResidue (K : LocalKnots f) (c : Fin 3) : ℤ :=
  if c=0 then -9*(K.gap 1:ℤ) else if c=1 then -9*(K.gap 1:ℤ)-(K.gap 0:ℤ)
  else -9*(K.gap 1:ℤ)+(K.gap 1:ℤ)+(K.gap 2:ℤ)

/-- Base frequencies in the coordinate order of the model `μ`. -/
def residues (μ : Model) (K : LocalKnots f) (i : Fin 3) : ℤ := classResidue K (cls μ i)

/-- Attenuation exponent about the first knot: `r·E/h-d` on class `H`. -/
def lo (μ : Model) (K : LocalKnots f) (i : Fin 3) : ℝ :=
  if cls μ i=1 then (ceilingH μ:ℝ)*((K.gap 1:ℝ)/(height μ:ℝ))-(K.gap 0:ℝ) else 0
/-- Attenuation exponent about the last knot: `s₁·E/h-D` on class `G`. -/
def hi (μ : Model) (K : LocalKnots f) (i : Fin 3) : ℝ :=
  if cls μ i=2 then (ceilingG μ:ℝ)*((K.gap 1:ℝ)/(height μ:ℝ))-(K.gap 2:ℝ) else 0

theorem lo_nonneg (μ : Model) (K : LocalKnots f)
    (hH : K.gap 0*height μ≤ceilingH μ*K.gap 1) (i : Fin 3) : 0≤lo μ K i := by
  unfold lo
  split_ifs
  · have hh : (0:ℝ)<(height μ:ℝ) := by exact_mod_cast height_pos μ
    have hb : (K.gap 0:ℝ)*(height μ:ℝ)≤(ceilingH μ:ℝ)*(K.gap 1:ℝ) := by exact_mod_cast hH
    rw [sub_nonneg,← mul_div_assoc,le_div_iff₀ hh]
    exact hb
  · exact le_rfl

theorem hi_nonneg (μ : Model) (K : LocalKnots f)
    (hG : K.gap 2*height μ≤ceilingG μ*K.gap 1) (i : Fin 3) : 0≤hi μ K i := by
  unfold hi
  split_ifs
  · have hh : (0:ℝ)<(height μ:ℝ) := by exact_mod_cast height_pos μ
    have hb : (K.gap 2:ℝ)*(height μ:ℝ)≤(ceilingG μ:ℝ)*(K.gap 1:ℝ) := by exact_mod_cast hG
    rw [sub_nonneg,← mul_div_assoc,le_div_iff₀ hh]
    exact hb
  · exact le_rfl

section Classes
variable (μ : Model) (K : LocalKnots f) (v : Index)

theorem mode_F (hc : cls μ v.1=0) : mode μ v=(height μ:ℤ)*((v.2.val:ℤ)-9) := by
  simp only [mode,offset,hc,ite_true,add_zero]

theorem mode_H (hc : cls μ v.1=1) :
    mode μ v=(height μ:ℤ)*((v.2.val:ℤ)-9)-(ceilingH μ:ℤ) := by
  have h10 : (1:Fin 3)≠0 := by decide
  simp only [mode,offset,hc,h10,ite_true,ite_false]
  ring

theorem mode_G (hc : cls μ v.1=2) :
    mode μ v=(height μ:ℤ)*((v.2.val:ℤ)-9)+((height μ:ℤ)+(ceilingG μ:ℤ)) := by
  have h20 : (2:Fin 3)≠0 := by decide
  have h21 : (2:Fin 3)≠1 := by decide
  simp only [mode,offset,hc,h20,h21,ite_false]

theorem freq_F (hc : cls μ v.1=0) :
    frequencies (D:=K.gap 1) (residues μ K) v=(K.gap 1:ℤ)*((v.2.val:ℤ)-9) := by
  simp only [frequencies,residues,classResidue,hc,ite_true]
  ring

theorem freq_H (hc : cls μ v.1=1) :
    frequencies (D:=K.gap 1) (residues μ K) v=(K.gap 1:ℤ)*((v.2.val:ℤ)-9)-(K.gap 0:ℤ) := by
  have h10 : (1:Fin 3)≠0 := by decide
  simp only [frequencies,residues,classResidue,hc,h10,ite_true,ite_false]
  ring

theorem freq_G (hc : cls μ v.1=2) :
    frequencies (D:=K.gap 1) (residues μ K) v=
      (K.gap 1:ℤ)*((v.2.val:ℤ)-9)+(K.gap 1:ℤ)+(K.gap 2:ℤ) := by
  have h20 : (2:Fin 3)≠0 := by decide
  have h21 : (2:Fin 3)≠1 := by decide
  simp only [frequencies,residues,classResidue,hc,h20,h21,ite_false]
  ring

theorem lo_of_ne (hc : cls μ v.1≠1) : lo μ K v.1=0 := ite_eq_right hc
theorem hi_of_ne (hc : cls μ v.1≠2) : hi μ K v.1=0 := ite_eq_right hc
theorem lo_H (hc : cls μ v.1=1) :
    lo μ K v.1=(ceilingH μ:ℝ)*((K.gap 1:ℝ)/(height μ:ℝ))-(K.gap 0:ℝ) := ite_eq_left hc
theorem hi_G (hc : cls μ v.1=2) :
    hi μ K v.1=(ceilingG μ:ℝ)*((K.gap 1:ℝ)/(height μ:ℝ))-(K.gap 2:ℝ) := ite_eq_left hc

/-- The scaled model mode is the actual frequency plus the class shifts. -/
theorem mode_scaled : (K.gap 1:ℝ)/(height μ:ℝ)*(mode μ v:ℝ)=
    (frequencies (D:=K.gap 1) (residues μ K) v:ℝ)+hi μ K v.1-lo μ K v.1 := by
  have hh : (height μ:ℝ)≠0 := by exact_mod_cast (height_pos μ).ne'
  have hdh : (K.gap 1:ℝ)/(height μ:ℝ)*(height μ:ℝ)=(K.gap 1:ℝ) := div_mul_cancel₀ _ hh
  rcases fin3_cases (cls μ v.1) with hc|hc|hc
  · rw [mode_F μ v hc,freq_F μ K v hc,lo_of_ne μ K v (by rw [hc]; decide),
      hi_of_ne μ K v (by rw [hc]; decide)]
    push_cast
    linear_combination ((v.2.val:ℝ)-9)*hdh
  · rw [mode_H μ v hc,freq_H μ K v hc,lo_H μ K v hc,hi_of_ne μ K v (by rw [hc]; decide)]
    push_cast
    linear_combination ((v.2.val:ℝ)-9)*hdh
  · rw [mode_G μ v hc,freq_G μ K v hc,lo_of_ne μ K v (by rw [hc]; decide),hi_G μ K v hc]
    push_cast
    linear_combination ((v.2.val:ℝ)-8)*hdh

/-! ### The four anchors -/

/-- `F₀`: the lower tied index of the middle knot, at the first knot. -/
theorem anchor_F0 (hc : cls μ v.1=0) (hn : v.2.val=9) :
    ((atten K (lo μ K v.1) (hi μ K v.1) (columns μ v).pivot:ℝ):ℂ)*
      knotCoefficients K (frequencies (D:=K.gap 1) (residues μ K) v) (columns μ v).pivot=
      ThreeKnotProfiles.phase f (K.index 1) := by
  refine anchor_amplitude K (atten K (lo μ K v.1) (hi μ K v.1)) _ _ 0 1 ?_ ?_
    (isMax_zero_one K) ?_
  · change ThreeKnotTransport.pivot (height μ) (mode μ v)=0
    rw [mode_F μ v hc,hn]
    unfold ThreeKnotTransport.pivot
    rw [ite_eq_left (by omega)]
  · rw [lo_of_ne μ K v (by rw [hc]; decide),hi_of_ne μ K v (by rw [hc]; decide)]
    exact atten_first K 0
  · rw [freq_F μ K v hc,hn]
    omega

/-- `F₁`: the upper tied index of the middle knot, at the middle knot. -/
theorem anchor_F1 (hc : cls μ v.1=0) (hn : v.2.val=10) :
    ((atten K (lo μ K v.1) (hi μ K v.1) (columns μ v).pivot:ℝ):ℂ)*
      knotCoefficients K (frequencies (D:=K.gap 1) (residues μ K) v) (columns μ v).pivot=
      ThreeKnotProfiles.phase f (K.index 2) := by
  have hh := height_pos μ
  refine anchor_amplitude K (atten K (lo μ K v.1) (hi μ K v.1)) _ _ 1 2 ?_ ?_
    (isMax_one_two K) ?_
  · change ThreeKnotTransport.pivot (height μ) (mode μ v)=1
    rw [mode_F μ v hc,hn]
    unfold ThreeKnotTransport.pivot
    rw [ite_eq_right (by omega),ite_eq_left (by omega)]
  · rw [lo_of_ne μ K v (by rw [hc]; decide),hi_of_ne μ K v (by rw [hc]; decide)]
    exact atten_middle K
  · rw [freq_F μ K v hc,hn]
    have hg := gap_one_cast K
    omega

/-- `H₀`: the lower tied index of the first knot, at the first knot. -/
theorem anchor_H0 (hc : cls μ v.1=1) (hn : v.2.val=9) :
    ((atten K (lo μ K v.1) (hi μ K v.1) (columns μ v).pivot:ℝ):ℂ)*
      knotCoefficients K (frequencies (D:=K.gap 1) (residues μ K) v) (columns μ v).pivot=
      ThreeKnotProfiles.phase f (K.index 0) := by
  refine anchor_amplitude K (atten K (lo μ K v.1) (hi μ K v.1)) _ _ 0 0 ?_ ?_
    (isMax_zero_zero K) ?_
  · change ThreeKnotTransport.pivot (height μ) (mode μ v)=0
    rw [mode_H μ v hc,hn]
    unfold ThreeKnotTransport.pivot
    rw [ite_eq_left (by omega)]
  · rw [hi_of_ne μ K v (by rw [hc]; decide)]
    exact atten_first K _
  · rw [freq_H μ K v hc,hn]
    have hg := gap_zero_cast K
    omega

/-- `G₀`: the upper tied index of the last knot, at the last knot. -/
theorem anchor_G0 (hc : cls μ v.1=2) (hn : v.2.val=9) :
    ((atten K (lo μ K v.1) (hi μ K v.1) (columns μ v).pivot:ℝ):ℂ)*
      knotCoefficients K (frequencies (D:=K.gap 1) (residues μ K) v) (columns μ v).pivot=
      ThreeKnotProfiles.phase f (K.index 3) := by
  have hh := height_pos μ
  have hs := ceilingG_pos μ
  refine anchor_amplitude K (atten K (lo μ K v.1) (hi μ K v.1)) _ _ 2 3 ?_ ?_
    (isMax_two_three K) ?_
  · change ThreeKnotTransport.pivot (height μ) (mode μ v)=2
    rw [mode_G μ v hc,hn]
    unfold ThreeKnotTransport.pivot
    rw [ite_eq_right (by omega),ite_eq_right (by omega)]
  · rw [lo_of_ne μ K v (by rw [hc]; decide)]
    exact atten_last K _
  · rw [freq_G μ K v hc,hn]
    have hg1 := gap_one_cast K
    have hg2 := gap_two_cast K
    omega

end Classes

/-! ### The gauge -/

/-- Rotation taking `F₀` to `F₁`: `w=φ₂/φ₁`. -/
def rot (K : LocalKnots f) : ℂ :=
  ThreeKnotProfiles.phase f (K.index 2)/ThreeKnotProfiles.phase f (K.index 1)

theorem norm_rot (K : LocalKnots f) : ‖rot K‖=1 := by
  rw [rot,norm_div,DropModelParameters.norm_phase_index,DropModelParameters.norm_phase_index,
    div_one]

theorem rot_ne_zero (K : LocalKnots f) : rot K≠0 :=
  div_ne_zero (DropModelParameters.phase_index_ne_zero K 2)
    (DropModelParameters.phase_index_ne_zero K 1)

/-- Unit constant of each residue class: `φ₁/w⁹`, `φ₀/w⁹`, `φ₃/w⁹`. -/
def classConst (K : LocalKnots f) (c : Fin 3) : ℂ :=
  (if c=0 then ThreeKnotProfiles.phase f (K.index 1)
    else if c=1 then ThreeKnotProfiles.phase f (K.index 0)
    else ThreeKnotProfiles.phase f (K.index 3))/rot K^9

/-- Unit constants in the coordinate order of the model `μ`. -/
def gaugeConst (μ : Model) (K : LocalKnots f) (i : Fin 3) : ℂ := classConst K (cls μ i)

theorem norm_gaugeConst (μ : Model) (K : LocalKnots f) (i : Fin 3) :
    ‖gaugeConst μ K i‖=1 := by
  unfold gaugeConst classConst
  rw [norm_div,norm_pow,norm_rot,one_pow,div_one]
  split_ifs <;> exact DropModelParameters.norm_phase_index K _

theorem norm_gaugePhase (μ : Model) (K : LocalKnots f) (v : Index) :
    ‖gaugeConst μ K v.1*Fejer.character (v.2.val:ℤ) (Complex.arg (rot K))*1‖=1 := by
  rw [mul_one,norm_mul,norm_gaugeConst,Fejer.norm_character,mul_one]

/-- On the four known columns the attenuated actual pivot coefficient is the
gauge unit (the model anchors are all 1). -/
theorem gauge_known (μ : Model) (K : LocalKnots f) (v : Index)
    (hv : (columns μ v).known=true) :
    ((atten K (lo μ K v.1) (hi μ K v.1) (columns μ v).pivot:ℝ):ℂ)*
      knotCoefficients K (frequencies (D:=K.gap 1) (residues μ K) v) (columns μ v).pivot=
      gaugeConst μ K v.1*Fejer.character (v.2.val:ℤ) (Complex.arg (rot K))*1 := by
  have hv' : (cls μ v.1=0 ∧ (v.2.val=9 ∨ v.2.val=10)) ∨ (cls μ v.1≠0 ∧ v.2.val=9) :=
    of_decide_eq_true hv
  have hw := rot_ne_zero K
  have hW : rot K^9≠0 := pow_ne_zero 9 hw
  have hw0 : ThreeKnotProfiles.phase f (K.index 1)*rot K=ThreeKnotProfiles.phase f (K.index 2) :=
    mul_div_cancel₀ _ (DropModelParameters.phase_index_ne_zero K 1)
  rw [mul_one,character_arg (rot K) (norm_rot K)]
  unfold gaugeConst classConst
  rcases hv' with ⟨hc,h9|h10⟩|⟨hc,h9⟩
  · rw [anchor_F0 μ K v hc h9,hc,h9,ite_eq_left rfl,div_mul_cancel₀ _ hW]
  · rw [anchor_F1 μ K v hc h10,hc,h10,ite_eq_left rfl]
    exact (DropModelMargin.gauge_algebra10 hw hw0).symm
  · rcases fin3_cases (cls μ v.1) with hc0|hc1|hc2
    · exact absurd hc0 hc
    · rw [anchor_H0 μ K v hc1 h9,hc1,h9,ite_eq_right (by decide),ite_eq_left rfl,
        div_mul_cancel₀ _ hW]
    · rw [anchor_G0 μ K v hc2 h9,hc2,h9,ite_eq_right (by decide),ite_eq_right (by decide),
        div_mul_cancel₀ _ hW]

/-! ### The model inequality -/

/-- The Table S margin of a three-component model in transported-row form; the
anchor phases are all 1. -/
theorem complexMargin_eq (μ : Model) (raw : Fin 3 → Index → ℂ) (p : Fin 3 → ℝ) :
    complexMargin μ raw p=
      SurrogateTransport.numerator (fun v => factors (columns μ v) (p 0) (p 1))
          (fun v => (columns μ v).known) raw-
        (171/100)*∑ l, value (sampleNorm μ) (WithLp.toLp 2
          (testRows (fun v => factors (columns μ v) (p 0) (p 1))
            (fun v => (columns μ v).pivot) (fun v => (columns μ v).known)
            (fun _ => (1:ℂ)) raw l)) := rfl

/-- **Section 9, equation (testmargin) for the six three-component Table S
models.** For an actual local configuration with all three normalized knot
norms at most `C₁=171/100`, if the cyclic scalar test of the three residue
classes modulo `E=K.gap 1` is bounded by the model's sample norm and the model
ceilings dominate the gap ratios (`d/E ≤ r/h`, `D/E ≤ s₁/h`), then every complex
raw row has nonpositive margin at the actual parameter point. -/
theorem peak_margin_nonpos (hf : Differentiable ℂ f) (K : LocalKnots f) (μ : Model)
    (hcyc : CyclicCap (D:=K.gap 1) (sampleNorm μ) (residues μ K))
    (hH : K.gap 0*height μ≤ceilingH μ*K.gap 1) (hG : K.gap 2*height μ≤ceilingG μ*K.gap 1)
    (hcap : K.Capped (171/100)) :
    ∀ raw : Fin 3 → Index → ℂ, complexMargin μ raw (pointThree μ K)≤0 := by
  intro raw
  rw [complexMargin_eq]
  change SurrogateTransport.numerator
        (fun v => factors (columns μ v) (a K (height μ)) (b K (height μ)))
        (fun v => (columns μ v).known) raw-
      (171/100)*∑ l, value (sampleNorm μ) (WithLp.toLp 2
        (testRows (fun v => factors (columns μ v) (a K (height μ)) (b K (height μ)))
          (fun v => (columns μ v).pivot) (fun v => (columns μ v).known)
          (fun _ => (1:ℂ)) raw l))≤0
  refine margin_twist (sampleNorm μ) (171/100)
    (fun v => factors (columns μ v) (a K (height μ)) (b K (height μ)))
    (fun v => (columns μ v).pivot) (fun v => (columns μ v).known) (fun _ => (1:ℂ))
    (gaugeConst μ K) (norm_gaugeConst μ K) (Complex.arg (rot K)) ?_ raw
  intro raw'
  exact model_margin_nonpos hf K (sampleNorm μ) (residues μ K) hcyc (columns μ)
    (height_pos μ) (mode μ) (fun _ => rfl) (fun _ => rfl) (lo μ K) (hi μ K)
    (lo_nonneg μ K hH) (hi_nonneg μ K hG) (mode_scaled μ K)
    (fun v => gaugeConst μ K v.1*Fejer.character (v.2.val:ℤ) (Complex.arg (rot K))*1)
    (norm_gaugePhase μ K) (gauge_known μ K) hcap raw'

/-- The same at any parameter vector whose first two coordinates are the
actual `(a,b)`: the third coordinate is not used by these models. -/
theorem peak_margin_nonpos_of_eq (hf : Differentiable ℂ f) (K : LocalKnots f) (μ : Model)
    (hcyc : CyclicCap (D:=K.gap 1) (sampleNorm μ) (residues μ K))
    (hH : K.gap 0*height μ≤ceilingH μ*K.gap 1) (hG : K.gap 2*height μ≤ceilingG μ*K.gap 1)
    (hcap : K.Capped (171/100)) (p : Fin 3 → ℝ) (h0 : p 0=a K (height μ))
    (h1 : p 1=b K (height μ)) (raw : Fin 3 → Index → ℂ) : complexMargin μ raw p≤0 := by
  rw [complexMargin_congr μ raw (q:=pointThree μ K) h0 h1]
  exact peak_margin_nonpos hf K μ hcyc hH hG hcap raw

end
end Erdos513.PeakModelThree
