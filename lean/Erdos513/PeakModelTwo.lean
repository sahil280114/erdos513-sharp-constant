/- The Section 9 model inequality for the two coincident integer Table S models
(orders two and three) at an actual local configuration with `d+D=E`. The
classes `F,J` have frequencies `En`, `En-d` relative to `K.index 1`; because
`d/E=r/h` exactly there is no attenuation. A rotation and one unit constant per
class gauge the anchors `F₀,F₁,J₀` to 1 and turn `J₂` into the invariant phase
`ν`; a conjugation gives `ν=e^{iπt}`. The cyclic cap is a hypothesis. The
frequency, anchor and gauge lemmas do not mention the model (they take the
pivot assignment and the phase flag as arguments): the ninth model reuses them.
Original mathematics: Will Howe, Grant Huffman, Jensen Kohlmeyer, Liam Kruer,
Hexagon 2611.00583v1, Sections 9.2-9.3 (with Section 8). Reused Lean
foundations: Tejasvi Singh Tomar (Apache-2.0). Prepared with AI assistance. -/
import Erdos513.PeakModelThree

namespace Erdos513.PeakModelTwo
open Complex SurrogateNorms SurrogateCoefficientMean SurrogateTransport SurrogateMonomialRows
open SurrogateFourierDuality LocalKnotsDuality DropModelGauge
open PeakModelParameters PeakModelTransport SurrogateSModels.Two
open scoped BigOperators
noncomputable section

variable {f : ℂ → ℂ}

/-! ### Residues, frequencies and the four tied coefficients -/

/-- Frequency, relative to `K.index 1`, of mode index 0 (`n=-9`) of each
residue class: `F ↦ -9E`, `J ↦ -9E-d`. -/
def residues (K : LocalKnots f) (i : Fin 2) : ℤ :=
  if i=0 then -9*(K.gap 1:ℤ) else -9*(K.gap 1:ℤ)-(K.gap 0:ℤ)

/-- The class `J` is the class `F` shifted by `-d`. -/
theorem residues_sub (K : LocalKnots f) : residues K 1-residues K 0=-(K.gap 0:ℤ) := by
  have h10 : (1:Fin 2)≠0 := by decide
  simp only [residues,h10,ite_true,ite_false]
  ring

section Frequencies
variable (K : LocalKnots f) (v : Fin 2 × Fin 19)

theorem freq_F (hc : v.1=0) :
    frequencies (D:=K.gap 1) (residues K) v=(K.gap 1:ℤ)*((v.2.val:ℤ)-9) := by
  simp only [frequencies,residues,hc,ite_true]
  ring

theorem freq_J (hc : v.1≠0) :
    frequencies (D:=K.gap 1) (residues K) v=(K.gap 1:ℤ)*((v.2.val:ℤ)-9)-(K.gap 0:ℤ) := by
  simp only [frequencies,residues,hc,ite_false]
  ring

/-- `F₀` sits on `K.index 1`, active at the first knot. -/
theorem coeff_F0 (hc : v.1=0) (hn : v.2.val=9) :
    knotCoefficients K (frequencies (D:=K.gap 1) (residues K) v) 0=
      ThreeKnotProfiles.phase f (K.index 1) := by
  have e : frequencies (D:=K.gap 1) (residues K) v=(K.index 1:ℤ)-(K.index 1:ℤ) := by
    rw [freq_F K v hc,hn]
    omega
  rw [e]
  exact knotCoefficients_of_isMax K 0 (isMax_zero_one K)

/-- `F₁` sits on `K.index 2`, active at the middle knot. -/
theorem coeff_F1 (hc : v.1=0) (hn : v.2.val=10) :
    knotCoefficients K (frequencies (D:=K.gap 1) (residues K) v) 1=
      ThreeKnotProfiles.phase f (K.index 2) := by
  have e : frequencies (D:=K.gap 1) (residues K) v=(K.index 2:ℤ)-(K.index 1:ℤ) := by
    rw [freq_F K v hc,hn]
    have hg := gap_one_cast K
    omega
  rw [e]
  exact knotCoefficients_of_isMax K 1 (isMax_one_two K)

/-- `J₀` sits on `K.index 0`, active at the first knot. -/
theorem coeff_J0 (hc : v.1≠0) (hn : v.2.val=9) :
    knotCoefficients K (frequencies (D:=K.gap 1) (residues K) v) 0=
      ThreeKnotProfiles.phase f (K.index 0) := by
  have e : frequencies (D:=K.gap 1) (residues K) v=(K.index 0:ℤ)-(K.index 1:ℤ) := by
    rw [freq_J K v hc,hn]
    have hg := gap_zero_cast K
    omega
  rw [e]
  exact knotCoefficients_of_isMax K 0 (isMax_zero_zero K)

/-- `J₂` sits on `K.index 3`, active at the last knot, when `d+D=E`. -/
theorem coeff_J2 (hsum : K.gap 0+K.gap 2=K.gap 1) (hc : v.1≠0) (hn : v.2.val=11) :
    knotCoefficients K (frequencies (D:=K.gap 1) (residues K) v) 2=
      ThreeKnotProfiles.phase f (K.index 3) := by
  have e : frequencies (D:=K.gap 1) (residues K) v=(K.index 3:ℤ)-(K.index 1:ℤ) := by
    rw [freq_J K v hc,hn]
    have hg0 := gap_zero_cast K
    have hg1 := gap_one_cast K
    have hg2 := gap_two_cast K
    omega
  rw [e]
  exact knotCoefficients_of_isMax K 2 (isMax_two_three K)

end Frequencies

/-! ### The gauge -/

/-- Unit constants of the two residue classes: `φ₁/w⁹` on `F`, `φ₀/w⁹` on `J`,
with the rotation `w=φ₂/φ₁` (`PeakModelThree.rot`). -/
def gaugeConst (K : LocalKnots f) (i : Fin 2) : ℂ :=
  (if i=0 then ThreeKnotProfiles.phase f (K.index 1)
    else ThreeKnotProfiles.phase f (K.index 0))/PeakModelThree.rot K^9

theorem norm_gaugeConst (K : LocalKnots f) (i : Fin 2) : ‖gaugeConst K i‖=1 := by
  unfold gaugeConst
  rw [norm_div,norm_pow,PeakModelThree.norm_rot,one_pow,div_one]
  split_ifs <;> exact DropModelParameters.norm_phase_index K _

theorem gaugeConst_F (K : LocalKnots f) {i : Fin 2} (hc : i=0) :
    gaugeConst K i=ThreeKnotProfiles.phase f (K.index 1)/PeakModelThree.rot K^9 := by
  unfold gaugeConst
  rw [ite_eq_left hc]

theorem gaugeConst_J (K : LocalKnots f) {i : Fin 2} (hc : i≠0) :
    gaugeConst K i=ThreeKnotProfiles.phase f (K.index 0)/PeakModelThree.rot K^9 := by
  unfold gaugeConst
  rw [ite_eq_right hc]

/-- Model anchor phases for a phase flag: `z` on the flagged columns, 1 elsewhere. -/
def flagPhase (ph : Fin 2 × Fin 19 → Bool) (z : ℂ) (v : Fin 2 × Fin 19) : ℂ :=
  if ph v then z else 1

theorem flagPhase_of_true (ph : Fin 2 × Fin 19 → Bool) (z : ℂ) (v : Fin 2 × Fin 19)
    (h : ph v=true) : flagPhase ph z v=z := ite_eq_left h

theorem flagPhase_of_not (ph : Fin 2 × Fin 19 → Bool) (z : ℂ) (v : Fin 2 × Fin 19)
    (h : ¬ph v=true) : flagPhase ph z v=1 := ite_eq_right h

theorem norm_flagPhase (ph : Fin 2 × Fin 19 → Bool) (z : ℂ) (hz : ‖z‖=1)
    (v : Fin 2 × Fin 19) : ‖flagPhase ph z v‖=1 := by
  by_cases hp : ph v=true
  · rw [flagPhase_of_true ph z v hp,hz]
  · rw [flagPhase_of_not ph z v hp,norm_one]

theorem flagPhase_conj (ph : Fin 2 × Fin 19 → Bool) (z : ℂ) :
    flagPhase ph ((starRingEnd ℂ) z)=fun v => (starRingEnd ℂ) (flagPhase ph z v) := by
  funext v
  by_cases hp : ph v=true
  · rw [flagPhase_of_true ph _ v hp,flagPhase_of_true ph z v hp]
  · rw [flagPhase_of_not ph _ v hp,flagPhase_of_not ph z v hp,map_one]

theorem norm_gaugePhase (K : LocalKnots f) (ph : Fin 2 × Fin 19 → Bool) (v : Fin 2 × Fin 19) :
    ‖gaugeConst K v.1*Fejer.character (v.2.val:ℤ) (Complex.arg (PeakModelThree.rot K))*
      flagPhase ph (nu K) v‖=1 := by
  rw [norm_mul,norm_mul,norm_gaugeConst,Fejer.norm_character,
    norm_flagPhase ph _ (norm_nu K),mul_one,mul_one]

theorem gauge_algebra_J2 {p0 p1 p2 p3 w : ℂ} (hw : w≠0) (h0 : p0≠0) (h2 : p2≠0)
    (hw0 : p1*w=p2) : p0/w^9*w^11*(p3*p1^2/(p0*p2^2))=p3 := by
  have hW : w^9≠0 := pow_ne_zero 9 hw
  have hP : p0*p2^2≠0 := mul_ne_zero h0 (pow_ne_zero 2 h2)
  calc p0/w^9*w^11*(p3*p1^2/(p0*p2^2))=(p0/w^9*w^9)*w^2*(p3*p1^2/(p0*p2^2)) := by ring
    _ = p0*w^2*(p3*p1^2/(p0*p2^2)) := by rw [div_mul_cancel₀ p0 hW]
    _ = p0*(p1*w)^2*p3/(p0*p2^2) := by ring
    _ = p0*p2^2*p3/(p0*p2^2) := by rw [hw0]
    _ = p3 := mul_div_cancel_left₀ p3 hP

/-- At the four anchors the tied coefficient at the anchor's knot is the gauge
unit `c_i·wⁿ` times the model phase (`ν` on `J₂`, 1 on `F₀,F₁,J₀`), for any
pivot assignment taking the values `0,1,0,2` there and any phase flag marking
exactly `J₂`. -/
theorem gauge_known (K : LocalKnots f) (hsum : K.gap 0+K.gap 2=K.gap 1)
    (ph : Fin 2 × Fin 19 → Bool) (piv : Fin 2 × Fin 19 → Fin 3) (v : Fin 2 × Fin 19)
    (hph : ph v=true ↔ (v.1=1 ∧ v.2.val=11))
    (hv : (v.1=0 ∧ (v.2.val=9 ∨ v.2.val=10)) ∨ (v.1=1 ∧ (v.2.val=9 ∨ v.2.val=11)))
    (hp9 : v.2.val=9 → piv v=0) (hp10 : v.1=0 → v.2.val=10 → piv v=1)
    (hp11 : v.1=1 → v.2.val=11 → piv v=2) :
    knotCoefficients K (frequencies (D:=K.gap 1) (residues K) v) (piv v)=
      gaugeConst K v.1*Fejer.character (v.2.val:ℤ) (Complex.arg (PeakModelThree.rot K))*
        flagPhase ph (nu K) v := by
  have hw := PeakModelThree.rot_ne_zero K
  have hW : PeakModelThree.rot K^9≠0 := pow_ne_zero 9 hw
  have hw0 : ThreeKnotProfiles.phase f (K.index 1)*PeakModelThree.rot K=
      ThreeKnotProfiles.phase f (K.index 2) :=
    mul_div_cancel₀ _ (DropModelParameters.phase_index_ne_zero K 1)
  have h10 : (1:Fin 2)≠0 := by decide
  rw [character_arg (PeakModelThree.rot K) (PeakModelThree.norm_rot K)]
  rcases hv with ⟨hc,h9|hn⟩|⟨hc,h9|hn⟩
  · have hf : ¬ph v=true := fun h => by have h2 := (hph.mp h).2; omega
    rw [hp9 h9,coeff_F0 K v hc h9,gaugeConst_F K hc,flagPhase_of_not ph _ v hf,mul_one,h9,
      div_mul_cancel₀ _ hW]
  · have hf : ¬ph v=true := fun h => by have h2 := (hph.mp h).2; omega
    rw [hp10 hc hn,coeff_F1 K v hc hn,gaugeConst_F K hc,flagPhase_of_not ph _ v hf,mul_one,hn]
    exact (DropModelMargin.gauge_algebra10 hw hw0).symm
  · have hc' : v.1≠0 := by rw [hc]; exact h10
    have hf : ¬ph v=true := fun h => by have h2 := (hph.mp h).2; omega
    rw [hp9 h9,coeff_J0 K v hc' h9,gaugeConst_J K hc',flagPhase_of_not ph _ v hf,mul_one,h9,
      div_mul_cancel₀ _ hW]
  · have hc' : v.1≠0 := by rw [hc]; exact h10
    rw [hp11 hc hn,coeff_J2 K v hsum hc' hn,gaugeConst_J K hc',
      flagPhase_of_true ph _ v (hph.mpr ⟨hc,hn⟩),hn]
    unfold PeakModelParameters.nu
    exact (gauge_algebra_J2 hw (DropModelParameters.phase_index_ne_zero K 0)
      (DropModelParameters.phase_index_ne_zero K 2) hw0).symm

/-! ### The two integer models -/

theorem height_pos (μ : Model) : 0<height μ := by cases μ <;> decide
theorem ceiling_lt_height (μ : Model) : ceiling μ<height μ := by cases μ <;> decide

section Models
variable (μ : Model) (K : LocalKnots f) (v : Index)

theorem mode_F (hc : v.1=0) : mode μ v=(height μ:ℤ)*((v.2.val:ℤ)-9) := by
  simp only [mode,hc,ite_true,add_zero]

theorem mode_J (hc : v.1≠0) : mode μ v=(height μ:ℤ)*((v.2.val:ℤ)-9)-(ceiling μ:ℤ) := by
  simp only [mode,hc,ite_false]
  ring

/-- With `d·h=r·E` the scaled model mode is the actual frequency: the
attenuation exponents are zero. -/
theorem mode_scaled (hord : K.gap 0*height μ=ceiling μ*K.gap 1) :
    (K.gap 1:ℝ)/(height μ:ℝ)*(mode μ v:ℝ)=
      (frequencies (D:=K.gap 1) (residues K) v:ℝ)+0-0 := by
  have hh : (height μ:ℝ)≠0 := by exact_mod_cast (height_pos μ).ne'
  have hdh : (K.gap 1:ℝ)/(height μ:ℝ)*(height μ:ℝ)=(K.gap 1:ℝ) := div_mul_cancel₀ _ hh
  have hb : (K.gap 0:ℝ)*(height μ:ℝ)=(ceiling μ:ℝ)*(K.gap 1:ℝ) := by exact_mod_cast hord
  have hr : (K.gap 1:ℝ)/(height μ:ℝ)*(ceiling μ:ℝ)=(K.gap 0:ℝ) := by
    rw [div_mul_eq_mul_div,div_eq_iff hh]
    linear_combination (-1:ℝ)*hb
  by_cases hc : v.1=0
  · rw [mode_F μ v hc,freq_F K v hc]
    push_cast
    linear_combination ((v.2.val:ℝ)-9)*hdh
  · rw [mode_J μ v hc,freq_J K v hc]
    push_cast
    linear_combination ((v.2.val:ℝ)-9)*hdh-hr

theorem pivot_nine (hn : v.2.val=9) : (columns μ v).pivot=0 := by
  change ThreeKnotTransport.pivot (height μ) (mode μ v)=0
  by_cases hc : v.1=0
  · rw [mode_F μ v hc,hn]
    unfold ThreeKnotTransport.pivot
    rw [ite_eq_left (by omega)]
  · rw [mode_J μ v hc,hn]
    unfold ThreeKnotTransport.pivot
    rw [ite_eq_left (by omega)]

theorem pivot_ten (hc : v.1=0) (hn : v.2.val=10) : (columns μ v).pivot=1 := by
  have hh := height_pos μ
  change ThreeKnotTransport.pivot (height μ) (mode μ v)=1
  rw [mode_F μ v hc,hn]
  unfold ThreeKnotTransport.pivot
  rw [ite_eq_right (by omega),ite_eq_left (by omega)]

theorem pivot_eleven (hc : v.1≠0) (hn : v.2.val=11) : (columns μ v).pivot=2 := by
  have hr := ceiling_lt_height μ
  change ThreeKnotTransport.pivot (height μ) (mode μ v)=2
  rw [mode_J μ v hc,hn]
  unfold ThreeKnotTransport.pivot
  rw [ite_eq_right (by omega),ite_eq_right (by omega)]

/-- No attenuation: both exponents vanish. -/
theorem atten_unit (l : Fin 3) : atten K 0 0 l=1 := by
  rcases PeakModelThree.fin3_cases l with rfl|rfl|rfl
  · exact atten_first K 0
  · exact atten_middle K
  · exact atten_last K 0

/-- On the four known columns the actual pivot coefficient is the gauge unit
times the model phase with `ν` on `J₂`. -/
theorem known_phase (hsum : K.gap 0+K.gap 2=K.gap 1) (hv : (columns μ v).known=true) :
    ((atten K 0 0 (columns μ v).pivot:ℝ):ℂ)*
      knotCoefficients K (frequencies (D:=K.gap 1) (residues K) v) (columns μ v).pivot=
      gaugeConst K v.1*Fejer.character (v.2.val:ℤ) (Complex.arg (PeakModelThree.rot K))*
        flagPhase (fun v => (columns μ v).phase) (nu K) v := by
  rw [atten_unit K,Complex.ofReal_one,one_mul]
  exact gauge_known K hsum (fun v => (columns μ v).phase) (fun v => (columns μ v).pivot) v
    decide_eq_true_iff (of_decide_eq_true hv) (pivot_nine μ v) (pivot_ten μ v)
    (fun hc hn => pivot_eleven μ v (by rw [hc]; decide) hn)

end Models

/-! ### The model inequality -/

/-- The Table S margin of a coincident integer model in transported-row form. -/
theorem complexMargin_eq (μ : Model) (raw : Fin 3 → Index → ℂ) (p : Fin 3 → ℝ) :
    complexMargin μ raw p=
      SurrogateTransport.numerator (fun v => factors (columns μ v) (p 0) (p 1))
          (fun v => (columns μ v).known) raw-
        (171/100)*∑ l, value (sampleNorm μ) (WithLp.toLp 2
          (testRows (fun v => factors (columns μ v) (p 0) (p 1))
            (fun v => (columns μ v).pivot) (fun v => (columns μ v).known)
            (flagPhase (fun v => (columns μ v).phase) (SurrogateMonomialRows.phase (p 2)))
            raw l)) := rfl

/-- The margin with the model phases `1,1,1,ν` on the anchors `F₀,F₁,J₀,J₂`. -/
theorem nu_margin (hf : Differentiable ℂ f) (K : LocalKnots f) (μ : Model)
    (hcyc : CyclicCap (D:=K.gap 1) (sampleNorm μ) (residues K))
    (hord : K.gap 0*height μ=ceiling μ*K.gap 1) (hsum : K.gap 0+K.gap 2=K.gap 1)
    (hcap : K.Capped (171/100)) (raw : Fin 3 → Index → ℂ) :
    SurrogateTransport.numerator
        (fun v => factors (columns μ v) (a K (height μ)) (b K (height μ)))
        (fun v => (columns μ v).known) raw-
      (171/100)*∑ l, value (sampleNorm μ) (WithLp.toLp 2
        (testRows (fun v => factors (columns μ v) (a K (height μ)) (b K (height μ)))
          (fun v => (columns μ v).pivot) (fun v => (columns μ v).known)
          (flagPhase (fun v => (columns μ v).phase) (nu K)) raw l))≤0 := by
  refine margin_twist (sampleNorm μ) (171/100)
    (fun v => factors (columns μ v) (a K (height μ)) (b K (height μ)))
    (fun v => (columns μ v).pivot) (fun v => (columns μ v).known)
    (flagPhase (fun v => (columns μ v).phase) (nu K))
    (gaugeConst K) (norm_gaugeConst K) (Complex.arg (PeakModelThree.rot K)) ?_ raw
  intro raw'
  exact model_margin_nonpos hf K (sampleNorm μ) (residues K) hcyc (columns μ)
    (height_pos μ) (mode μ) (fun _ => rfl) (fun _ => rfl) (fun _ => 0) (fun _ => 0)
    (fun _ => le_rfl) (fun _ => le_rfl) (fun v => mode_scaled μ K v hord)
    (fun v => gaugeConst K v.1*Fejer.character (v.2.val:ℤ) (Complex.arg (PeakModelThree.rot K))*
      flagPhase (fun v => (columns μ v).phase) (nu K) v)
    (norm_gaugePhase K _) (fun v hv => known_phase μ K v hsum hv) hcap raw'

/-- **Section 9, equation (testmargin) for the two coincident integer Table S
models.** For an actual local configuration with `d+D=E` and `d/E=r/h`
(`2d=E` for order two, `3d=E` for order three), all three normalized knot norms
at most `C₁=171/100`, if the cyclic scalar test of the two residue classes
modulo `E=K.gap 1` is bounded by the model's sample norm, then every complex
raw row has nonpositive margin at the actual parameter point `(a,b,t)`. -/
theorem peak_margin_nonpos (hf : Differentiable ℂ f) (K : LocalKnots f) (μ : Model)
    (hcyc : CyclicCap (D:=K.gap 1) (sampleNorm μ) (residues K))
    (hord : K.gap 0*height μ=ceiling μ*K.gap 1) (hsum : K.gap 0+K.gap 2=K.gap 1)
    (hcap : K.Capped (171/100)) :
    ∀ raw : Fin 3 → Index → ℂ, complexMargin μ raw (pointTwo μ K)≤0 := by
  intro raw
  rw [complexMargin_eq]
  change SurrogateTransport.numerator
        (fun v => factors (columns μ v) (a K (height μ)) (b K (height μ)))
        (fun v => (columns μ v).known) raw-
      (171/100)*∑ l, value (sampleNorm μ) (WithLp.toLp 2
        (testRows (fun v => factors (columns μ v) (a K (height μ)) (b K (height μ)))
          (fun v => (columns μ v).pivot) (fun v => (columns μ v).known)
          (flagPhase (fun v => (columns μ v).phase) (SurrogateMonomialRows.phase (t K)))
          raw l))≤0
  rcases le_total 0 (nu K).im with him|him
  · rw [phase_t_of_im_nonneg K him]
    exact nu_margin hf K μ hcyc hord hsum hcap raw
  · rw [phase_t_of_im_nonpos K him,flagPhase_conj]
    exact margin_conj (sampleNorm μ) (171/100)
      (fun v => factors (columns μ v) (a K (height μ)) (b K (height μ)))
      (fun v => (columns μ v).pivot) (fun v => (columns μ v).known)
      (flagPhase (fun v => (columns μ v).phase) (nu K))
      (fun raw' => nu_margin hf K μ hcyc hord hsum hcap raw') raw

end
end Erdos513.PeakModelTwo
