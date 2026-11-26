/- The Section 10 model inequality at an actual local configuration: for gaps
`d,d,E` with `0<E<d` and all three knot norms at most `C_0`, every complex raw
row has nonpositive Table D margin at the actual parameter point `(a,b,t)`.
The proof instantiates the attenuated three-knot duality with the two residue
classes modulo `d`, then removes the actual anchor phases by a rotation, one
unit constant per class and, if needed, a conjugation.
Original mathematics: Will Howe, Grant Huffman, Jensen Kohlmeyer, Liam Kruer,
Hexagon 2611.00583v1, Section 10 (with Section 8). Reused Lean foundations:
Tejasvi Singh Tomar (Apache-2.0). Prepared with AI assistance. -/
import Erdos513.DropModelTransport
import Erdos513.DropModelGaugeMargin

namespace Erdos513.DropModelMargin
open Complex SurrogateNorms SurrogateCoefficientMean SurrogateTransport SurrogateDModels
open DropParameters DropModelParameters DropModelCyclic DropModelTransport DropModelGauge
open LocalKnotsDuality
open scoped BigOperators Real
noncomputable section

variable {f : ℂ → ℂ}

/-- Model transport factors at the actual parameters `(a K,b K)`. -/
def g (K : LocalKnots f) (v : Index) : Fin 3 → ℝ :=
  SurrogateMonomialRows.factors (columns (model K) v) (a K) (b K)
/-- Model pivots. -/
def piv (K : LocalKnots f) (v : Index) : Fin 3 := (columns (model K) v).pivot
/-- The four known anchor columns. -/
def kn (K : LocalKnots f) (v : Index) : Bool := (columns (model K) v).known
/-- Model anchor phases: `z` on the third tied coefficient, `1` elsewhere. -/
def modelPhase (K : LocalKnots f) (z : ℂ) (v : Index) : ℂ :=
  if (columns (model K) v).phase then z else 1

theorem modelPhase_of_eq (K : LocalKnots f) (z : ℂ) (v : Index) (h : v.1=0 ∧ v.2.val=11) :
    modelPhase K z v=z := ite_eq_left (decide_eq_true h)

theorem modelPhase_of_ne (K : LocalKnots f) (z : ℂ) (v : Index) (h : ¬(v.1=0 ∧ v.2.val=11)) :
    modelPhase K z v=1 := ite_eq_right (fun hp => h (of_decide_eq_true hp))

theorem norm_modelPhase (K : LocalKnots f) (z : ℂ) (hz : ‖z‖=1) (v : Index) :
    ‖modelPhase K z v‖=1 := by
  by_cases hp : (columns (model K) v).phase=true
  · simp only [modelPhase,hp,ite_true,hz]
  · simp only [modelPhase,hp,Bool.false_eq_true,ite_false,norm_one]

theorem modelPhase_conj (K : LocalKnots f) (z : ℂ) :
    modelPhase K ((starRingEnd ℂ) z)=fun v => (starRingEnd ℂ) (modelPhase K z v) := by
  funext v
  by_cases hp : (columns (model K) v).phase=true
  · simp only [modelPhase,hp,ite_true]
  · simp only [modelPhase,hp,Bool.false_eq_true,ite_false,map_one]

/-- The Table D margin in transported-row form. -/
theorem complexMargin_eq (K : LocalKnots f) (raw : Fin 3 → Index → ℂ) :
    complexMargin (model K) raw (point K)=
      numerator (g K) (kn K) raw-(85459/50000)*∑ l, value (sampleNorm (model K))
        (WithLp.toLp 2 (testRows (g K) (piv K) (kn K)
          (modelPhase K (SurrogateMonomialRows.phase (t K))) raw l)) := rfl

/-! ### Duality with the actual anchor phases -/

/-- The attenuated three-knot duality for the model factors, for any unit
anchor phases that agree with the actual virtual amplitudes on the four known
columns. -/
theorem margin_of_phases (hf : Differentiable ℂ f) (K : LocalKnots f)
    (h21 : K.gap 2<K.gap 1) (hcap : K.Capped (85459/50000)) (phase : Index → ℂ)
    (hphase : ∀ v, ‖phase v‖=1) (hknown : ∀ v, kn K v=true → amplitude K v=phase v)
    (raw : Fin 3 → Index → ℂ) :
    numerator (g K) (kn K) raw-(85459/50000)*∑ l, value (sampleNorm (model K))
      (WithLp.toLp 2 (testRows (g K) (piv K) (kn K) phase raw l))≤0 :=
  attenuated_margin_nonpos (D:=K.gap 1) hf K (residues K) (sampleNorm (model K))
    (cyclicCap K h21) (g K) (piv K) (kn K) phase (amplitude K) raw (atten K)
    (atten_nonneg K) (atten_le_one K h21) (fun v => factors_pivot (model K) v (a K) (b K))
    hphase hknown (fun v l => model_transport K v l) hcap

/-! ### The gauge -/

/-- Rotation taking the first shared phase to the second: `w=φ₁/φ₀`. -/
def rot (K : LocalKnots f) : ℂ :=
  ThreeKnotProfiles.phase f (K.index 1)/ThreeKnotProfiles.phase f (K.index 0)

/-- Unit constants of the two residue classes. -/
def gaugeConst (K : LocalKnots f) (i : Fin 2) : ℂ :=
  if i=0 then ThreeKnotProfiles.phase f (K.index 0)/rot K^9
  else ThreeKnotProfiles.phase f (K.index 3)/rot K^12

/-- The gauge unit `c_i·w^n` of column `(i,n)`. -/
def gauge (K : LocalKnots f) (v : Index) : ℂ :=
  gaugeConst K v.1*Fejer.character (v.2.val:ℤ) (Complex.arg (rot K))

theorem norm_rot (K : LocalKnots f) : ‖rot K‖=1 := by
  rw [rot,norm_div,norm_phase_index,norm_phase_index,div_one]

theorem rot_ne_zero (K : LocalKnots f) : rot K≠0 :=
  div_ne_zero (phase_index_ne_zero K 1) (phase_index_ne_zero K 0)

theorem gaugeConst_zero (K : LocalKnots f) :
    gaugeConst K 0=ThreeKnotProfiles.phase f (K.index 0)/rot K^9 := ite_eq_left rfl

theorem gaugeConst_one (K : LocalKnots f) :
    gaugeConst K 1=ThreeKnotProfiles.phase f (K.index 3)/rot K^12 :=
  ite_eq_right (by decide)

theorem norm_gaugeConst (K : LocalKnots f) (i : Fin 2) : ‖gaugeConst K i‖=1 := by
  unfold gaugeConst
  split_ifs <;> rw [norm_div,norm_pow,norm_rot,norm_phase_index,one_pow,div_one]

theorem character_arg (K : LocalKnots f) (n : ℕ) :
    Fejer.character (n:ℤ) (Complex.arg (rot K))=rot K^n := by
  have h := Complex.norm_mul_exp_arg_mul_I (rot K)
  rw [norm_rot,Complex.ofReal_one,one_mul] at h
  unfold Fejer.character
  rw [Int.cast_natCast,mul_assoc,Complex.exp_nat_mul,h]

theorem gauge_zero (K : LocalKnots f) (n : Fin 19) :
    gauge K (0,n)=ThreeKnotProfiles.phase f (K.index 0)/rot K^9*rot K^n.val := by
  change gaugeConst K 0*Fejer.character (n.val:ℤ) (Complex.arg (rot K))=_
  rw [character_arg,gaugeConst_zero]

theorem gauge_one (K : LocalKnots f) (n : Fin 19) :
    gauge K (1,n)=ThreeKnotProfiles.phase f (K.index 3)/rot K^12*rot K^n.val := by
  change gaugeConst K 1*Fejer.character (n.val:ℤ) (Complex.arg (rot K))=_
  rw [character_arg,gaugeConst_one]

theorem gauge_algebra10 {p0 p1 w : ℂ} (hw : w≠0) (hw0 : p0*w=p1) : p0/w^9*w^10=p1 := by
  have hW : w^9≠0 := pow_ne_zero 9 hw
  calc p0/w^9*w^10=(p0/w^9*w^9)*w := by ring
    _ = p0*w := by rw [div_mul_cancel₀ p0 hW]
    _ = p1 := hw0

theorem gauge_algebra11 {p0 p1 p2 w : ℂ} (hw : w≠0) (h1 : p1≠0) (hw0 : p0*w=p1) :
    p0/w^9*w^11*(p0*p2/p1^2)=p2 := by
  have hW : w^9≠0 := pow_ne_zero 9 hw
  have hP : p1^2≠0 := pow_ne_zero 2 h1
  calc p0/w^9*w^11*(p0*p2/p1^2)=(p0/w^9*w^9)*w^2*(p0*p2/p1^2) := by ring
    _ = p0*w^2*(p0*p2/p1^2) := by rw [div_mul_cancel₀ p0 hW]
    _ = (p0*w)^2*p2/p1^2 := by ring
    _ = p1^2*p2/p1^2 := by rw [hw0]
    _ = p2 := mul_div_cancel_left₀ p2 hP

/-- On the four known columns the actual amplitude is the gauge unit times the
model phase with `ξ` on the third tied coefficient. -/
theorem gauge_known (K : LocalKnots f) (h01 : K.gap 0=K.gap 1) (v : Index)
    (hv : kn K v=true) : amplitude K v=gauge K v*modelPhase K (xi K) v := by
  obtain ⟨i,n⟩ := v
  have hv' : (i=0 ∧ (n.val=9 ∨ n.val=10 ∨ n.val=11)) ∨ (i=1 ∧ n.val=12) := by
    simpa [kn,columns] using hv
  have hw := rot_ne_zero K
  have hw0 : ThreeKnotProfiles.phase f (K.index 0)*rot K=ThreeKnotProfiles.phase f (K.index 1) :=
    mul_div_cancel₀ _ (phase_index_ne_zero K 0)
  have hne : (1:Fin 2)≠0 := by decide
  rcases hv' with ⟨rfl,h9|h10|h11⟩|⟨rfl,h12⟩
  · rw [amplitude_anchor9 K h01 n h9,gauge_zero,h9,
      modelPhase_of_ne K _ (0,n) (fun h => by have h2 : n.val=11 := h.2; omega),mul_one,
      div_mul_cancel₀ _ (pow_ne_zero 9 hw)]
  · rw [amplitude_anchor10 K n h10,gauge_zero,h10,
      modelPhase_of_ne K _ (0,n) (fun h => by have h2 : n.val=11 := h.2; omega),mul_one]
    exact (gauge_algebra10 hw hw0).symm
  · rw [amplitude_anchor11 K n h11,gauge_zero,h11,modelPhase_of_eq K _ (0,n) ⟨rfl,h11⟩]
    exact (gauge_algebra11 hw (phase_index_ne_zero K 1) hw0).symm
  · rw [amplitude_anchor12 K n h12,gauge_one,h12,
      modelPhase_of_ne K _ (1,n) (fun h => hne h.1),mul_one,
      div_mul_cancel₀ _ (pow_ne_zero 12 hw)]

theorem norm_gaugePhase (K : LocalKnots f) (v : Index) :
    ‖gaugeConst K v.1*Fejer.character (v.2.val:ℤ) (Complex.arg (rot K))*
      modelPhase K (xi K) v‖=1 := by
  rw [norm_mul,norm_mul,norm_gaugeConst,Fejer.norm_character,
    norm_modelPhase K _ (norm_xi K),mul_one,mul_one]

/-- The margin with the model phases `1,1,ξ,1` on the anchors. -/
theorem xi_margin (hf : Differentiable ℂ f) (K : LocalKnots f)
    (h01 : K.gap 0=K.gap 1) (h21 : K.gap 2<K.gap 1) (hcap : K.Capped (85459/50000))
    (raw : Fin 3 → Index → ℂ) :
    numerator (g K) (kn K) raw-(85459/50000)*∑ l, value (sampleNorm (model K))
      (WithLp.toLp 2 (testRows (g K) (piv K) (kn K) (modelPhase K (xi K)) raw l))≤0 := by
  refine margin_twist (sampleNorm (model K)) (85459/50000) (g K) (piv K) (kn K)
    (modelPhase K (xi K)) (gaugeConst K) (norm_gaugeConst K) (Complex.arg (rot K)) ?_ raw
  intro raw'
  exact margin_of_phases hf K h21 hcap
    (fun v => gaugeConst K v.1*Fejer.character (v.2.val:ℤ) (Complex.arg (rot K))*
      modelPhase K (xi K) v)
    (norm_gaugePhase K) (fun v hv => gauge_known K h01 v hv) raw'

/-! ### The model inequality -/

/-- **Section 10, equation (testmargin) for the Table D models.** For an actual
local configuration with gaps `d,d,E`, `0<E<d`, and all three normalized knot
norms at most `C_0=85459/50000`, every complex raw row has nonpositive margin
in the model selected by the order, at the actual parameter point. -/
theorem drop_margin_nonpos (hf : Differentiable ℂ f) (K : LocalKnots f)
    (h01 : K.gap 0=K.gap 1) (h21 : K.gap 2<K.gap 1) (hcap : K.Capped (85459/50000)) :
    ∀ raw : Fin 3 → Index → ℂ, complexMargin (model K) raw (point K)≤0 := by
  intro raw
  rw [complexMargin_eq]
  rcases le_total 0 (xi K).im with him|him
  · rw [phase_t_of_im_nonneg K him]
    exact xi_margin hf K h01 h21 hcap raw
  · rw [phase_t_of_im_nonpos K him,modelPhase_conj]
    exact margin_conj (sampleNorm (model K)) (85459/50000) (g K) (piv K) (kn K)
      (modelPhase K (xi K)) (fun raw' => xi_margin hf K h01 h21 hcap raw') raw

end
end Erdos513.DropModelMargin
