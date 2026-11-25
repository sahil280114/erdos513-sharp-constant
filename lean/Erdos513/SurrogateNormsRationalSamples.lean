/-
Executable exact-rational sample certificates for the graph, AP, and extra
two-component surrogates. Acceptance is a finite set of rational comparisons;
soundness proves the bound on the actual real norm, including the zero sample.
Prepared with AI assistance.
-/
import Erdos513.SurrogateNormsSampleBounds

namespace Erdos513.SurrogateSamples

open SurrogateNorms
open scoped BigOperators

set_option maxHeartbeats 400000

abbrev QPoint := ℚ × ℚ

def pointValue (z : QPoint) : ℂ := ⟨z.1,z.2⟩
def pointEnergy (z : QPoint) : ℚ := z.1^2+z.2^2

theorem pointEnergy_cast (z : QPoint) : (pointEnergy z:ℝ)=‖pointValue z‖^2 := by
  rw [← Complex.normSq_eq_norm_sq]
  simp [pointEnergy,pointValue,Complex.normSq_apply,pow_two]

variable {ι : Type*} [Fintype ι]

def totalEnergy (z : ι → QPoint) : ℚ := ∑ i, pointEnergy (z i)
def graphQuartic (A : ι → ι → ℚ) (z : ι → QPoint) : ℚ :=
  (∑ i, ∑ j, A i j*pointEnergy (z i)*pointEnergy (z j))/2

theorem totalEnergy_cast (z : ι → QPoint) :
    (totalEnergy z:ℝ)=∑ i, ‖pointValue (z i)‖^2 := by
  simp only [totalEnergy,Rat.cast_sum,pointEnergy_cast]

theorem graphQuartic_cast (A : ι → ι → ℚ) (z : ι → QPoint) :
    (graphQuartic A z:ℝ)=quartic (fun i j => (A i j:ℝ)) (fun i => ‖pointValue (z i)‖) := by
  simp only [graphQuartic,quartic,Rat.cast_div,Rat.cast_sum,Rat.cast_mul,
    Rat.cast_ofNat,pointEnergy_cast]

theorem pointValues_zero_of_energy_zero (z : ι → QPoint) (hz : totalEnergy z=0) :
    (fun i => pointValue (z i))=0 := by
  have h : energy (fun i => ‖pointValue (z i)‖)=0 := by
    rw [energy,← totalEnergy_cast,hz,Rat.cast_zero]
  have hnorm := (energy_eq_zero_iff _).mp h
  funext i
  exact norm_eq_zero.mp (congrFun hnorm i)

/-- Root R, correction L, and requested upper bound B are rational witnesses.
The zero-energy branch is explicit, so no division-by-zero convention can
create a false acceptance. -/
def graphCheck (A : ι → ι → ℚ) (eta : ℚ) (z : ι → QPoint) (R L B : ℚ) : Bool :=
  decide ((totalEnergy z=0 ∧ 0 ≤ B) ∨
    (0<totalEnergy z ∧ 0 ≤ R ∧ totalEnergy z ≤ R^2 ∧ L ≤ 1 ∧
      L*(totalEnergy z)^2 ≤ eta*graphQuartic A z ∧ R*(1-L) ≤ B))

theorem graphCheck_sound (A : ι → ι → ℚ) (eta : ℚ) (z : ι → QPoint)
    (R L B : ℚ) (h : graphCheck A eta z R L B=true) :
    complexSurrogate (fun i j => (A i j:ℝ)) (eta:ℝ) (fun i => pointValue (z i)) ≤ (B:ℝ) := by
  simp only [graphCheck,decide_eq_true_eq] at h
  rcases h with ⟨hz,hB⟩ | ⟨hS,hR,hroot,hL,hcorrection,hB⟩
  · rw [pointValues_zero_of_energy_zero z hz]
    simp only [complexSurrogate,surrogate,energy,quartic,Pi.zero_apply,norm_zero,
      zero_pow (by decide : 2≠0),mul_zero,Finset.sum_const_zero,zero_div,
      Real.sqrt_zero,zero_pow (by decide : 3≠0),sub_zero]
    exact_mod_cast hB
  · have hs : (0:ℝ)<∑ i, ‖pointValue (z i)‖^2 := by
      rw [← totalEnergy_cast]; exact_mod_cast hS
    have hr : (0:ℝ) ≤ (R:ℝ) := by exact_mod_cast hR
    have hroot' : (∑ i, ‖pointValue (z i)‖^2) ≤ (R:ℝ)^2 := by
      rw [← totalEnergy_cast]; exact_mod_cast hroot
    have hl : (L:ℝ) ≤ 1 := by exact_mod_cast hL
    have hc : (L:ℝ)*(∑ i, ‖pointValue (z i)‖^2)^2 ≤
        (eta:ℝ)*quartic (fun i j => (A i j:ℝ)) (fun i => ‖pointValue (z i)‖) := by
      rw [← totalEnergy_cast,← graphQuartic_cast]; exact_mod_cast hcorrection
    exact (graph_sample_le _ _ _ hs hr hroot' hl hc).trans (by exact_mod_cast hB)

def extraCheck (z : Fin 2 → QPoint) (R L B : ℚ) : Bool :=
  let S := pointEnergy (z 0)+pointEnergy (z 1)
  let P := pointEnergy (z 0)*pointEnergy (z 1)
  decide ((S=0 ∧ 0 ≤ B) ∨
    (0<S ∧ 0 ≤ R ∧ S ≤ R^2 ∧ L ≤ 1 ∧
      L*S^4 ≤ (1/4:ℚ)*P*S^2+(15/64:ℚ)*P^2 ∧ R*(1-L) ≤ B))

theorem extraCheck_sound (z : Fin 2 → QPoint) (R L B : ℚ)
    (h : extraCheck z R L B=true) : complexExtra (fun i => pointValue (z i)) ≤ (B:ℝ) := by
  simp only [extraCheck,decide_eq_true_eq] at h
  rcases h with ⟨hz,hB⟩ | ⟨hS,hR,hroot,hL,hcorrection,hB⟩
  · have he : totalEnergy z=0 := by simpa [totalEnergy,Fin.sum_univ_two] using hz
    rw [pointValues_zero_of_energy_zero z he]
    rw [(complexExtra_eq_zero_iff (0 : Fin 2 → ℂ)).mpr rfl]
    exact_mod_cast hB
  · have hs : (0:ℝ)<‖pointValue (z 0)‖^2+‖pointValue (z 1)‖^2 := by
      rw [← pointEnergy_cast,← pointEnergy_cast]; exact_mod_cast hS
    have hr : (0:ℝ) ≤ (R:ℝ) := by exact_mod_cast hR
    have hroot' : ‖pointValue (z 0)‖^2+‖pointValue (z 1)‖^2 ≤ (R:ℝ)^2 := by
      rw [← pointEnergy_cast,← pointEnergy_cast]; exact_mod_cast hroot
    have hl : (L:ℝ) ≤ 1 := by exact_mod_cast hL
    have hc : (L:ℝ)*(‖pointValue (z 0)‖^2+‖pointValue (z 1)‖^2)^4 ≤
      (1/4:ℝ)*(‖pointValue (z 0)‖^2*‖pointValue (z 1)‖^2)*
        (‖pointValue (z 0)‖^2+‖pointValue (z 1)‖^2)^2+
          (15/64:ℝ)*(‖pointValue (z 0)‖^2*‖pointValue (z 1)‖^2)^2 := by
      rw [← pointEnergy_cast,← pointEnergy_cast]
      have hc := (Rat.cast_le (K:=ℝ)).mpr hcorrection
      norm_num only [Rat.cast_add,Rat.cast_mul,Rat.cast_pow,Rat.cast_div,Rat.cast_ofNat] at hc
      exact hc
    exact (extra_sample_le (fun i => pointValue (z i)) (R:=(R:ℝ)) (L:=(L:ℝ)) hs hr hroot' hl hc).trans (by exact_mod_cast hB)

def apCheck (z : Fin 3 → QPoint) (R L U B : ℚ) : Bool :=
  let X := pointEnergy (z 0)
  let Y := pointEnergy (z 1)
  let Z := pointEnergy (z 2)
  let S := X+Y+Z
  decide ((S=0 ∧ 0 ≤ B) ∨
    (0<S ∧ 0 ≤ R ∧ S ≤ R^2 ∧ L ≤ 1 ∧ 0 ≤ U ∧ Y*Z ≤ U^2 ∧
      L*S^2 ≤ Y*Z/4+X*max 0 (Y+Z-2*U)/16 ∧ R*(1-L) ≤ B))

theorem apCheck_sound (z : Fin 3 → QPoint) (R L U B : ℚ)
    (h : apCheck z R L U B=true) : complexAP (fun i => pointValue (z i)) ≤ (B:ℝ) := by
  simp only [apCheck,decide_eq_true_eq] at h
  rcases h with ⟨hz,hB⟩ | ⟨hS,hR,hroot,hL,hU,hUroot,hcorrection,hB⟩
  · have he : totalEnergy z=0 := by
      simpa [totalEnergy,Fin.sum_univ_succ,add_assoc] using hz
    rw [pointValues_zero_of_energy_zero z he]
    rw [(complexAP_eq_zero_iff (0 : Fin 3 → ℂ)).mpr rfl]
    exact_mod_cast hB
  · have hs : (0:ℝ)<‖pointValue (z 0)‖^2+‖pointValue (z 1)‖^2+‖pointValue (z 2)‖^2 := by
      rw [← pointEnergy_cast,← pointEnergy_cast,← pointEnergy_cast]; exact_mod_cast hS
    have hr : (0:ℝ) ≤ (R:ℝ) := by exact_mod_cast hR
    have hroot' : ‖pointValue (z 0)‖^2+‖pointValue (z 1)‖^2+‖pointValue (z 2)‖^2 ≤ (R:ℝ)^2 := by
      rw [← pointEnergy_cast,← pointEnergy_cast,← pointEnergy_cast]; exact_mod_cast hroot
    have hl : (L:ℝ) ≤ 1 := by exact_mod_cast hL
    have hu : (0:ℝ) ≤ (U:ℝ) := by exact_mod_cast hU
    have hur : ‖pointValue (z 1)‖^2*‖pointValue (z 2)‖^2 ≤ (U:ℝ)^2 := by
      rw [← pointEnergy_cast,← pointEnergy_cast]; exact_mod_cast hUroot
    have hc : (L:ℝ)*(‖pointValue (z 0)‖^2+‖pointValue (z 1)‖^2+‖pointValue (z 2)‖^2)^2 ≤
      ‖pointValue (z 1)‖^2*‖pointValue (z 2)‖^2/4+
        ‖pointValue (z 0)‖^2*max 0 (‖pointValue (z 1)‖^2+‖pointValue (z 2)‖^2-2*(U:ℝ))/16 := by
      rw [← pointEnergy_cast,← pointEnergy_cast,← pointEnergy_cast]; exact_mod_cast hcorrection
    exact (ap_sample_le (fun i => pointValue (z i)) (R:=(R:ℝ)) (L:=(L:ℝ)) (U:=(U:ℝ)) hs hr hroot' hl hu hur hc).trans (by exact_mod_cast hB)

end Erdos513.SurrogateSamples
