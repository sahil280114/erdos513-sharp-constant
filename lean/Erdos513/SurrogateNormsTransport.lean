/-
Exact complex coefficient transport for Section8 test rows. Unknown columns
cancel at their unit pivot; known anchors acquire their actual unit phase.
The conjugation convention in the dual pairing is checked explicitly.
Prepared with AI assistance.
-/
import Erdos513.SurrogateNormsMeanCertificates

namespace Erdos513.SurrogateTransport

open Complex SurrogateNorms SurrogateCoefficientMean SurrogateParameter
open scoped BigOperators

noncomputable section

variable {κ α : Type*} [Fintype κ] [DecidableEq κ] [Fintype α]

def cancelColumn (g : κ → ℝ) (pivot : κ) (raw : κ → ℂ) (k : κ) : ℂ :=
  if k=pivot then -(∑ j, if j=pivot then 0 else raw j*(g j:ℂ)) else raw k

theorem cancelColumn_sum (g : κ → ℝ) (pivot : κ) (raw : κ → ℂ) (hp : g pivot=1) :
    (∑ k, cancelColumn g pivot raw k*(g k:ℂ))=0 := by
  classical
  have he (k : κ) : cancelColumn g pivot raw k*(g k:ℂ)=
      (if k=pivot then -(∑ j, if j=pivot then 0 else raw j*(g j:ℂ)) else 0)+
        (if k=pivot then 0 else raw k*(g k:ℂ)) := by
    by_cases hk : k=pivot
    · subst k
      simp [cancelColumn,hp]
    · simp [cancelColumn,hk]
  simp_rw [he]
  rw [Finset.sum_add_distrib]
  simp

/-- Cancellation is valid in the conjugated complex pairing, with an
arbitrary unknown coefficient amplitude. -/
theorem cancelColumn_pairing (g : κ → ℝ) (pivot : κ) (raw : κ → ℂ)
    (hp : g pivot=1) (amplitude : ℂ) :
    (∑ k, (starRingEnd ℂ) (cancelColumn g pivot raw k)*(amplitude*(g k:ℂ)))=0 := by
  calc
    _ = amplitude*(starRingEnd ℂ) (∑ k, cancelColumn g pivot raw k*(g k:ℂ)) := by
      rw [map_sum,Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro k _
      simp only [map_mul,conj_ofReal]
      ring
    _ = 0 := by rw [cancelColumn_sum g pivot raw hp]; simp

/-- Multiplying the test weights by the anchor phase gives precisely the
transported real numerator when paired against that known unit anchor. -/
theorem knownColumn_pairing (g : κ → ℝ) (raw : κ → ℂ) (phase : ℂ)
    (hphase : ‖phase‖=1) :
    (∑ k, (starRingEnd ℂ) (phase*raw k)*(phase*(g k:ℂ))).re=∑ k, (raw k).re*g k := by
  have hp : (starRingEnd ℂ) phase*phase=1 := by rw [Complex.conj_mul',hphase]; norm_num
  have he (k : κ) : (starRingEnd ℂ) (phase*raw k)*(phase*(g k:ℂ))=(starRingEnd ℂ) (raw k)*(g k:ℂ) := by
    rw [map_mul]
    calc
      _ = ((starRingEnd ℂ) phase*phase)*((starRingEnd ℂ) (raw k)*(g k:ℂ)) := by ring
      _ = _ := by rw [hp,one_mul]
  simp only [he,Complex.re_sum,mul_re,conj_re,ofReal_re,ofReal_im,mul_zero,sub_zero]

def testColumn (g : κ → ℝ) (pivot : κ) (known : Bool) (phase : ℂ)
    (raw : κ → ℂ) (k : κ) : ℂ :=
  if known then phase*raw k else cancelColumn g pivot raw k

theorem testColumn_pairing (g : κ → ℝ) (pivot : κ) (known : Bool) (phase amplitude : ℂ)
    (raw : κ → ℂ) (hp : g pivot=1) (hphase : ‖phase‖=1)
    (ha : known=true → amplitude=phase) :
    (∑ k, (starRingEnd ℂ) (testColumn g pivot known phase raw k)*(amplitude*(g k:ℂ))).re=
      if known then ∑ k, (raw k).re*g k else 0 := by
  cases hk : known
  · simpa [testColumn,hk] using congrArg Complex.re (cancelColumn_pairing g pivot raw hp amplitude)
  · have he := ha hk
    subst amplitude
    simpa [testColumn,hk] using knownColumn_pairing g raw phase hphase

def testRows (g : α → κ → ℝ) (pivot : α → κ) (known : α → Bool)
    (phase : α → ℂ) (raw : κ → α → ℂ) (k : κ) (a : α) : ℂ :=
  testColumn (g a) (pivot a) (known a) (phase a) (fun j => raw j a) k

def numerator (g : α → κ → ℝ) (known : α → Bool) (raw : κ → α → ℂ) : ℝ :=
  ∑ a, if known a then ∑ k, (raw k a).re*g a k else 0

/-- The exact finite-row pairing equals the specified numerator. No omitted
unknown coefficient or unnoticed anchor conjugation remains. -/
theorem testRows_pairing (g : α → κ → ℝ) (pivot : α → κ) (known : α → Bool)
    (phase amplitude : α → ℂ) (raw : κ → α → ℂ)
    (hp : ∀ a, g a (pivot a)=1) (hphase : ∀ a, ‖phase a‖=1)
    (ha : ∀ a, known a=true → amplitude a=phase a) :
    (∑ k, ∑ a, (starRingEnd ℂ) (testRows g pivot known phase raw k a)*(amplitude a*(g a k:ℂ))).re=
      numerator g known raw := by
  rw [Finset.sum_comm,Complex.re_sum]
  apply Finset.sum_congr rfl
  intro a _
  exact testColumn_pairing (g a) (pivot a) (known a) (phase a) (amplitude a)
    (fun k => raw k a) (hp a) (hphase a) (ha a)

/-- Any proved knotwise dual bound can now be combined with the exact
transport identity. This endpoint still explicitly requires those analytic
dual bounds; it does not assume them as axioms. -/
theorem transported_margin_nonpos (g : α → κ → ℝ) (pivot : α → κ) (known : α → Bool)
    (phase amplitude : α → ℂ) (raw : κ → α → ℂ)
    (hp : ∀ a, g a (pivot a)=1) (hphase : ∀ a, ‖phase a‖=1)
    (ha : ∀ a, known a=true → amplitude a=phase a)
    (means : κ → ℝ) (C : ℝ)
    (hdual : ∀ k,
      (∑ a, (starRingEnd ℂ) (testRows g pivot known phase raw k a)*(amplitude a*(g a k:ℂ))).re ≤ C*means k) :
    numerator g known raw-C*∑ k, means k ≤ 0 := by
  have h := Finset.sum_le_sum (s:=Finset.univ) (fun k _ => hdual k)
  rw [← Complex.re_sum,← Finset.mul_sum,testRows_pairing g pivot known phase amplitude raw hp hphase ha] at h
  linarith

end
end Erdos513.SurrogateTransport
