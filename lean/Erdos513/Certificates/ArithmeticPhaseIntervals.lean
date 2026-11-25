/- Tight rational phase boxes on the source's initial quarter-circle. -/
import Erdos513.ArithmeticRows
import Erdos513.Certificates.ComplexEndpoint

namespace Erdos513.Certificates.ArithmeticPhaseIntervals
open ArithmeticRows EndpointInterval

theorem chi_re_antitone {s t : ℝ} (hs : 0 ≤ s) (hst : s ≤ t) :
    (chi t).re ≤ (chi s).re := by
  have ht : 0 ≤ t := hs.trans hst
  have hh : s^2 ≤ t^2 := (sq_le_sq₀ hs ht).mpr hst
  dsimp [chi]
  rw [div_le_div_iff₀ (by positivity) (by positivity)]
  nlinarith

theorem chi_im_monotone {s t : ℝ} (hs : 0 ≤ s) (hst : s ≤ t) (ht : t ≤ 1) :
    (chi s).im ≤ (chi t).im := by
  have ht0 : 0 ≤ t := hs.trans hst
  have hs1 : s ≤ 1 := hst.trans ht
  have hprod : s*t ≤ 1 := by nlinarith
  have h := mul_nonneg (sub_nonneg.mpr hst) (sub_nonneg.mpr hprod)
  dsimp [chi]
  rw [div_le_div_iff₀ (by positivity) (by positivity)]
  nlinarith

def rationalPhase (E : ℕ) (t : ℚ) : ComplexBox :=
  ComplexBox.rational E ((1-t^2)/(1+t^2)) (2*t/(1+t^2))

theorem rational_phase_encl (E : ℕ) (t : ℚ) : (rationalPhase E t).Encl E (chi (t:ℝ)) := by
  have h := ComplexBox.rational_encl E ((1-t^2)/(1+t^2)) (2*t/(1+t^2))
  push_cast at h
  exact h

def phaseBox (E : ℕ) (tl th : ℚ) : ComplexBox :=
  let lo := rationalPhase E tl
  let hi := rationalPhase E th
  ⟨⟨hi.re.lo,lo.re.hi⟩,⟨lo.im.lo,hi.im.hi⟩⟩

theorem phase_box_encl (E : ℕ) (tl th : ℚ) (hl : 0 ≤ tl) (hh : th ≤ 1)
    {t : ℝ} (ht0 : (tl:ℝ) ≤ t) (ht1 : t ≤ (th:ℝ)) :
    (phaseBox E tl th).Encl E (chi t) := by
  have hlo := rational_phase_encl E tl
  have hhi := rational_phase_encl E th
  have hl' : (0:ℝ) ≤ tl := by exact_mod_cast hl
  have hh' : (th:ℝ) ≤ 1 := by exact_mod_cast hh
  have ht : 0 ≤ t := hl'.trans ht0
  refine ⟨⟨?_,?_⟩,?_,?_⟩
  · exact hhi.1.1.trans (chi_re_antitone ht ht1)
  · exact (chi_re_antitone hl' ht0).trans hlo.1.2
  · exact hlo.2.1.trans (chi_im_monotone hl' ht0 (ht1.trans hh'))
  · exact (chi_im_monotone ht ht1 hh').trans hhi.2.2

end Erdos513.Certificates.ArithmeticPhaseIntervals
