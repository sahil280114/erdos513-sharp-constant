/- Exact interval evaluation of the actual angular-row moments. -/
import Erdos513.ArithmeticRows
import Erdos513.Certificates.ComplexEndpoint

namespace Erdos513.Certificates.ArithmeticRowsIntervals
open EndpointInterval ArithmeticRows

def sampleBox (E : ℕ) : Option ℤ → ComplexBox
  | none => ComplexBox.ofInt E (-1)
  | some v => ⟨Interval.rat E (262144^2-v^2) (262144^2+v^2),
      Interval.rat E (2*v*262144) (262144^2+v^2)⟩

theorem sample_box_encl (E : ℕ) (v : Option ℤ) : (sampleBox E v).Encl E (sample v) := by
  cases v with
  | none => simpa [sampleBox,sample] using ComplexBox.ofInt_encl E (-1)
  | some v =>
    have hd : (0:ℤ)<262144^2+v^2 := by nlinarith [sq_nonneg v]
    have hD : (262144^2+(v:ℝ)^2)≠0 := ne_of_gt (by positivity)
    have hr := Interval.rat_encl E (262144^2-v^2) (262144^2+v^2) hd
    have hi := Interval.rat_encl E (2*v*262144) (262144^2+v^2) hd
    constructor
    · convert hr using 1 <;> first
      | rfl
      | (simp only [sample,chi]; push_cast; field_simp [hD]; ring)
    · convert hi using 1 <;> first
      | rfl
      | (simp only [sample,chi]; push_cast; field_simp [hD]; ring)

def momentBoxAt (E d g : ℕ) (n : ℤ) : List Row → ComplexBox
  | [] => ComplexBox.ofInt E 0
  | r::rows =>
    let tail := momentBoxAt E d g n rows
    if r.group=g then
      let h := ((sampleBox E r.direction).conj).mul E ((sampleBox E r.point).unitZpow E n)
      (ComplexBox.smul E (Interval.rat E r.weight d) h).add tail
    else tail

def momentBox (E : ℕ) (rows : List Row) (g : ℕ) (n : ℤ) : ComplexBox :=
  momentBoxAt E (total rows) g n rows

theorem moment_box_at_encl (E d g : ℕ) (n : ℤ) (rows : List Row) (hd : 0<d) :
    (momentBoxAt E d g n rows).Encl E (momentAt d g n rows) := by
  induction rows with
  | nil => simpa [momentBoxAt,momentAt] using ComplexBox.ofInt_encl E 0
  | cons r rows ih =>
    have h := ComplexBox.mul_encl (ComplexBox.conj_encl (sample_box_encl E r.direction))
      (ComplexBox.unitZpow_encl (sample_box_encl E r.point) (norm_sample _) n)
    have hw := Interval.rat_encl E r.weight d (by exact_mod_cast hd)
    have hw' : (Interval.rat E r.weight d).Encl E (normalizedWeight d r) := by
      simpa [normalizedWeight] using hw
    have hh := ComplexBox.smul_encl hw' h
    by_cases hg : r.group=g
    · simpa [momentBoxAt,momentAt,hg,mul_assoc] using ComplexBox.add_encl hh ih
    · simpa [momentBoxAt,momentAt,hg] using ih

theorem moment_box_encl (E : ℕ) (rows : List Row) (g : ℕ) (n : ℤ) (h : 0<total rows) :
    (momentBox E rows g n).Encl E (moment rows g n) :=
  moment_box_at_encl E (total rows) g n rows h

end Erdos513.Certificates.ArithmeticRowsIntervals
