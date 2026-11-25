/- Exact full-domain coverage for the ten coupled-matrix slabs. -/
import Erdos513.Certificates.PlateauMatrixDomain

namespace Erdos513.Certificates.PlateauMatrixChecker
open EndpointInterval CompactBoxChecker

def cLower : ℚ := (-20000*1214100+343889*19241)/(19241*1214100)
def cUpper : ℚ := -343889/1214100

structure Domain (p : Parameters) : Prop where
  x_lower : 41/100 ≤ p 0
  x_upper : p 0 ≤ 91/100
  beta_lower : 41/100 ≤ p 1
  beta_upper : p 1 ≤ 97/100
  a_bound : |p 2| ≤ 1
  c_lower : (cLower:ℝ) ≤ p 3
  c_upper : p 3 ≤ (cUpper:ℝ)
  e_bound : |p 4| ≤ 1
  g_bound : |p 5| ≤ 1

theorem rat_bounds_encl (E : ℕ) (a b c d : ℤ) (hb : 0<b) (hd : 0<d)
    {x : ℝ} (hx0 : (a:ℝ)/b ≤ x) (hx1 : x ≤ (c:ℝ)/d) :
    (⟨(Interval.rat E a b).lo,(Interval.rat E c d).hi⟩:Interval).Encl E x :=
  ⟨(Interval.rat_encl E a b hb).1.trans hx0,hx1.trans (Interval.rat_encl E c d hd).2⟩

theorem initial_encl (j : ℕ) (p : Parameters) (hp : Domain p)
    (hx0 : ((41:ℝ)+5*j)/100 ≤ p 0) (hx1 : p 0 ≤ ((46:ℝ)+5*j)/100) :
    Within exponent (initial j) p := by
  intro i
  fin_cases i
  · apply rat_bounds_encl exponent (41+5*(j:ℤ)) 100 (46+5*(j:ℤ)) 100 (by norm_num) (by norm_num)
    · simpa using hx0
    · simpa using hx1
  · exact rat_bounds_encl exponent 41 100 97 100 (by norm_num) (by norm_num)
      (by simpa using hp.beta_lower) (by simpa using hp.beta_upper)
  · exact unit_encl hp.a_bound
  · apply rat_bounds_encl exponent (-20000*1214100+343889*19241) (19241*1214100)
      (-343889) 1214100 (by norm_num) (by norm_num)
    · have h := hp.c_lower
      norm_num [cLower] at h ⊢
      exact h
    · simpa [cUpper] using hp.c_upper
  · exact unit_encl hp.e_bound
  · exact unit_encl hp.g_bound

theorem real_slabs_cover {x : ℝ} (hx0 : 41/100 ≤ x) (hx1 : x ≤ 91/100) :
    ∃ j : Fin 10, ((41:ℝ)+5*(j.val:ℝ))/100 ≤ x ∧ x ≤ ((46:ℝ)+5*(j.val:ℝ))/100 := by
  by_cases h0 : x ≤ 46/100
  · refine ⟨0,?_,?_⟩ <;> norm_num <;> linarith
  by_cases h1 : x ≤ 51/100
  · refine ⟨1,?_,?_⟩ <;> norm_num <;> linarith
  by_cases h2 : x ≤ 56/100
  · refine ⟨2,?_,?_⟩ <;> norm_num <;> linarith
  by_cases h3 : x ≤ 61/100
  · refine ⟨3,?_,?_⟩ <;> norm_num <;> linarith
  by_cases h4 : x ≤ 66/100
  · refine ⟨4,?_,?_⟩ <;> norm_num <;> linarith
  by_cases h5 : x ≤ 71/100
  · refine ⟨5,?_,?_⟩ <;> norm_num <;> linarith
  by_cases h6 : x ≤ 76/100
  · refine ⟨6,?_,?_⟩ <;> norm_num <;> linarith
  by_cases h7 : x ≤ 81/100
  · refine ⟨7,?_,?_⟩ <;> norm_num <;> linarith
  by_cases h8 : x ≤ 86/100
  · refine ⟨8,?_,?_⟩ <;> norm_num <;> linarith
  refine ⟨9,?_,?_⟩ <;> norm_num <;> linarith

theorem domain_cover (p : Parameters) (hp : Domain p) :
    ∃ j : Fin 10, Within exponent (initial j.val) p := by
  obtain ⟨j,h0,h1⟩ := real_slabs_cover hp.x_lower hp.x_upper
  exact ⟨j,initial_encl j p hp h0 h1⟩

end Erdos513.Certificates.PlateauMatrixChecker
