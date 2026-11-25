import Erdos513.Certificates.IntervalDAG

/-! Checking that a rational interval lies inside a dyadic enclosure.  This
connects exact rational cover geometry to the interval program's inputs. -/

namespace Erdos513.Certificates.IntervalKernel

def RE.ratRangeCheck (E : ℕ) (a : RE) (lo hi : ℚ) : Bool :=
  decide ((a.lower : ℚ) ≤ (2 : ℚ)^E * lo ∧ (2 : ℚ)^E * hi ≤ (a.upper : ℚ))

theorem RE.ratRangeCheck_sound (E : ℕ) (a : RE) (lo hi : ℚ)
    (hc : a.ratRangeCheck E lo hi = true) (x : ℝ)
    (hlo : (lo : ℝ) ≤ x) (hhi : x ≤ (hi : ℝ)) : a.Encl E x := by
  simp only [RE.ratRangeCheck, decide_eq_true_eq] at hc
  have hl : (a.lower : ℝ) ≤ (2 : ℝ)^E * (lo : ℝ) := by exact_mod_cast hc.1
  have hu : (2 : ℝ)^E * (hi : ℝ) ≤ (a.upper : ℝ) := by exact_mod_cast hc.2
  rw [RE.encl_iff_scaled]
  have hs : (0 : ℝ) ≤ 2^E := by positivity
  exact ⟨hl.trans (mul_le_mul_of_nonneg_left hlo hs),
    (mul_le_mul_of_nonneg_left hhi hs).trans hu⟩

end Erdos513.Certificates.IntervalKernel
