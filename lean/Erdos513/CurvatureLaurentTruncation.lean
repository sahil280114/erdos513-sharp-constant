/- Finite Laurent truncations and certified tails for the actual pair profiles.
Howe--Huffman--Kohlmeyer--Kruer, Hexagon 2611.00583v1.
Prepared with AI assistance. -/
import Erdos513.CurvatureReflection

namespace Erdos513.CurvatureLaurentTruncation
open CurvatureProfiles CurvatureLaurent CurvatureReflection
noncomputable section

def term (w : Curvatures) (k : ℤ) (z : ℂ) (n : ℕ) : ℂ :=
  negativeProduct w k (n+1)*(z⁻¹)^(n+1)+positiveProduct w k (n+1)*z^(n+2)
def truncation (w : Curvatures) (k : ℤ) (z : ℂ) (N : ℕ) : ℂ :=
  1+z+∑ n∈Finset.range N,term w k z n

theorem term_reflect (w : Curvatures) (k : ℤ) {z : ℂ} (hz : z≠0) (n : ℕ) :
    z*term (reflect w) (-k) z⁻¹ n=term w k z n := by
  rw [term,term,negativeProduct_reflect,positiveProduct_reflect,neg_neg,inv_inv]
  simp only [pow_succ,inv_pow]
  field_simp
  <;> ring

theorem truncation_reflect (w : Curvatures) (k : ℤ) {z : ℂ} (hz : z≠0) (N : ℕ) :
    z*truncation (reflect w) (-k) z⁻¹ N=truncation w k z N := by
  rw [truncation,truncation,mul_add,Finset.mul_sum]
  simp only [term_reflect w k hz]
  field_simp
  <;> ring

theorem truncation_reflect' (w : Curvatures) (k : ℤ) {z : ℂ} (hz : z≠0) (N : ℕ) :
    truncation (reflect w) (-k) z N=z*truncation w k z⁻¹ N := by
  have h := truncation_reflect w k (inv_ne_zero hz) N
  rw [inv_inv] at h
  calc
    _ = z*(z⁻¹*truncation (reflect w) (-k) z N) := by field_simp
    _ = _ := by rw [h]

theorem summable_terms {w : Curvatures} {R : ℝ}
    (hR : 0<R) (hR1 : R<1) (hw : boundedBy w R) (k : ℤ) (z : ℂ) :
    Summable (term w k z) := by
  have hn := (summable_nat_add_iff 1).mpr (summable_negative hR hR1 hw k z⁻¹)
  have hp := ((summable_nat_add_iff 1).mpr (summable_positive hR hR1 hw k z)).mul_left z
  convert hn.add hp using 1
  ext n
  simp only [term,pow_succ]
  ring

theorem laurent_eq_series {w : Curvatures} {R : ℝ}
    (hR : 0<R) (hR1 : R<1) (hw : boundedBy w R) (k : ℤ) (z : ℂ) :
    laurent w k z=1+z+∑' n,term w k z n := by
  have hn := (summable_negative hR hR1 hw k z⁻¹).tsum_eq_zero_add
  have hp := (summable_positive hR hR1 hw k z).tsum_eq_zero_add
  have hns := (summable_nat_add_iff 1).mpr (summable_negative hR hR1 hw k z⁻¹)
  have hps := (summable_nat_add_iff 1).mpr (summable_positive hR hR1 hw k z)
  have he : (fun n => term w k z n)=(fun n =>
      negativeProduct w k (n+1)*(z⁻¹)^(n+1)+z*(positiveProduct w k (n+1)*z^(n+1))) := by
    ext n
    simp only [term,pow_succ]
    ring
  rw [laurent,positive,negative,powerSeries,powerSeries,hn,hp,he,hns.tsum_add (hps.mul_left z),tsum_mul_left]
  simp only [positiveProduct,negativeProduct,Finset.range_zero,Finset.prod_empty,pow_zero,mul_one]
  ring

/-- A general geometric majorant controls the exact remaining Laurent series. -/
theorem norm_scaled_remainder_le {w : Curvatures} {R a b : ℝ}
    (hR : 0<R) (hR1 : R<1) (hw : boundedBy w R) (k : ℤ) (z c : ℂ) (N : ℕ)
    (hb : 0≤b) (hb1 : b<1)
    (hbound : ∀ j,‖c*term w k z (j+N)‖≤a*b^j) :
    ‖c*laurent w k z-c*truncation w k z N‖≤a/(1-b) := by
  have hs := summable_terms hR hR1 hw k z
  have he := hs.sum_add_tsum_nat_add N
  have heq : c*laurent w k z-c*truncation w k z N=
      ∑' j,c*term w k z (j+N) := by
    rw [laurent_eq_series hR hR1 hw k z,truncation,←he,tsum_mul_left]
    ring
  rw [heq]
  have hg := (hasSum_geometric_of_lt_one hb hb1).mul_left a
  have h := tsum_of_norm_bounded hg hbound
  simpa only [div_eq_mul_inv] using h

end
end Erdos513.CurvatureLaurentTruncation
