/- Exact three-parameter interpolation loss for the Section 7 torus mean.
Howe--Huffman--Kohlmeyer--Kruer, Hexagon 2611.00583v1.
Prepared with AI assistance. -/
import Erdos513.MixedArithmeticMean

namespace Erdos513.MixedArithmeticInterpolation
open MixedArithmeticMean SurrogateParameter
open scoped BigOperators
noncomputable section

def point (lo hi s : Fin 3 → ℝ) : Fin 3 → ℝ := fun i => rescale (lo i) (hi i) (s i)

theorem point_affine (lo hi s : Fin 3 → ℝ) (j : Fin 3) :
    point lo hi s=(1-s j) • point lo hi (Function.update s j 0)+
      s j • point lo hi (Function.update s j 1) := by
  funext i
  by_cases h : i=j
  · subst i
    simp [point,rescale,Pi.smul_apply]
    ring
  · simp [point,rescale,Pi.smul_apply,Function.update_of_ne h]
    ring

theorem numerator_defect (lo hi s : Fin 3 → ℝ) (j : Fin 3) :
    (1-s j)*numerator (point lo hi (Function.update s j 0))+
      s j*numerator (point lo hi (Function.update s j 1))-numerator (point lo hi s)=
        (hi j-lo j)^2*s j*(1-s j)/3 := by
  fin_cases j <;> simp [numerator,point,rescale] <;> ring

theorem margin_line_lower (lo hi s : Fin 3 → ℝ) (hs : unitBox s) (j : Fin 3) :
    (1-s j)*margin (point lo hi (Function.update s j 0))+
      s j*margin (point lo hi (Function.update s j 1))-(hi j-lo j)^2/12≤
        margin (point lo hi s) := by
  have hc := value_convex.2 (Set.mem_univ (point lo hi (Function.update s j 0)))
    (Set.mem_univ (point lo hi (Function.update s j 1)))
    (sub_nonneg.mpr (hs j).2) (hs j).1 (by ring : 1-s j+s j=1)
  rw [←point_affine] at hc
  simp only [smul_eq_mul] at hc
  have hn := numerator_defect lo hi s j
  have hsq := mul_nonneg (sq_nonneg (hi j-lo j)) (sq_nonneg (s j-1/2))
  unfold margin
  nlinarith only [hc,hn,hsq]

/-- Side 1/5 cubes lose at most 1/100 from the quadratic numerator. The
circle-mean part is convex, so contributes no interpolation loss. -/
theorem cube_margin_lower (lo hi s : Fin 3 → ℝ) (hs : unitBox s)
    (hwidth : ∀ i,hi i-lo i=1/5) (m : ℝ)
    (hc : ∀ v,isCorner v → m≤margin (point lo hi v)) :
    m-1/100≤margin (point lo hi s) := by
  have h := tensor_lower_bound (fun v => margin (point lo hi v))
    (fun i => (hi i-lo i)^2/12) hc (fun v hv i => margin_line_lower lo hi v hv i) s hs
  norm_num [hwidth,Fin.sum_univ_succ] at h ⊢
  exact h

end
end Erdos513.MixedArithmeticInterpolation
