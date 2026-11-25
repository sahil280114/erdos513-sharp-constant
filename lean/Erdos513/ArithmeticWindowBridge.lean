/- Complete actual-row bridge for the deeper arithmetic windows.
Section 11, Howe--Huffman--Kohlmeyer--Kruer, Hexagon 2611.00583v1.
Prepared with AI assistance. -/
import Erdos513.ArithmeticWindowAnalytic

namespace Erdos513.ArithmeticWindowBridge
open ArithmeticRows ArithmeticWindow ArithmeticWindow.Window ArithmeticWindowRows
open ArithmeticWindowAnalytic CurvatureProfiles CurvatureProductSectors
open scoped BigOperators
noncomputable section

theorem average_sub (rows : List Row) (f g : Row → ℝ) :
    ArithmeticRows.average rows (fun r => f r-g r)=
      ArithmeticRows.average rows f-ArithmeticRows.average rows g := by
  unfold ArithmeticRows.average
  generalize total rows=d
  induction rows with
  | nil => simp
  | cons r rows ih =>
    simp only [List.map_cons,List.sum_cons] at ih ⊢
    rw [ih]
    ring

theorem average_grouped (rows : List Row) (G : ℕ) (f : ℕ → ℝ)
    (hr : ∀ r∈rows,r.group<G) :
    ArithmeticRows.average rows (fun r => f r.group)=
      ∑ g∈Finset.range G,mass rows g*f g := by
  have haux (d : ℕ) (rs : List Row) (hrs : ∀ r∈rs,r.group<G) :
      (rs.map fun r => normalizedWeight d r*f r.group).sum=
        ∑ g∈Finset.range G,(rs.map fun r => if r.group=g then normalizedWeight d r else 0).sum*f g := by
    induction rs with
    | nil => simp
    | cons r rs ih =>
      have hrest : ∀ s∈rs,s.group<G := fun s hs => hrs s (by simp [hs])
      have hrg := hrs r (by simp)
      simp only [List.map_cons,List.sum_cons,add_mul,Finset.sum_add_distrib]
      rw [ih hrest]
      congr 1
      symm
      rw [Finset.sum_eq_single r.group]
      · simp
      · intro j hj hne
        simp [Ne.symm hne]
      · intro hnot
        exact (hnot (Finset.mem_range.mpr hrg)).elim
  exact haux (total rows) rows hr

theorem corrected_average_eq (p : Window) (rows : List Row) (hr : Valid p rows)
    (F : ℕ → ℂ → ℂ) (w : Curvatures) (k : ℤ) :
    ArithmeticRows.average rows (fun r =>
      (star (sample r.direction)*F r.group (sample r.point)).re-penalty p w k r.group)=
    (ArithmeticGroupedRows.average rows F).re-
      ∑ g∈Finset.range p.groups,mass rows g*penalty p w k g := by
  rw [average_sub,average_grouped rows p.groups _ hr.2,←ArithmeticGroupedRows.average_re]

theorem corrected_polynomial_average_eq (p : Window) (hp : Geometry p)
    (rows : List Row) (w : Curvatures) (k : ℤ) (x t : ℝ) :
    (ArithmeticGroupedRows.average rows
      (polynomial p (actualCoefficients p w k (chi t)) x)).re-
      (∑ g∈Finset.range p.groups,mass rows g*penalty p w k g)=
    (mean p (moment rows)+chi t*factor p (moment rows) x 1).re+
      cap*correctionTotal p (mass rows)+
      ∑ i∈Finset.range (p.length-1),
        (normalizedOutward w k (p.radius:ℝ) (i+1)*
          correctedFactor p (moment rows) (mass rows) x t (i+2)).re := by
  rw [average_polynomial_split]
  rcases hp.depth_cases with hK|hK <;>
    simp only [groups,length,hK,penalty,corrected,groupDepth,correctedFactor,
      correctionMass,correctionTotal,Finset.sum_range_succ,Finset.sum_range_zero]
  all_goals
    norm_num
    simp only [actualCoefficients,Complex.add_re,Complex.sub_re,Complex.mul_re,Complex.mul_im]
    ring

/-- Every proposed numerical row is bounded by the actual original-profile cap.
The geometry premise is proved separately for each exact rational window. -/
theorem rowLower_le_cap {p : Window} (hp : Geometry p) {w : Curvatures}
    (hw : boundedBy w (p.radius:ℝ)) (hlo : ∀ j,(p.floor:ℝ)≤‖w j‖)
    (hphase : ∀ j,∃ t : ℝ,t∈Set.Icc (p.phaseLower:ℝ) (p.phaseUpper:ℝ) ∧
      w j=(‖w j‖:ℂ)*(chi t)^2)
    (hcap : ∀ j θ, ‖profile w j θ‖≤cap) (k : ℤ)
    {x t : ℝ} (hx : x∈Set.Icc 0 (p.radius:ℝ))
    (hu : w (k-1)=(x:ℂ)*(chi t)^2) (rows : List Row) (hr : Valid p rows) :
    rowLower p rows x t≤cap := by
  have h := corrected_average_le hp hw hlo hphase hcap k hx hu rows hr
  rw [corrected_average_eq p rows hr,corrected_polynomial_average_eq p hp] at h
  have hl := Finset.sum_le_sum (fun i (_ : i∈Finset.range (p.length-1)) =>
    real_pair_lower hp hw hlo hphase k (moment rows) (mass rows) x t (i+2) (by omega))
  simp only [show ∀ i : ℕ,i+2-1=i+1 from fun i => by omega,Finset.sum_neg_distrib] at hl
  unfold rowLower lower
  linarith

end
end Erdos513.ArithmeticWindowBridge
