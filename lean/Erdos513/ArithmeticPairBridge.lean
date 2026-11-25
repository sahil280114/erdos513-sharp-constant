/- Complete actual-row lower-bound bridge for the adjacent-pair comparison.
Howe--Huffman--Kohlmeyer--Kruer, Hexagon 2611.00583v1.
Prepared with AI assistance. -/
import Erdos513.ArithmeticPairPolynomial
import Erdos513.ArithmeticWindowBridge

namespace Erdos513.ArithmeticPairBridge
open ArithmeticRows ArithmeticPair ArithmeticPairProducts ArithmeticPairRows
open ArithmeticPairPolynomial ArithmeticPairTail CurvatureProfiles
open scoped BigOperators
noncomputable section
set_option maxHeartbeats 0
set_option maxRecDepth 300000

theorem corrected_average_le {w : Curvatures} (hw : boundedBy w (radius:ℝ))
    (hlo : ∀ j,(floor:ℝ)≤‖w j‖)
    (hphase : ∀ j,∃ t : ℝ,t∈Set.Icc (633/1000) (87/125) ∧ w j=(‖w j‖:ℂ)*(chi t)^2)
    (hcap : ∀ k θ, ‖profile w k θ‖≤cap) (k : ℤ)
    {x y t s : ℝ} (hx : 0<x) (hy : 0<y)
    (hu : w (k-1)=(x:ℂ)*chi t^2) (hv : w k=(y:ℂ)*chi s^2)
    (rows : List Row) (hr : Valid rows) :
    ArithmeticRows.average rows (fun r =>
      (star (sample r.direction)*polynomial w k x t y s r.group (sample r.point)).re-
        penalty w k r.group)≤cap+tail := by
  have hux : ‖w (k-1)‖=x := by rw [hu]; simp [norm_mul,norm_pow,abs_of_pos hx]
  have hvy : ‖w k‖=y := by rw [hv]; simp [norm_mul,norm_pow,abs_of_pos hy]
  apply ArithmeticRows.average_le rows hr.1
  intro r hmem
  have he := norm_circle_sub_truncation_le hw k hx hy hux hvy r.group (norm_sample r.point)
  rw [←polynomial_eq_truncation w k x t y s hx.ne' hy.ne' hu hv r.group
    (hr.2 r hmem) (sample_ne_zero r.point)] at he
  have hd := Complex.re_le_norm (star (sample r.direction)*
    (polynomial w k x t y s r.group (sample r.point)-circle w k x y r.group (sample r.point)))
  simp only [norm_mul,norm_star,norm_sample,one_mul] at hd
  rw [norm_sub_rev] at he
  rw [mul_sub,Complex.sub_re] at hd
  have hc := corrected_row_le_cap hw hlo hphase hcap k hx hy hu hv r.group
    (norm_sample r.point) (norm_sample r.direction)
  linarith

theorem corrected_average_eq (rows : List Row) (hr : Valid rows)
    (F : ℕ → ℂ → ℂ) (w : Curvatures) (k : ℤ) :
    ArithmeticRows.average rows (fun r =>
      (star (sample r.direction)*F r.group (sample r.point)).re-penalty w k r.group)=
    (ArithmeticGroupedRows.average rows F).re-
      ∑ g∈Finset.range 9,mass rows g*penalty w k g := by
  rw [ArithmeticWindowBridge.average_sub,ArithmeticWindowBridge.average_grouped rows 9 _ hr.2,
    ←ArithmeticGroupedRows.average_re]

theorem corrected_polynomial_average_eq (rows : List Row) (w : Curvatures)
    (k : ℤ) (x t y s : ℝ) :
    (ArithmeticGroupedRows.average rows (polynomial w k x t y s)).re-
      (∑ g∈Finset.range 9,mass rows g*penalty w k g)=
    (base (moment rows) (mass rows)+(x:ℂ)*xCoefficient (moment rows)+
      (y:ℂ)*yCoefficient (moment rows)+factor (moment rows) (mass rows) false x y t 1+
      factor (moment rows) (mass rows) true y x s 1).re+
      ∑ i∈Finset.range 6,
        ((alpha w k (i+2)*factor (moment rows) (mass rows) false x y t (i+2)).re+
          (beta w k (i+2)*factor (moment rows) (mass rows) true y x s (i+2)).re) := by
  have hbase : base (moment rows) (mass rows)=base (moment rows) (fun _ => 0)+
      (cap*(mass rows 4+mass rows 8):ℝ) := by
    simp only [base,zero_add,mul_zero,Complex.ofReal_zero,add_zero]
  have hfactor (b : Bool) (a c v : ℝ) (n : ℕ) :
      factor (moment rows) (mass rows) b a c v n=
        factor (moment rows) (fun _ => 0) b a c v n-
          if n=2 then (cap*mass rows (if b then 8 else 4):ℂ)*ArithmeticWindow.direction window 2 else 0 := by
    by_cases hn : n=2 <;> simp [factor,hn]
  rw [average_polynomial]
  simp only [known,hbase,hfactor,penalty,Finset.sum_range_succ,Finset.sum_range_zero]
  norm_num
  simp only [alpha_one,beta_one,one_mul,Complex.add_re,Complex.sub_re,Complex.mul_re,
    Complex.mul_im,Complex.ofReal_re,Complex.ofReal_im,Complex.one_re,Complex.one_im]
  ring

/-- Every positive K row is bounded by the cap of the actual infinite model.
No numerical table premise occurs in this analytic theorem. -/
theorem rowLower_le_cap {w : Curvatures} (hw : boundedBy w (radius:ℝ))
    (hlo : ∀ j,(floor:ℝ)≤‖w j‖)
    (hphase : ∀ j,∃ t : ℝ,t∈Set.Icc (633/1000) (87/125) ∧ w j=(‖w j‖:ℂ)*(chi t)^2)
    (hcap : ∀ k θ, ‖profile w k θ‖≤cap) (k : ℤ)
    {x y t s : ℝ} (hx : 0<x) (hy : 0<y)
    (hu : w (k-1)=(x:ℂ)*chi t^2) (hv : w k=(y:ℂ)*chi s^2)
    (rows : List Row) (hr : Valid rows) : rowLower rows x t y s≤cap := by
  have h := corrected_average_le hw hlo hphase hcap k hx hy hu hv rows hr
  rw [corrected_average_eq rows hr,corrected_polynomial_average_eq] at h
  have hl := Finset.sum_le_sum (s:=Finset.range 6) (fun i _ => add_le_add
    (real_pair_lower hw hlo hphase k (moment rows) (mass rows) false x y t (i+2) (by omega))
    (real_pair_lower hw hlo hphase k (moment rows) (mass rows) true y x s (i+2) (by omega)))
  simp only [Bool.false_eq_true,ite_false,ite_true,←neg_add,Finset.sum_neg_distrib] at hl
  unfold rowLower lower
  linarith

end
end Erdos513.ArithmeticPairBridge
