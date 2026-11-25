/- Exact grouped moment algebra for the finite Table K polynomial.
Howe--Huffman--Kohlmeyer--Kruer, Hexagon 2611.00583v1.
Prepared with AI assistance. -/
import Erdos513.ArithmeticPairTail
import Erdos513.ArithmeticGroupedRows

namespace Erdos513.ArithmeticPairPolynomial
open ArithmeticRows ArithmeticGroupedRows ArithmeticPair ArithmeticPairProducts
open ArithmeticPairTail CurvatureProfiles CurvatureProductSectors
open scoped BigOperators
noncomputable section
set_option maxHeartbeats 0

def pointMoment (g : ℕ) (z : ℂ) (h : ℕ) (n : ℤ) : ℂ := if g=h then z^n else 0

def known (M : ℕ → ℤ → ℂ) (x y : ℝ) : ℂ :=
  base M (fun _ => 0)+(x:ℂ)*xCoefficient M+(y:ℂ)*yCoefficient M

def polynomial (w : Curvatures) (k : ℤ) (x t y s : ℝ) (g : ℕ) (z : ℂ) : ℂ :=
  known (pointMoment g z) x y+∑ n∈Finset.range 7,
    (alpha w k (n+1)*factor (pointMoment g z) (fun _ => 0) false x y t (n+1)+
      beta w k (n+1)*factor (pointMoment g z) (fun _ => 0) true y x s (n+1))

theorem average_known (rows : List Row) (x y : ℝ) :
    ArithmeticGroupedRows.average rows (fun g z => known (pointMoment g z) x y)=
      known (moment rows) x y := by
  unfold ArithmeticGroupedRows.average known base xCoefficient yCoefficient
  simp only [Finset.sum_range_succ,Finset.sum_range_zero,leftGroup,rightGroup,depth]
  norm_num
  simp only [pointMoment,averageAt_add,averageAt_const_mul,averageAt_power,
    averageAt_zero,zero_add,add_zero,mul_zero,moment]

theorem average_factor (rows : List Row) (s : Bool) (x y t : ℝ) (n : ℕ) :
    ArithmeticGroupedRows.average rows (fun g z => factor (pointMoment g z) (fun _ => 0) s x y t n)=
      factor (moment rows) (fun _ => 0) s x y t n := by
  cases s <;>
    unfold ArithmeticGroupedRows.average factor near middle far sameGroup mode <;>
    simp only [Bool.not_false,Bool.not_true,Bool.false_eq_true,ite_false,ite_true,
      Finset.sum_range_succ,Finset.sum_range_zero,leftGroup,rightGroup,depth] <;>
    norm_num <;>
    simp only [pointMoment,averageAt_add,averageAt_const_mul,averageAt_power,
      averageAt_zero,zero_add,add_zero,mul_zero,zero_mul,ite_self,sub_zero,moment] <;> ring

theorem average_polynomial (rows : List Row) (w : Curvatures) (k : ℤ) (x t y s : ℝ) :
    ArithmeticGroupedRows.average rows (polynomial w k x t y s)=
      known (moment rows) x y+∑ n∈Finset.range 7,
        (alpha w k (n+1)*factor (moment rows) (fun _ => 0) false x y t (n+1)+
          beta w k (n+1)*factor (moment rows) (fun _ => 0) true y x s (n+1)) := by
  unfold polynomial ArithmeticGroupedRows.average
  rw [averageAt_add,averageAt_finsetSum]
  rw [show averageAt (total rows) rows (fun g z => known (pointMoment g z) x y)=
    known (moment rows) x y from average_known rows x y]
  congr 1
  apply Finset.sum_congr rfl
  intro n hn
  rw [averageAt_add,averageAt_const_mul,averageAt_const_mul]
  rw [show averageAt (total rows) rows (fun g z => factor (pointMoment g z) (fun _ => 0) false x y t (n+1))=
    factor (moment rows) (fun _ => 0) false x y t (n+1) from average_factor rows false x y t (n+1)]
  rw [show averageAt (total rows) rows (fun g z => factor (pointMoment g z) (fun _ => 0) true y x s (n+1))=
    factor (moment rows) (fun _ => 0) true y x s (n+1) from average_factor rows true y x s (n+1)]

def rowScale (y : ℝ) (g : ℕ) : ℂ :=
  if g=0 then 1 else if leftGroup g then (radius:ℂ)^Theta.triangular (depth g)
  else (y:ℂ)*(radius:ℂ)^(Theta.triangular (depth g)+depth g)
def rowArgument (x y : ℝ) (g : ℕ) (z : ℂ) : ℂ :=
  if g=0 then z else if leftGroup g then (x:ℂ)*(radius:ℂ)^depth g*z
  else z/((y:ℂ)*(radius:ℂ)^depth g)

theorem circleTruncation_eq (w : Curvatures) (k : ℤ) (x y : ℝ) (g : ℕ) (z : ℂ) :
    circleTruncation w k x y g z=rowScale y g*
      CurvatureLaurentTruncation.truncation w k (rowArgument x y g z) 7 := by
  unfold circleTruncation rowScale rowArgument
  split
  · simp
  · split <;> rfl

theorem known_point_eq (x y : ℝ) (hy : y≠0) (g : ℕ) (hg : g<9) (z : ℂ) :
    known (pointMoment g z) x y=rowScale y g*(1+rowArgument x y g z) := by
  have hy0 : (y:ℂ)≠0 := by exact_mod_cast hy
  interval_cases g <;>
    norm_num [known,pointMoment,base,xCoefficient,yCoefficient,rowScale,rowArgument,
      depth,leftGroup,rightGroup,Finset.sum_range_succ,Theta.triangular_eq,radius] <;>
    field_simp <;> ring

theorem finite_term (w : Curvatures) (k : ℤ) (x t y s : ℝ)
    (hx : x≠0) (hy : y≠0)
    (hu : w (k-1)=(x:ℂ)*chi t^2) (hv : w k=(y:ℂ)*chi s^2)
    (g n : ℕ) (hg : g<9) (hn : n<7) {z : ℂ} (hz : z≠0) :
    alpha w k (n+1)*factor (pointMoment g z) (fun _ => 0) false x y t (n+1)+
      beta w k (n+1)*factor (pointMoment g z) (fun _ => 0) true y x s (n+1)=
    rowScale y g*CurvatureLaurentTruncation.term w k (rowArgument x y g z) n := by
  have hx0 : (x:ℂ)≠0 := by exact_mod_cast hx
  have hy0 : (y:ℂ)≠0 := by exact_mod_cast hy
  rw [CurvatureLaurentTruncation.term,negative_eq_alpha w k (n+1) (by omega),
    positive_eq_beta w k (n+1) (by omega),hu,hv]
  interval_cases g <;> interval_cases n <;>
    norm_num [factor,near,middle,far,sameGroup,mode,pointMoment,rowScale,rowArgument,
      depth,leftGroup,rightGroup,Finset.sum_range_succ,Theta.triangular_eq,radius,
      zpow_neg,zpow_natCast] <;>
    push_cast <;> field_simp <;> ring

theorem polynomial_eq_truncation (w : Curvatures) (k : ℤ) (x t y s : ℝ)
    (hx : x≠0) (hy : y≠0)
    (hu : w (k-1)=(x:ℂ)*chi t^2) (hv : w k=(y:ℂ)*chi s^2)
    (g : ℕ) (hg : g<9) {z : ℂ} (hz : z≠0) :
    polynomial w k x t y s g z=circleTruncation w k x y g z := by
  rw [circleTruncation_eq,CurvatureLaurentTruncation.truncation,polynomial,
    mul_add,Finset.mul_sum,known_point_eq x y hy g hg z]
  congr 1
  exact Finset.sum_congr rfl (fun n hn => finite_term w k x t y s hx hy hu hv
    g n hg (Finset.mem_range.mp hn) hz)

end
end Erdos513.ArithmeticPairPolynomial
