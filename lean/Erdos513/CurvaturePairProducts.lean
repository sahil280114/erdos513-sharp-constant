/-
The sharp adjacent-pair product majorant used in arithmetic cover A1.
Grouping actual neighboring curvature factors gives floor(n^2/4), retaining
the stronger first-neighbor radius. Section11, Hexagon2611.00583v1.
Prepared with AI assistance.
-/
import Erdos513.CurvatureSymmetric
import Erdos513.CurvatureProfileFourier

namespace Erdos513.CurvaturePairProducts

open CurvatureProfiles CurvatureCoefficientProducts CurvatureReflection
open CurvatureSymmetric CurvatureProfileFourier

noncomputable section

theorem quarter_square_succ_two (n : ℕ) : (n+2)^2/4=n^2/4+n+1 := by
  rw [show (n+2)^2=n^2+4*(n+1) by ring,Nat.add_mul_div_left _ _ (by omega : 0<4)]
  omega

theorem positiveProduct_two (w : Curvatures) (k : ℤ) (n : ℕ) :
    positiveProduct w k (n+2)=
      w k*(w k*w (k+1))^(n+1)*positiveProduct w (k+2) n := by
  rw [show n+2=n+1+1 by omega,positiveProduct_succ,positiveProduct_succ,
    show k+1+1=k+2 by ring]
  simp only [mul_pow,pow_succ]
  ring

theorem norm_positiveProduct_two (w : Curvatures) (k : ℤ) (n : ℕ) :
    ‖positiveProduct w k (n+2)‖=
      ‖w k‖*(‖w k‖*‖w (k+1)‖)^(n+1)*‖positiveProduct w (k+2) n‖ := by
  rw [positiveProduct_two]
  simp [norm_mul,norm_pow]

theorem positive_pair_bound {w : Curvatures} {P : ℝ} (hP : 0 ≤ P)
    (hw : boundedBy w 1) (hp : ∀ k, ‖w k‖*‖w (k+1)‖ ≤ P) (n : ℕ) :
    ∀ k, ‖positiveProduct w k n‖ ≤ P^(n^2/4) := by
  induction n using Nat.twoStepInduction with
  | zero => intro k; simp [positiveProduct]
  | one => intro k; simpa [positiveProduct] using hw k
  | more n ih _ =>
    intro k
    rw [norm_positiveProduct_two]
    calc
      _ ≤ 1*P^(n+1)*P^(n^2/4) := by
        gcongr
        · exact hw k
        · exact hp k
        · exact ih (k+2)
      _ = P^((n+2)^2/4) := by
        rw [one_mul,← pow_add,quarter_square_succ_two]
        congr 1
        omega

theorem positive_pair_bound_first {w : Curvatures} {P ρ : ℝ} (hP : 0 ≤ P)
    (hw : boundedBy w 1) (hp : ∀ k, ‖w k‖*‖w (k+1)‖ ≤ P)
    (k : ℤ) (hρ : ‖w k‖ ≤ ρ) (n : ℕ) (hn : 1 ≤ n) :
    ‖positiveProduct w k n‖ ≤ ρ*P^(n^2/4) := by
  have hρ0 : 0 ≤ ρ := (norm_nonneg _).trans hρ
  cases n with
  | zero => omega
  | succ n =>
    cases n with
    | zero => simpa [positiveProduct] using hρ
    | succ n =>
      rw [show n+1+1=n+2 by omega,norm_positiveProduct_two]
      calc
        _ ≤ ρ*P^(n+1)*P^(n^2/4) := by
          gcongr
          · exact hp k
          · exact positive_pair_bound hP hw hp n (k+2)
        _ = ρ*P^((n+2)^2/4) := by
          rw [mul_assoc,← pow_add,quarter_square_succ_two]
          congr 2
          omega

theorem pair_bound_reflect {w : Curvatures} {P : ℝ}
    (hp : ∀ k, ‖w k‖*‖w (k+1)‖ ≤ P) :
    ∀ k, ‖reflect w k‖*‖reflect w (k+1)‖ ≤ P := by
  intro k
  have h := hp (-k-2)
  simpa only [reflect,show -(k+1)-1=-k-2 by ring,
    show -k-2+1=-k-1 by ring,mul_comm] using h

theorem negative_pair_bound_first {w : Curvatures} {P ρ : ℝ} (hP : 0 ≤ P)
    (hw : boundedBy w 1) (hp : ∀ k, ‖w k‖*‖w (k+1)‖ ≤ P)
    (k : ℤ) (hρ : ‖w (k-1)‖ ≤ ρ) (n : ℕ) (hn : 1 ≤ n) :
    ‖negativeProduct w k n‖ ≤ ρ*P^(n^2/4) := by
  have hh : ‖reflect w (-k)‖ ≤ ρ := by simpa [reflect] using hρ
  have h := positive_pair_bound_first hP (bounded_reflect hw) (pair_bound_reflect hp)
    (-k) hh n hn
  simpa only [positiveProduct_reflect,neg_neg] using h

theorem outwardMean_pair_bound {w : Curvatures} {P ρ : ℝ} (hP : 0 ≤ P)
    (hw : boundedBy w 1) (hp : ∀ k, ‖w k‖*‖w (k+1)‖ ≤ P)
    (k : ℤ) (hleft : ‖w (k-1-1)‖ ≤ ρ) (hright : ‖w k‖ ≤ ρ)
    (n : ℕ) (hn : 1 ≤ n) : ‖outwardMean w k n‖ ≤ ρ*P^(n^2/4) := by
  have hl := negative_pair_bound_first hP hw hp (k-1) hleft n hn
  have hr := positive_pair_bound_first hP hw hp k hright n hn
  rw [outwardMean,norm_div,Complex.norm_ofNat]
  have h := norm_add_le (negativeProduct w (k-1) n) (positiveProduct w k n)
  linarith

theorem adjacent_product_le {w : Curvatures} {R C : ℝ}
    (hR : 0<R) (hR1 : R<1) (hw : boundedBy w R)
    (hcap : ∀ k x, ‖profile w k x‖ ≤ C) (k : ℤ) :
    ‖w k‖*‖w (k+1)‖ ≤ (C^2-2)/2 := by
  have h := adjacent_energy_le hR hR1 hw hcap (k+1)
  simp only [add_sub_cancel_right] at h
  nlinarith [sq_nonneg (‖w k‖-‖w (k+1)‖)]

/-- Every actual outward mean has precisely the first-neighbor and paired
power majorant used by table A1. -/
theorem outwardMean_pair_bound_of_cap {w : Curvatures} {R C x : ℝ}
    (hR : 0<R) (hR1 : R<1) (hw : boundedBy w R)
    (hcap : ∀ k y, ‖profile w k y‖ ≤ C) (k : ℤ) (hx : ‖w (k-1)‖=x)
    (n : ℕ) (hn : 1 ≤ n) :
    ‖outwardMean w k n‖ ≤ Real.sqrt (C^2-2-x^2)*((C^2-2)/2)^(n^2/4) := by
  have hl := adjacent_energy_le hR hR1 hw hcap (k-1)
  have hr := adjacent_energy_le hR hR1 hw hcap k
  rw [hx] at hl hr
  have hT : 0 ≤ C^2-2 := by nlinarith [sq_nonneg ‖w k‖,sq_nonneg x]
  apply outwardMean_pair_bound (div_nonneg hT (by norm_num))
    (fun j => (hw j).trans hR1.le) (adjacent_product_le hR hR1 hw hcap) k _ _ n hn
  · apply Real.le_sqrt_of_sq_le
    linarith
  · apply Real.le_sqrt_of_sq_le
    linarith

theorem quarter_square_tail (j : ℕ) : 9+3*j ≤ (j+6)^2/4 := by
  apply (Nat.le_div_iff_mul_le (by omega : 0<4)).2
  nlinarith

theorem pair_power_tail_le {P : ℝ} (hP : 0 ≤ P) (hP1 : P ≤ 1) (j : ℕ) :
    P^((j+6)^2/4) ≤ P^9*(P^3)^j := by
  rw [← pow_mul,← pow_add]
  exact pow_le_pow_of_le_one hP hP1 (quarter_square_tail j)

end
end Erdos513.CurvaturePairProducts
