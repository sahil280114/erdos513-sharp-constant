/- Transfer of the torus margin to the original arithmetic-residue test.
Howe--Huffman--Kohlmeyer--Kruer, Hexagon 2611.00583v1.
Prepared with AI assistance. -/
import Erdos513.MixedArithmeticIntegral
import Erdos513.IncreasingGapReduction

namespace Erdos513.MixedArithmeticComparisonCore
open Complex MixedArithmeticMean MixedArithmeticPolynomial MixedArithmeticIntegral
open scoped Real
noncomputable section

theorem gamma_norm_sq (p : Fin 3 → ℝ) : ‖gamma p‖^2=(p 1)^2+(p 2)^2 := by
  rw [←Complex.normSq_eq_norm_sq]
  simp [gamma,Complex.normSq_apply,pow_two]

theorem order_error {N : ℕ} (hN : 2048≤N) : π/(N:ℝ)≤(63/40960:ℝ) := by
  have hn : (2048:ℝ)≤N := by exact_mod_cast hN
  have hn0 : (0:ℝ)<N := by linarith
  apply (div_le_iff₀ hn0).mpr
  have hp := Real.pi_lt_d2
  norm_num at hp
  linarith

theorem comparison_of_ball_margin
    (hmargin : ∀ p : Fin 3 → ℝ,0≤p 0 → (p 0)^2+(p 1)^2+(p 2)^2≤1 →
      (3/1000:ℝ)≤margin p) : IncreasingGapReduction.ArithmeticTestComparison := by
  intro P D R x y A B C hP hPD _ hsum horder hx hy hball hA hB hC
  let p := testParameter x y A B C
  have hg : ‖gamma p‖=y := by
    rw [show gamma p=phase y A B C from gamma_testParameter x y A B C]
    exact norm_phase y A B C hy hA hB hC
  have hp : (p 0)^2+(p 1)^2+(p 2)^2≤1 := by
    have h := testParameter_ball x y A B C hy hball hA hB hC
    rw [gamma_norm_sq] at h
    simpa only [add_assoc] using h
  have hm := hmargin p hx hp
  have hi := test_integral_upper P D R (by omega) hsum x y A B C hx hy hball hA hB hC
  have hn : numerator p=MixedTest.numerator x y := by
    have hsq : (p 1)^2+(p 2)^2=y^2 := by rw [←gamma_norm_sq,hg]
    unfold numerator MixedTest.numerator
    rw [add_assoc,hsq]
    rfl
  unfold margin at hm
  rw [hn] at hm
  have he := order_error horder
  change Mt51a.l1 (MixedTest.test P D R x y A B C)≤value p+π/((D/Nat.gcd D P:ℕ):ℝ) at hi
  linarith only [hm,hi,he]

end
end Erdos513.MixedArithmeticComparisonCore
