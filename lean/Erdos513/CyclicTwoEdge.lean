/-
The two-edge cyclic estimate of Section 8.1 (loss `A(B+C)/5`), proved for the
actual characters of `ZMod N`: `CyclicPeakEstimates.TwoEdgeEstimate` without
hypotheses. The character of `r2-r1` has order two or three; conditionally on
it the character of `r1-r0` runs over a rotated polygon of order at least four.
Original mathematics: Will Howe, Grant Huffman, Jensen Kohlmeyer, Liam Kruer,
Hexagon 2611.00583v1, Section 8.1. Reused Lean foundations: Tejasvi Singh
Tomar (Apache-2.0). New formalization prepared with AI assistance.
-/
import Erdos513.CyclicPeakEstimates
import Erdos513.CyclicTwoBounds
import Erdos513.CyclicTwoEdgeOrderTwo
import Erdos513.CyclicTwoEdgeOrderThree
import Erdos513.CyclicTwoEdgeShift

namespace Erdos513.CyclicTwoEdge

open Complex

variable {N : ℕ} [NeZero N]

/-- Normalised bound for the translated test `p+(q+t*δ_j)*χ_j`. -/
theorem normalized_bound (u w : ZMod N) (o : ℕ) (ho : o = 2 ∨ o = 3)
    (how : addOrderOf w = o) (hou : 4 ≤ addOrderOf (o • u)) (p q t : ℂ)
    (hS : normSq p+normSq q+normSq t = 1) :
    (∑ j : ZMod N, (N:ℝ)⁻¹*‖p+(q+t*ZMod.stdAddChar (w*j))*ZMod.stdAddChar (u*j)‖) ≤
      1-(1/5:ℝ)*(normSq p*normSq q+normSq p*normSq t) := by
  have how0 : o • w = 0 := by rw [← how]; exact addOrderOf_nsmul_eq_zero w
  rcases ho with rfl | rfl
  · -- order two
    have hδ2 (j : ZMod N) : (ZMod.stdAddChar (w*j))^2 = 1 :=
      CyclicTwoEdgeShift.stdAddChar_pow_of_nsmul_eq_zero w 2 how0 j
    have hpm (j : ZMod N) : ZMod.stdAddChar (w*j) = 1 ∨ ZMod.stdAddChar (w*j) = -1 := by
      have h : (ZMod.stdAddChar (w*j)-1)*(ZMod.stdAddChar (w*j)+1) = 0 := by
        linear_combination hδ2 j
      rcases mul_eq_zero.mp h with h | h
      · exact Or.inl (sub_eq_zero.mp h)
      · exact Or.inr (eq_neg_of_add_eq_zero_left h)
    have hcast (j : ZMod N) :
        ZMod.stdAddChar (w*j) = (((ZMod.stdAddChar (w*j)).re:ℝ):ℂ) := by
      rcases hpm j with h | h <;> rw [h] <;> simp
    have hs2 (j : ZMod N) : ((ZMod.stdAddChar (w*j)).re)^2 = 1 := by
      rcases hpm j with h | h <;> rw [h] <;> norm_num
    have hs0 : ∑ j : ZMod N, (N:ℝ)⁻¹*(ZMod.stdAddChar (w*j)).re = 0 := by
      have h := CyclicTwoBounds.uniform_moments_below_order w 1 (by omega) 1 le_rfl le_rfl
      have h' := congrArg Complex.re h
      rw [Complex.re_sum, Complex.zero_re] at h'
      simpa only [pow_one, Complex.re_ofReal_mul] using h'
    have hmain := CyclicTwoEdgeOrderTwo.weighted_order_two (fun _ : ZMod N => (N:ℝ)⁻¹)
      (fun j => ZMod.stdAddChar (u*j)) (fun j => (ZMod.stdAddChar (w*j)).re)
      (by intro j; positivity) CyclicMoments.uniform_weight_sum
      (fun j => CyclicMoments.normSq_stdAddChar (u*j)) hs2 hs0
      (fun k hk1 hk3 F =>
        CyclicTwoEdgeShift.shift_vanish u w 2 how0 hou k hk1 hk3 (fun y => F ((y.re:ℝ):ℂ)))
      p q t hS
    refine le_trans (le_of_eq ?_) hmain
    apply Finset.sum_congr rfl
    intro j _
    show (N:ℝ)⁻¹*‖p+(q+t*ZMod.stdAddChar (w*j))*ZMod.stdAddChar (u*j)‖ =
      (N:ℝ)⁻¹*‖p+(q+t*(((ZMod.stdAddChar (w*j)).re:ℝ):ℂ))*ZMod.stdAddChar (u*j)‖
    rw [← hcast j]
  · -- order three
    exact CyclicTwoEdgeOrderThree.weighted_order_three (fun _ : ZMod N => (N:ℝ)⁻¹)
      (fun j => ZMod.stdAddChar (u*j)) (fun j => ZMod.stdAddChar (w*j))
      (by intro j; positivity) CyclicMoments.uniform_weight_sum
      (fun j => CyclicMoments.normSq_stdAddChar (u*j))
      (fun j => CyclicMoments.normSq_stdAddChar (w*j))
      (fun j => CyclicTwoEdgeShift.stdAddChar_pow_of_nsmul_eq_zero w 3 how0 j)
      (CyclicTwoBounds.uniform_moments_below_order w 2 (by omega))
      (CyclicTwoEdgeShift.shift_vanish u w 3 how0 hou) p q t hS

/-- The two-edge estimate of Section 8.1, with no hypotheses. -/
theorem twoEdgeEstimate : CyclicPeakEstimates.TwoEdgeEstimate := by
  intro N _ r0 r1 r2 o ho hor hou p q t
  have key : ∀ p q t : ℂ, normSq p+normSq q+normSq t = 1 →
      (∑ j : ZMod N, (N:ℝ)⁻¹*‖p*ZMod.stdAddChar (r0*j)+q*ZMod.stdAddChar (r1*j)+
        t*ZMod.stdAddChar (r2*j)‖) ≤
        1-(1/5:ℝ)*(normSq p*normSq q+normSq p*normSq t) := by
    intro p q t hS
    have h := normalized_bound (r1-r0) (r2-r1) o ho hor hou p q t hS
    refine le_trans (le_of_eq ?_) h
    apply Finset.sum_congr rfl
    intro j _
    have hχ : ZMod.stdAddChar (r1*j) =
        ZMod.stdAddChar (r0*j)*ZMod.stdAddChar ((r1-r0)*j) := by
      rw [← AddChar.map_add_eq_mul]
      congr 1
      ring
    have hδ : ZMod.stdAddChar (r2*j) =
        ZMod.stdAddChar (r0*j)*ZMod.stdAddChar ((r1-r0)*j)*ZMod.stdAddChar ((r2-r1)*j) := by
      rw [← AddChar.map_add_eq_mul, ← AddChar.map_add_eq_mul]
      congr 1
      ring
    have hfac : p*ZMod.stdAddChar (r0*j)+q*ZMod.stdAddChar (r1*j)+t*ZMod.stdAddChar (r2*j) =
        ZMod.stdAddChar (r0*j)*(p+(q+t*ZMod.stdAddChar ((r2-r1)*j))*
          ZMod.stdAddChar ((r1-r0)*j)) := by
      rw [hχ, hδ]
      ring
    rw [hfac, norm_mul, CyclicPeakBasic.norm_stdAddChar, one_mul]
  exact CyclicPeakBasic.homogenize_three (fun _ : ZMod N => (N:ℝ)⁻¹)
    (fun j => ZMod.stdAddChar (r0*j)) (fun j => ZMod.stdAddChar (r1*j))
    (fun j => ZMod.stdAddChar (r2*j)) (fun X Y Z : ℝ => (1/5:ℝ)*(X*Y+X*Z))
    (by
      intro s X Y Z
      show (1/5:ℝ)*(X/s*(Y/s)+X/s*(Z/s)) = (1/5:ℝ)*(X*Y+X*Z)/s^2
      ring)
    key p q t

end Erdos513.CyclicTwoEdge
