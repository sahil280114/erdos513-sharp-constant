/-
Exact finite-window identification between gauged arithmetic coefficients
and the production curvature Laurent coefficients. It uses only the indicated
nonzero finite coefficients and local second-ratio identities, so arbitrary
zero coefficients elsewhere cause no issue. Section11, Hexagon2611.00583v1.
Prepared with AI assistance.
-/
import Erdos513.CurvatureCoefficientProducts
import Erdos513.CurvatureFourierLimit

namespace Erdos513.FiniteArithmeticWindow

open CurvatureProfiles CurvatureCoefficientProducts CurvatureFourierLimit

/-- A finite local curvature window determines every displayed gauged
coefficient. Both directions use the exact production index convention. -/
theorem gauged_eq_coefficient (a : ℤ → ℂ) (w : Curvatures) (k : ℤ) (L : ℕ)
    (ha : ∀ i : ℤ, -(L:ℤ) ≤ i → i ≤ (L:ℤ)+1 → a i≠0)
    (hw : ∀ i : ℤ, -(L:ℤ) ≤ i → i ≤ (L:ℤ) → secondRatio a i=w (k+i))
    (j : ℤ) (hj0 : -(L:ℤ) ≤ j) (hj1 : j ≤ (L:ℤ)+1) :
    gaugedCoefficient a 0 j=coefficient w k j := by
  have h0 : a 0≠0 := ha 0 (by omega) (by omega)
  have h1 : a 1≠0 := ha 1 (by omega) (by omega)
  cases j with
  | ofNat n =>
    cases n with
    | zero => simpa using gaugedCoefficient_zero a 0 h0
    | succ n =>
      simp only [Int.ofNat_eq_natCast,Nat.cast_succ] at hj0 hj1 ⊢
      have hn : n ≤ L := by omega
      have hne : ∀ i : ℕ, 1  ≤  i → i  ≤  n+1 → a (0+(i:ℤ))≠0 := by
        intro i hi0 hi1
        simpa using ha (i:ℤ) (by omega) (by omega)
      change gaugedCoefficient a 0 ((n:ℤ)+1)=coefficient w k ((n:ℤ)+1)
      rw [gaugedCoefficient_positive a 0 n h0 hne,coefficient_positive]
      simp only [positiveProduct,zero_add]
      apply Finset.prod_congr rfl
      intro r hr
      have hr' := Finset.mem_range.mp hr
      rw [hw (r:ℤ) (by omega) (by omega)]
  | negSucc n =>
      have he : Int.negSucc n=-(n:ℤ)-1 := by rw [Int.negSucc_eq]; ring
      rw [he] at hj0 hj1 ⊢
      have hn : n+1 ≤ L := by omega
      have hne : ∀ i : ℕ, i ≤ n+1 → a (0-(i:ℤ))≠0 := by
        intro i hi
        simpa using ha (-(i:ℤ)) (by omega) (by omega)
      change gaugedCoefficient a 0 (-(n:ℤ)-1)=coefficient w k (-(n:ℤ)-1)
      rw [coefficient_negative]
      rw [show -(n:ℤ)-1=-((n+1:ℕ):ℤ) by omega,
        gaugedCoefficient_nonpositive a 0 (n+1) (by simpa using h1) hne]
      simp only [negativeProduct,zero_sub]
      apply Finset.prod_congr rfl
      intro r hr
      have hr' := Finset.mem_range.mp hr
      rw [hw (-1-(r:ℤ)) (by omega) (by omega)]
      congr 2
      ring

end Erdos513.FiniteArithmeticWindow
