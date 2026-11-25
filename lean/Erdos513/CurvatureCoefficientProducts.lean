/-
Exact coefficient identities behind the limiting curvature products in
Section11 of Howe--Huffman--Kohlmeyer--Kruer, Hexagon2611.00583v1.
Only the finite intervening coefficients are required to be nonzero.
Prepared with AI assistance.
-/
import Erdos513.CurvatureProfiles
import Erdos513.FejerBasic

namespace Erdos513.CurvatureCoefficientProducts

open CurvatureProfiles

noncomputable section

def secondRatio (a : ℤ → ℂ) (k : ℤ) : ℂ :=
  a k*a (k+2)/(a (k+1))^2

theorem positiveProduct_succ (w : Curvatures) (k : ℤ) (n : ℕ) :
    positiveProduct w k (n+1)=w k^(n+1)*positiveProduct w (k+1) n := by
  unfold positiveProduct
  rw [Finset.prod_range_succ']
  simp only [Nat.cast_zero,add_zero,Nat.sub_zero]
  rw [mul_comm]
  congr 1
  apply Finset.prod_congr rfl
  intro r hr
  have he : k+((r+1:ℕ):ℤ)=(k+1)+(r:ℤ) := by push_cast; ring
  rw [he,show n+1-(r+1)=n-r by omega]

theorem negativeProduct_succ (w : Curvatures) (k : ℤ) (n : ℕ) :
    negativeProduct w k (n+1)=w (k-1)^(n+1)*negativeProduct w (k-1) n := by
  unfold negativeProduct
  rw [Finset.prod_range_succ']
  simp only [Nat.cast_zero,sub_zero,Nat.sub_zero]
  rw [mul_comm]
  congr 1
  apply Finset.prod_congr rfl
  intro r hr
  have he : k-1-((r+1:ℕ):ℤ)=(k-1)-1-(r:ℤ) := by push_cast; ring
  rw [he,show n+1-(r+1)=n-r by omega]

/-- The forward triangular product is exactly the normalized coefficient
quotient, with a hypothesis only on its finite denominator window. -/
theorem positiveProduct_secondRatio (a : ℤ → ℂ) (k : ℤ) (n : ℕ)
    (ha : ∀ i : ℕ, 1 ≤ i → i ≤ n+1 → a (k+(i:ℤ))≠0) :
    positiveProduct (secondRatio a) k n=
      a k^n*a (k+(n:ℤ)+1)/a (k+1)^(n+1) := by
  induction n generalizing k with
  | zero =>
      have h := ha 1 (by omega) (by omega)
      simpa [positiveProduct] using (div_self (by simpa using h)).symm
  | succ n ih =>
      have h1 : a (k+1)≠0 := by simpa using ha 1 (by omega) (by omega)
      have h2 : a (k+2)≠0 := by simpa using ha 2 (by omega) (by omega)
      have hi : ∀ i : ℕ, 1 ≤ i → i ≤ n+1 → a ((k+1)+(i:ℤ))≠0 := by
        intro i hi0 hi1
        have h := ha (i+1) (by omega) (by omega)
        simpa only [Nat.cast_add,Nat.cast_one,add_assoc,add_comm,add_left_comm] using h
      rw [positiveProduct_succ,ih (k+1) hi]
      have hk : k+1+(n:ℤ)+1=k+((n+1:ℕ):ℤ)+1 := by push_cast; ring
      rw [hk]
      simp only [secondRatio,show k+1+1=k+2 by ring]
      simp only [div_pow,mul_pow,pow_succ,pow_mul]
      field_simp [h1,h2]
      ring

/-- The backward identity is proved independently in its exact index
convention, including the one-step shift between the two tied coefficients. -/
theorem negativeProduct_secondRatio (a : ℤ → ℂ) (k : ℤ) (n : ℕ)
    (ha : ∀ i : ℕ, i≤n → a (k-(i:ℤ))≠0) :
    negativeProduct (secondRatio a) k n=
      a (k-(n:ℤ))*a (k+1)^n/a k^(n+1) := by
  induction n generalizing k with
  | zero =>
      have h : a k≠0 := by simpa using ha 0 (by omega)
      simp [negativeProduct,h]
  | succ n ih =>
      have h0 : a k≠0 := by simpa using ha 0 (by omega)
      have h1 : a (k-1)≠0 := by simpa using ha 1 (by omega)
      have hi : ∀ i : ℕ, i≤n → a ((k-1)-(i:ℤ))≠0 := by
        intro i hi
        have h := ha (i+1) (by omega)
        convert h using 1 <;> congr 1 <;> push_cast <;> ring
      rw [negativeProduct_succ,ih (k-1) hi]
      have hk : (k-1)-(n:ℤ)=k-((n+1:ℕ):ℤ) := by push_cast; ring
      rw [hk]
      simp only [secondRatio,show k-1+2=k+1 by ring,show k-1+1=k by ring]
      simp only [div_pow,mul_pow,pow_succ,pow_mul]
      field_simp [h0,h1]
      ring

def gaugedCoefficient (a : ℤ → ℂ) (k j : ℤ) : ℂ :=
  a (k+j)/a k*(a k/a (k+1))^j

theorem gaugedCoefficient_zero (a : ℤ → ℂ) (k : ℤ) (h : a k≠0) :
    gaugedCoefficient a k 0=1 := by simp [gaugedCoefficient,h]

theorem gaugedCoefficient_positive (a : ℤ → ℂ) (k : ℤ) (n : ℕ)
    (h0 : a k≠0) (ha : ∀ i : ℕ, 1 ≤ i → i ≤ n+1 → a (k+(i:ℤ))≠0) :
    gaugedCoefficient a k ((n:ℤ)+1)=positiveProduct (secondRatio a) k n := by
  have h1 : a (k+1)≠0 := by simpa using ha 1 (by omega) (by omega)
  rw [positiveProduct_secondRatio a k n ha,gaugedCoefficient]
  rw [show (n:ℤ)+1=((n+1:ℕ):ℤ) by omega,zpow_natCast]
  simp only [Nat.cast_add,Nat.cast_one,div_pow,pow_succ,add_assoc]
  field_simp [h0,h1]

theorem gaugedCoefficient_nonpositive (a : ℤ → ℂ) (k : ℤ) (n : ℕ)
    (h1 : a (k+1)≠0) (ha : ∀ i : ℕ, i≤n → a (k-(i:ℤ))≠0) :
    gaugedCoefficient a k (-(n:ℤ))=negativeProduct (secondRatio a) k n := by
  have h0 : a k≠0 := by simpa using ha 0 (by omega)
  rw [negativeProduct_secondRatio a k n ha,gaugedCoefficient,zpow_neg,zpow_natCast]
  simp only [div_pow,inv_div,pow_succ,← sub_eq_add_neg]
  field_simp [h0,h1]

/-- Gauging two tied coefficients is exactly an angular rotation: no
subsequence of potentially discontinuous choices of arguments is needed. -/
theorem exists_gauge_angle (a : ℤ → ℂ) (k : ℤ)
    (h0 : a k≠0) (htie : ‖a (k+1)‖=‖a k‖) :
    ∃ β : ℝ, ∀ j : ℤ, gaugedCoefficient a k j=
      (a (k+j)/a k)*Fejer.character j β := by
  have hn : ‖a k/a (k+1)‖=1 := by
    rw [norm_div,htie,div_self (norm_ne_zero_iff.mpr h0)]
  obtain ⟨β,hβ⟩ := (Complex.norm_eq_one_iff (a k/a (k+1))).1 hn
  refine ⟨β,fun j => ?_⟩
  have he : Fejer.character j β=(a k/a (k+1))^j := by
    unfold Fejer.character
    rw [mul_assoc,Complex.exp_int_mul,hβ]
  rw [gaugedCoefficient,he]

end
end Erdos513.CurvatureCoefficientProducts
