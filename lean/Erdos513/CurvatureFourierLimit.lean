/-
The true Gaussian curvature Laurent series inherits a cap from finite
arithmetic Fourier projections of actual entire functions. The cap passage
uses the positive kernels proved in FejerBasic/FejerDual. No uniform convergence
of the approximating entire-function circle restrictions is assumed.
This formalizes the limiting-series norm step in Section11 of
Howe--Huffman--Kohlmeyer--Kruer, Hexagon2611.00583v1.
Prepared with AI assistance.
-/
import Erdos513.ArithmeticFourierProjection
import Erdos513.CurvatureProfiles

namespace Erdos513.CurvatureFourierLimit

open CurvatureProfiles Fejer Filter
open scoped Topology

noncomputable section

def coefficient (w : Curvatures) (k j : ℤ) : ℂ :=
  if 0<j then positiveProduct w k (j.toNat-1) else negativeProduct w k (-j).toNat

@[simp] theorem coefficient_zero (w : Curvatures) (k : ℤ) : coefficient w k 0=1 := by
  simp [coefficient,negativeProduct]

@[simp] theorem coefficient_positive (w : Curvatures) (k : ℤ) (n : ℕ) :
    coefficient w k ((n:ℤ)+1)=positiveProduct w k n := by
  simp [coefficient,show (0:ℤ)<(n:ℤ)+1 by omega]

@[simp] theorem coefficient_negative (w : Curvatures) (k : ℤ) (n : ℕ) :
    coefficient w k (-(n:ℤ)-1)=negativeProduct w k (n+1) := by
  unfold coefficient
  rw [if_neg (by omega)]
  congr 1
  omega

def positiveTerm (w : Curvatures) (k : ℤ) (x : ℝ) (n : ℕ) : ℂ :=
  positiveProduct w k n*character ((n:ℤ)+1) x

def negativeTerm (w : Curvatures) (k : ℤ) (x : ℝ) (n : ℕ) : ℂ :=
  negativeProduct w k n*character (-(n:ℤ)) x

@[simp] theorem negativeTerm_zero (w : Curvatures) (k : ℤ) (x : ℝ) :
    negativeTerm w k x 0=1 := by simp [negativeTerm,negativeProduct]

theorem summable_positiveTerm {w : Curvatures} {R : ℝ}
    (hR : 0≤R) (hR1 : R<1) (hw : boundedBy w R) (k : ℤ) (x : ℝ) :
    Summable (positiveTerm w k x) := by
  apply (summable_geometric_of_lt_one hR hR1).of_norm_bounded
  intro n
  simp only [positiveTerm,norm_mul,norm_character,mul_one]
  exact (norm_positiveProduct_le hR hw k n).trans
    (pow_le_pow_of_le_one hR hR1.le (Theta.le_triangular n))

theorem summable_negativeTerm {w : Curvatures} {R : ℝ}
    (hR : 0≤R) (hR1 : R<1) (hw : boundedBy w R) (k : ℤ) (x : ℝ) :
    Summable (negativeTerm w k x) := by
  apply (summable_geometric_of_lt_one hR hR1).of_norm_bounded
  intro n
  simp only [negativeTerm,norm_mul,norm_character,mul_one]
  exact (norm_negativeProduct_le hR hw k n).trans
    (pow_le_pow_of_le_one hR hR1.le (Theta.le_triangular n))

theorem term_phase_identity (w : Curvatures) (k : ℤ) (x : ℝ) (n : ℕ) :
    character 1 x*profileTerm w k x n=
      positiveTerm w k (2*x) n+negativeTerm w k (2*x) n := by
  have hp : character 1 x*phase n x=character ((n:ℤ)+1) (2*x) := by
    unfold character phase
    rw [← Complex.exp_add]
    congr 1
    push_cast
    ring
  have hm : character 1 x*phase n (-x)=character (-(n:ℤ)) (2*x) := by
    unfold character phase
    rw [← Complex.exp_add]
    congr 1
    push_cast
    ring
  simp only [profileTerm,mul_add,← mul_assoc,hp,hm,positiveTerm,negativeTerm]
  ring

theorem profile_phase_identity {w : Curvatures} {R : ℝ}
    (hR : 0≤R) (hR1 : R<1) (hw : boundedBy w R) (k : ℤ) (x : ℝ) :
    character 1 x*profile w k x=
      (∑' n, positiveTerm w k (2*x) n)+(∑' n, negativeTerm w k (2*x) n) := by
  have h := (summable_profileTerms hR hR1 hw k x).hasSum.mul_left (character 1 x)
  simp only [term_phase_identity] at h
  exact h.unique ((summable_positiveTerm hR hR1 hw k (2*x)).hasSum.add
    (summable_negativeTerm hR hR1 hw k (2*x)).hasSum)

/-- A genuine Fourier dual cap bounds the full infinite curvature profile,
including sequences with zero curvature entries. -/
theorem norm_profile_le_of_dualCap {w : Curvatures} {R C : ℝ}
    (hR : 0≤R) (hR1 : R<1) (hw : boundedBy w R) (k : ℤ)
    (hcap : Fejer.DualCap (coefficient w k) C) (x : ℝ) : ‖profile w k x‖≤C := by
  have hp := summable_positiveTerm hR hR1 hw k (2*x)
  have hn := summable_negativeTerm hR hR1 hw k (2*x)
  have hn' : Summable (fun n : ℕ => negativeTerm w k (2*x) (n+1)) :=
    (summable_nat_add_iff 1).2 hn
  have hs := hp.hasSum.add hn'.hasSum
  have hh : HasSum (fun n : ℕ =>
      coefficient w k ((n:ℤ)+1)*character ((n:ℤ)+1) (2*x)+
      coefficient w k (-(n:ℤ)-1)*character (-(n:ℤ)-1) (2*x))
      ((∑' n, positiveTerm w k (2*x) n)+
        (∑' n, negativeTerm w k (2*x) (n+1))) := by
    simp only [coefficient_positive,coefficient_negative]
    simpa only [positiveTerm,negativeTerm,
      Nat.cast_add,Nat.cast_one,neg_add_rev,sub_eq_add_neg,add_comm] using hs
  have hb := Fejer.norm_sum_le_of_dualCap hcap hh
  have ht := hn.sum_add_tsum_nat_add 1
  simp only [Finset.sum_range_one,negativeTerm_zero] at ht
  rw [coefficient_zero] at hb
  have he : (1:ℂ)+((∑' n, positiveTerm w k (2*x) n)+
      (∑' n, negativeTerm w k (2*x) (n+1)))=
        (∑' n, positiveTerm w k (2*x) n)+(∑' n, negativeTerm w k (2*x) n) := by
    rw [← ht]
    ring
  rw [he,← profile_phase_identity hR hR1 hw k x,norm_mul,norm_character,one_mul] at hb
  exact hb

/-- The production limit theorem: actual projected normalized coefficients
of capped entire functions converge to the displayed curvature products;
therefore the full bilateral profile has the same cap. -/
theorem norm_profile_le_of_entire_coefficient_limits
    {w : Curvatures} {R C : ℝ} (hR : 0≤R) (hR1 : R<1) (hw : boundedBy w R)
    (k : ℤ) (f : ℕ → ℂ → ℂ) (hf : ∀ m, Differentiable ℂ (f m))
    (r : ℕ → ℝ) (hr : ∀ m, 0<r m) (γ : ℕ → ℂ) (hγ : ∀ m, γ m≠0)
    (hcap : ∀ m, Mt51a.maxModulus (f m) (r m)≤C*‖γ m‖)
    (n : ℕ → ℤ) (d : ℕ → ℕ) (hd : ∀ m, 0<d m) (β : ℕ → ℝ)
    (hlim : ∀ j, Tendsto (fun m => Analytic.normalizedCoefficient (f m) (r m) (γ m)
      (n m+(d m:ℤ)*j)*character j (β m)) atTop (𝓝 (coefficient w k j)))
    (x : ℝ) : ‖profile w k x‖≤C := by
  apply norm_profile_le_of_dualCap hR hR1 hw k _ x
  apply Fejer.dualCap_of_tendsto _ hlim
  intro m
  exact Fejer.projected_coefficient_dualCap (hf m) (hr m) (hγ m) (hcap m)
    (n m) (d m) (hd m) (β m)

end
end Erdos513.CurvatureFourierLimit
