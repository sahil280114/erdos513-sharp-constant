/-
Actual Fourier coefficients and Bessel bounds for every capped bilateral
curvature model. The coefficient identities are proved by integration of the
genuinely uniformly convergent series, not postulated for a formal expansion.
Section11, Howe--Huffman--Kohlmeyer--Kruer, Hexagon2611.00583v1.
Prepared with AI assistance.
-/
import Erdos513.CurvatureLaurent
import Erdos513.FourierCoefficientSeries
import Erdos513.PlateauTailEnergy

namespace Erdos513.CurvatureProfileFourier

open CurvatureProfiles CurvatureLaurent CurvatureFourierLimit PlateauFourier
open FourierCoefficientSeries Fejer

noncomputable section

def boundary (w : Curvatures) (k : ℤ) (θ : ℝ) : ℂ := laurent w k (character 1 θ)

theorem summable_norm_positive {w : Curvatures} {R : ℝ}
    (hR : 0 ≤ R) (hR1 : R<1) (hw : boundedBy w R) (k : ℤ) :
    Summable (fun n => ‖positiveProduct w k n‖) := by
  apply (summable_geometric_of_lt_one hR hR1).of_nonneg_of_le (fun n => norm_nonneg _)
  intro n
  exact (norm_positiveProduct_le hR hw k n).trans
    (pow_le_pow_of_le_one hR hR1.le (Theta.le_triangular n))

theorem summable_norm_negative {w : Curvatures} {R : ℝ}
    (hR : 0 ≤ R) (hR1 : R<1) (hw : boundedBy w R) (k : ℤ) :
    Summable (fun n => ‖negativeProduct w k n‖) := by
  apply (summable_geometric_of_lt_one hR hR1).of_nonneg_of_le (fun n => norm_nonneg _)
  intro n
  exact (norm_negativeProduct_le hR hw k n).trans
    (pow_le_pow_of_le_one hR hR1.le (Theta.le_triangular n))

theorem boundary_eq_series {w : Curvatures} {R : ℝ}
    (hR : 0<R) (hR1 : R<1) (hw : boundedBy w R) (k : ℤ) :
    boundary w k=fun θ => series (positiveProduct w k) (fun n => (n:ℤ)+1) θ+
      series (negativeProduct w k) (fun n => -(n:ℤ)) θ := by
  funext θ
  have h := laurent_character hR hR1 hw k (θ/2)
  rw [show 2*(θ/2)=θ by ring] at h
  rw [boundary,h,profile_phase_identity hR.le hR1 hw]
  simp only [show 2*(θ/2)=θ by ring,positiveTerm,negativeTerm,series]

theorem continuous_boundary {w : Curvatures} {R : ℝ}
    (hR : 0<R) (hR1 : R<1) (hw : boundedBy w R) (k : ℤ) :
    Continuous (boundary w k) := by
  rw [boundary_eq_series hR hR1 hw]
  exact (continuous_series (summable_norm_positive hR.le hR1 hw k) _).add
    (continuous_series (summable_norm_negative hR.le hR1 hw k) _)

theorem coeff_boundary_positive {w : Curvatures} {R : ℝ}
    (hR : 0<R) (hR1 : R<1) (hw : boundedBy w R) (k : ℤ) (n : ℕ) :
    coeff (boundary w k) ((n:ℤ)+1)=positiveProduct w k n := by
  have hp := summable_norm_positive hR.le hR1 hw k
  have hm := summable_norm_negative hR.le hR1 hw k
  rw [boundary_eq_series hR hR1 hw,
    coeff_add (continuous_series hp _) (continuous_series hm _),
    coefficient_series_at hp (show Function.Injective (fun n : ℕ => (n:ℤ)+1) by
      intro a b h; change (a:ℤ)+1=(b:ℤ)+1 at h; omega) n,
    coefficient_series_outside hm (fun n : ℕ => -(n:ℤ)) ((n:ℤ)+1) (by intro m; omega),add_zero]

theorem coeff_boundary_nonpositive {w : Curvatures} {R : ℝ}
    (hR : 0<R) (hR1 : R<1) (hw : boundedBy w R) (k : ℤ) (n : ℕ) :
    coeff (boundary w k) (-(n:ℤ))=negativeProduct w k n := by
  have hp := summable_norm_positive hR.le hR1 hw k
  have hm := summable_norm_negative hR.le hR1 hw k
  rw [boundary_eq_series hR hR1 hw,
    coeff_add (continuous_series hp _) (continuous_series hm _),
    coefficient_series_outside hp (fun n : ℕ => (n:ℤ)+1) (-(n:ℤ)) (by intro m; omega),
    coefficient_series_at hm (show Function.Injective (fun n : ℕ => -(n:ℤ)) by
      intro a b h; change -(a:ℤ)=-(b:ℤ) at h; omega) n,zero_add]

theorem coefficient_eq_actual_fourier {w : Curvatures} {R : ℝ}
    (hR : 0<R) (hR1 : R<1) (hw : boundedBy w R) (k j : ℤ) :
    coeff (boundary w k) j=coefficient w k j := by
  cases j with
  | ofNat n =>
    cases n with
    | zero => simpa [negativeProduct] using coeff_boundary_nonpositive hR hR1 hw k 0
    | succ n => simpa only [Int.ofNat_eq_natCast,Nat.cast_succ,coefficient_positive] using
        coeff_boundary_positive hR hR1 hw k n
  | negSucc n =>
    have he : Int.negSucc n=-((n+1:ℕ):ℤ) := by omega
    rw [he,coeff_boundary_nonpositive hR hR1 hw]
    symm
    have hh := coefficient_negative w k n
    convert hh using 1 <;> congr 1 <;> omega

theorem boundary_cap {w : Curvatures} {R C : ℝ}
    (hR : 0<R) (hR1 : R<1) (hw : boundedBy w R)
    (hcap : ∀ k x, ‖profile w k x‖ ≤ C) (k : ℤ) (θ : ℝ) :
    ‖boundary w k θ‖ ≤ C := norm_laurent_unit_le hR hR1 hw hcap k (norm_character 1 θ)

theorem finite_bessel {w : Curvatures} {R C : ℝ}
    (hR : 0<R) (hR1 : R<1) (hw : boundedBy w R)
    (hcap : ∀ k x, ‖profile w k x‖ ≤ C) (k : ℤ) (s : Finset ℤ) :
    (∑ j ∈ s, ‖coefficient w k j‖^2) ≤ C^2 := by
  have hf := continuous_boundary hR hR1 hw k
  have hh (θ : ℝ) : ‖boundary w k θ‖^2+‖(0:ℂ)‖^2 ≤ C^2 := by
    have h := boundary_cap hR hR1 hw hcap k θ
    simp only [norm_zero,zero_pow (by omega : 2≠0),add_zero]
    nlinarith [norm_nonneg (boundary w k θ)]
  have h := PlateauTailEnergy.two_bessel hf (continuous_const (y := (0:ℂ))) hh s ∅
  simpa only [Finset.sum_empty,add_zero,coefficient_eq_actual_fourier hR hR1 hw] using h

/-- The actual four neighboring coefficients give the Parseval inequality
used throughout the first arithmetic parameter cover. -/
theorem adjacent_energy_le {w : Curvatures} {R C : ℝ}
    (hR : 0<R) (hR1 : R<1) (hw : boundedBy w R)
    (hcap : ∀ k x, ‖profile w k x‖ ≤ C) (k : ℤ) :
    ‖w (k-1)‖^2+‖w k‖^2 ≤ C^2-2 := by
  have h := finite_bessel hR hR1 hw hcap k {-1,0,1,2}
  have hm : coefficient w k (-1)=w (k-1) := by
    simpa [negativeProduct] using coefficient_negative w k 0
  have h1 : coefficient w k 1=1 := by
    simpa [positiveProduct] using coefficient_positive w k 0
  have h2 : coefficient w k 2=w k := by
    simpa [positiveProduct] using coefficient_positive w k 1
  norm_num [hm,h1,h2] at h
  linarith

end
end Erdos513.CurvatureProfileFourier
