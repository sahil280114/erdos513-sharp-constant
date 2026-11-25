import Erdos513.Certificates.Section3
import Erdos513.Theta

set_option maxHeartbeats 0
set_option maxRecDepth 1000000

namespace Erdos513.Certificates.Section3

open scoped BigOperators

def sPolynomial (n : ℕ) : List ℚ := (sCoeffs.getD n []).map (fun z => (z : ℚ))

theorem eval_sPolynomial (n : Fin 9) (y : ℝ) :
    DensePolynomial.eval₂ (Rat.castHom ℝ) (sPolynomial n.val) y = Theta.oddCosine n.val y := by
  fin_cases n <;> norm_num [sPolynomial, sCoeffs, DensePolynomial.eval₂, Theta.oddCosine] <;> ring

noncomputable def gaussianCast (z : ℤ × ℤ) : ℂ := ⟨z.1,z.2⟩

theorem gaussianCast_mul (a b : ℤ × ℤ) :
    gaussianCast (gaussianMul a b) = gaussianCast a * gaussianCast b := by
  apply Complex.ext <;> simp [gaussianCast, gaussianMul, Complex.mul_re, Complex.mul_im]

theorem gaussianCast_pow (a : ℤ × ℤ) (n : ℕ) :
    gaussianCast (gaussianPow a n) = gaussianCast a ^ n := by
  induction n with
  | zero => simp [gaussianPow, gaussianCast, Complex.ext_iff]
  | succ n ih => simp [gaussianPow, gaussianCast_mul, ih, pow_succ]

def realLFormula : List ℚ := DensePolynomial.sum ((List.range 9).map (fun n =>
  DensePolynomial.scale
    (((gaussianPow W (n*(n+1)/2)).1 * D^(36-n*(n+1)/2) : ℤ) : ℚ)
    (sPolynomial n)))

def imagLFormula : List ℚ := DensePolynomial.sum ((List.range 9).map (fun n =>
  DensePolynomial.scale
    (((gaussianPow W (n*(n+1)/2)).2 * D^(36-n*(n+1)/2) : ℤ) : ℚ)
    (sPolynomial n)))

theorem realL_formula : DensePolynomial.pad 10 realL = DensePolynomial.pad 10 realLFormula := by
  decide +kernel

theorem imagL_formula : DensePolynomial.pad 10 imagL = DensePolynomial.pad 10 imagLFormula := by
  decide +kernel

theorem realL_eval (y : ℝ) :
    DensePolynomial.eval₂ (Rat.castHom ℝ) realL y =
      ∑ n ∈ Finset.range 9, ((gaussianPow W (Theta.triangular n)).1 : ℝ) *
        (D : ℝ)^(36-Theta.triangular n) * Theta.oddCosine n y := by
  have h := congrArg (fun p : List ℚ => DensePolynomial.eval₂ (Rat.castHom ℝ) p y) realL_formula
  simp only [DensePolynomial.eval₂_pad] at h
  rw [h]
  simp only [realLFormula, DensePolynomial.eval₂_sum, List.map_map, Function.comp_def,
    DensePolynomial.eval₂_scale]
  rw [list_range_sum]
  apply Finset.sum_congr rfl
  intro n hn
  have hs := eval_sPolynomial ⟨n,Finset.mem_range.mp hn⟩ y
  rw [hs, Theta.triangular_eq]
  norm_cast

theorem imagL_eval (y : ℝ) :
    DensePolynomial.eval₂ (Rat.castHom ℝ) imagL y =
      ∑ n ∈ Finset.range 9, ((gaussianPow W (Theta.triangular n)).2 : ℝ) *
        (D : ℝ)^(36-Theta.triangular n) * Theta.oddCosine n y := by
  have h := congrArg (fun p : List ℚ => DensePolynomial.eval₂ (Rat.castHom ℝ) p y) imagL_formula
  simp only [DensePolynomial.eval₂_pad] at h
  rw [h]
  simp only [imagLFormula, DensePolynomial.eval₂_sum, List.map_map, Function.comp_def,
    DensePolynomial.eval₂_scale]
  rw [list_range_sum]
  apply Finset.sum_congr rfl
  intro n hn
  have hs := eval_sPolynomial ⟨n,Finset.mem_range.mp hn⟩ y
  rw [hs, Theta.triangular_eq]
  norm_cast

noncomputable def complexL (y : ℝ) : ℂ :=
  ⟨DensePolynomial.eval₂ (Rat.castHom ℝ) realL y,
   DensePolynomial.eval₂ (Rat.castHom ℝ) imagL y⟩

theorem complexL_eval (y : ℝ) :
    complexL y = ∑ n ∈ Finset.range 9,
      gaussianCast W ^ Theta.triangular n * (D : ℂ)^(36-Theta.triangular n) *
        (Theta.oddCosine n y : ℂ) := by
  simp only [← gaussianCast_pow]
  apply Complex.ext
  · simpa [complexL, gaussianCast, Complex.mul_re, Complex.mul_im, ← Int.cast_pow] using realL_eval y
  · simpa [complexL, gaussianCast, Complex.mul_re, Complex.mul_im, ← Int.cast_pow] using imagL_eval y

theorem D_arc : (D : ℂ) * ((q : ℂ) * Theta.arc (t : ℝ)) = gaussianCast W := by
  apply Complex.ext <;>
    norm_num [D, q, t, W, Theta.arc, gaussianCast, Complex.mul_re, Complex.mul_im]

noncomputable def truncatedInner (y : ℝ) : ℂ :=
  ∑ n ∈ Finset.range 9, ((q : ℂ) * Theta.arc (t : ℝ)) ^ Theta.triangular n *
    (Theta.oddCosine n y : ℂ)

theorem triangular_le_36 : ∀ n : Fin 9, Theta.triangular n.val ≤ 36 := by decide

theorem complexL_scale (y : ℝ) :
    complexL y = (D : ℂ)^36 * truncatedInner y := by
  rw [complexL_eval, truncatedInner, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro n hn
  have ht := triangular_le_36 ⟨n,Finset.mem_range.mp hn⟩
  have hp : (D : ℂ)^Theta.triangular n * (D : ℂ)^(36-Theta.triangular n) = (D : ℂ)^36 := by
    rw [← pow_add, Nat.add_sub_of_le ht]
  rw [← D_arc, mul_pow]
  calc
    _ = ((D : ℂ)^Theta.triangular n * (D : ℂ)^(36-Theta.triangular n)) *
        (((q : ℂ) * Theta.arc (t : ℝ))^Theta.triangular n * (Theta.oddCosine n y : ℂ)) := by ring
    _ = _ := by rw [hp]

theorem R8_theta_identity (y : ℝ) :
    R8 y = 4*y*Complex.normSq (truncatedInner y) := by
  have h := congrArg Complex.normSq (complexL_scale y)
  have hd : (D : ℝ) ≠ 0 := by exact_mod_cast ne_of_gt D_pos
  simp only [map_mul, map_pow, Complex.normSq_intCast] at h
  rw [R8]
  have hl : (DensePolynomial.eval₂ (Rat.castHom ℝ) realL y)^2 +
      (DensePolynomial.eval₂ (Rat.castHom ℝ) imagL y)^2 = Complex.normSq (complexL y) := by
    simp [complexL, Complex.normSq_apply, pow_two]
  rw [hl, h]
  field_simp

/-- The manuscript's actual truncated theta expression, at the printed rational
parameters, satisfies the certified squared bound uniformly on the unit interval. -/
theorem truncated_theta_bound (y : ℝ) (hy : 0 ≤ y) (hy1 : y ≤ 1) :
    4*y*Complex.normSq (∑ n ∈ Finset.range 9,
      ((q : ℂ) * Theta.arc (t : ℝ))^Theta.triangular n * (Theta.oddCosine n y : ℂ)) ≤
        (U : ℝ)^2 := by
  have h := R8_le y hy hy1
  rw [R8_theta_identity, upperSquared_eq] at h
  simpa [truncatedInner] using h

end Erdos513.Certificates.Section3
