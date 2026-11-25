/-
The genuine angular jet used in Section 4 of Howe--Huffman--Kohlmeyer--Kruer,
Hexagon2611.00583v1. All three series are differentiated analytic functions.
Cauchy's estimates supply an independent uniform tail proof; the finite
certificate generator is not trusted. AI-assisted formalization, Apache 2.0.
-/
import Erdos513.ThetaDerivatives
import Mathlib.Analysis.Complex.Liouville

namespace Erdos513.ThetaAngularJets

open Erdos513.Theta
open scoped BigOperators Topology

noncomputable section

def first : ℕ → ℝ → ℝ
  | 0, _ => 0
  | 1, _ => 4
  | n + 2, y => 4 * oddCosine (n + 1) y + (4 * y - 2) * first (n + 1) y - first n y

def second : ℕ → ℝ → ℝ
  | 0, _ => 0
  | 1, _ => 0
  | n + 2, y => 8 * first (n + 1) y + (4 * y - 2) * second (n + 1) y - second n y

def firstComplex : ℕ → ℂ → ℂ
  | 0, _ => 0
  | 1, _ => 4
  | n + 2, z => 4 * oddCosineComplex (n + 1) z +
      (4 * z - 2) * firstComplex (n + 1) z - firstComplex n z

def secondComplex : ℕ → ℂ → ℂ
  | 0, _ => 0
  | 1, _ => 0
  | n + 2, z => 8 * firstComplex (n + 1) z +
      (4 * z - 2) * secondComplex (n + 1) z - secondComplex n z

@[simp] theorem firstComplex_ofReal (n : ℕ) (y : ℝ) :
    firstComplex n (y : ℂ) = (first n y : ℂ) := by
  induction n using Nat.twoStepInduction with
  | zero => simp [firstComplex, first]
  | one => simp [firstComplex, first]
  | more n h0 h1 => simp [firstComplex, first, h0, h1]

@[simp] theorem secondComplex_ofReal (n : ℕ) (y : ℝ) :
    secondComplex n (y : ℂ) = (second n y : ℂ) := by
  induction n using Nat.twoStepInduction with
  | zero => simp [secondComplex, second]
  | one => simp [secondComplex, second]
  | more n h0 h1 => simp [secondComplex, second, h0, h1]

theorem oddCosine_hasDerivAt (n : ℕ) (z : ℂ) :
    HasDerivAt (oddCosineComplex n) (firstComplex n z) z := by
  induction n using Nat.twoStepInduction with
  | zero => simpa [oddCosineComplex, firstComplex] using hasDerivAt_const z (1 : ℂ)
  | one =>
      simpa [oddCosineComplex, firstComplex] using
        (((hasDerivAt_id z).const_mul 4).sub_const 3)
  | more n h0 h1 =>
      have h := ((((hasDerivAt_id z).const_mul 4).sub_const 2).mul h1).sub h0
      simpa only [oddCosineComplex, firstComplex, mul_one, id_eq] using! h

theorem first_hasDerivAt (n : ℕ) (z : ℂ) :
    HasDerivAt (firstComplex n) (secondComplex n z) z := by
  induction n using Nat.twoStepInduction with
  | zero => simpa [firstComplex, secondComplex] using hasDerivAt_const z (0 : ℂ)
  | one => simpa [firstComplex, secondComplex] using hasDerivAt_const z (4 : ℂ)
  | more n h0 h1 =>
      have h := ((oddCosine_hasDerivAt (n + 1) z).const_mul 4).add
        ((((hasDerivAt_id z).const_mul 4).sub_const 2).mul h1) |>.sub h0
      convert h using 1
      · rfl
      · simp only [secondComplex, mul_one, id_eq]
        ring

theorem deriv_oddCosine (n : ℕ) : deriv (oddCosineComplex n) = firstComplex n := by
  funext z
  exact (oddCosine_hasDerivAt n z).deriv

theorem deriv_first (n : ℕ) : deriv (firstComplex n) = secondComplex n := by
  funext z
  exact (first_hasDerivAt n z).deriv

theorem norm_firstComplex_le {Y : ℝ} {z : ℂ} (hY : 0 ≤ Y) (hz : ‖z‖ ≤ Y)
    (n : ℕ) : ‖firstComplex n z‖ ≤ (4 * Y + 7) ^ n := by
  have h := Complex.norm_deriv_le_of_forall_mem_sphere_norm_le
    (c := z) (R := 1) (C := (4 * Y + 7) ^ n) (by norm_num)
    (differentiable_oddCosineComplex n).diffContOnCl (by
      intro u hu
      have hu' : ‖u - z‖ = 1 := by simpa [Metric.mem_sphere, dist_eq_norm] using hu
      have hnorm : ‖u‖ ≤ Y + 1 := by
        have htri := norm_add_le (u - z) z
        rw [sub_add_cancel, hu'] at htri
        linarith
      have hb := norm_oddCosineComplex_le (by linarith : 0 ≤ Y + 1) hnorm n
      convert hb using 1 <;> ring)
  simpa [deriv_oddCosine] using h

theorem norm_secondComplex_le {Y : ℝ} {z : ℂ} (hY : 0 ≤ Y) (hz : ‖z‖ ≤ Y)
    (n : ℕ) : ‖secondComplex n z‖ ≤ 2 * (4 * Y + 7) ^ n := by
  have h := Complex.norm_iteratedDeriv_le_of_forall_mem_sphere_norm_le
    (c := z) (R := 1) (C := (4 * Y + 7) ^ n) 2 (by norm_num)
    (differentiable_oddCosineComplex n).diffContOnCl (by
      intro u hu
      have hu' : ‖u - z‖ = 1 := by simpa [Metric.mem_sphere, dist_eq_norm] using hu
      have hnorm : ‖u‖ ≤ Y + 1 := by
        have htri := norm_add_le (u - z) z
        rw [sub_add_cancel, hu'] at htri
        linarith
      have hb := norm_oddCosineComplex_le (by linarith : 0 ≤ Y + 1) hnorm n
      convert hb using 1 <;> ring)
  simpa [iteratedDeriv_succ, iteratedDeriv_zero, deriv_oddCosine, deriv_first] using h

/-- A second termwise derivative of the actual entire angular series. -/
theorem hasSum_second_angularSeries {w : ℂ} (hw : ‖w‖ < 1) (z : ℂ) :
    HasSum (fun n : ℕ => w ^ triangular n * secondComplex n z)
      (deriv (deriv (angularSeries w)) z) := by
  obtain ⟨Q, hwQ, hQ1⟩ := exists_between hw
  have hQ : 0 < Q := (norm_nonneg w).trans_lt hwQ
  let Y := ‖z‖ + 1
  have hY : 0 ≤ Y := by dsimp [Y]; positivity
  have hf : ∀ n : ℕ, DifferentiableOn ℂ
      (fun u : ℂ => w ^ triangular n * firstComplex n u) (Metric.ball (0 : ℂ) Y) := by
    intro n
    have hn : Differentiable ℂ (firstComplex n) := fun u => (first_hasDerivAt n u).differentiableAt
    exact (hn.const_mul _).differentiableOn
  have hbound : ∀ (n : ℕ) (u : ℂ), u ∈ Metric.ball (0 : ℂ) Y →
      ‖w ^ triangular n * firstComplex n u‖ ≤ Q ^ triangular n * (4 * Y + 7) ^ n := by
    intro n u hu
    have huY : ‖u‖ ≤ Y := (by simpa [Metric.mem_ball] using hu : ‖u‖ < Y).le
    rw [norm_mul, norm_pow]
    exact mul_le_mul (pow_le_pow_left₀ (norm_nonneg w) hwQ.le _)
      (norm_firstComplex_le hY huY n) (norm_nonneg _) (pow_nonneg hQ.le _)
  have h := Complex.hasSum_deriv_of_summable_norm
    (summable_gaussian_weight Q (4 * Y + 7) hQ hQ1 (by linarith))
    hf Metric.isOpen_ball hbound (z := z) (by simp [Y, Metric.mem_ball])
  have heq : (fun u : ℂ => ∑' n : ℕ, w ^ triangular n * firstComplex n u) =
      deriv (angularSeries w) := by
    funext u
    simpa only [deriv_oddCosine] using (hasSum_deriv_angularSeries hw u).tsum_eq
  rw [heq] at h
  convert h using 1
  ext n
  exact ((first_hasDerivAt n z).const_mul (w ^ triangular n)).deriv.symm

def polynomial (order : Fin 3) (n : ℕ) (y : ℝ) : ℝ :=
  if order = 0 then oddCosine n y else if order = 1 then first n y else second n y

def term (order : Fin 3) (w : ℂ) (y : ℝ) (n : ℕ) : ℂ :=
  w ^ triangular n * (polynomial order n y : ℂ)

def full (order : Fin 3) (w : ℂ) (y : ℝ) : ℂ := ∑' n : ℕ, term order w y n

def finitePart (order : Fin 3) (w : ℂ) (y : ℝ) : ℂ :=
  ∑ n ∈ Finset.range 9, term order w y n

def error (order : Fin 3) (w : ℂ) (y : ℝ) : ℂ := full order w y - finitePart order w y

theorem full_zero (w : ℂ) (y : ℝ) : full 0 w y = angularSeries w (y : ℂ) := by
  simp [full, term, polynomial, angularSeries]

theorem full_one {w : ℂ} (hw : ‖w‖ < 1) (y : ℝ) :
    full 1 w y = deriv (angularSeries w) (y : ℂ) := by
  simpa [full, term, polynomial, deriv_oddCosine] using
    (hasSum_deriv_angularSeries hw (y : ℂ)).tsum_eq

theorem full_two {w : ℂ} (hw : ‖w‖ < 1) (y : ℝ) :
    full 2 w y = deriv (deriv (angularSeries w)) (y : ℂ) := by
  simpa [full, term, polynomial] using (hasSum_second_angularSeries hw (y : ℂ)).tsum_eq

theorem full_zero_hasDerivAt {w : ℂ} (hw : ‖w‖ < 1) (y : ℝ) :
    HasDerivAt (full 0 w) (full 1 w y) y := by
  change HasDerivAt (fun z => full 0 w z) (full 1 w y) y
  simpa only [full_zero, full_one hw] using
    (analyticAt_angularSeries hw (y : ℂ)).differentiableAt.hasDerivAt.comp_ofReal

theorem full_one_hasDerivAt {w : ℂ} (hw : ‖w‖ < 1) (y : ℝ) :
    HasDerivAt (full 1 w) (full 2 w y) y := by
  change HasDerivAt (fun z => full 1 w z) (full 2 w y) y
  have hd : Differentiable ℂ (angularSeries w) := fun z =>
    (analyticAt_angularSeries hw z).differentiableAt
  simpa only [full_one hw, full_two hw] using (hd.deriv (y : ℂ)).hasDerivAt.comp_ofReal

theorem full_zero_eq_innerSeries (q t y : ℝ) :
    full 0 ((q : ℂ) * arc t) y = innerSeries q t y := by
  rw [full_zero, angularSeries_ofReal, curvatureSeries_eq_innerSeries]

def firstSquared (w : ℂ) (y : ℝ) : ℝ :=
  4 * Complex.normSq (full 0 w y) + 8 * y * (full 1 w y * star (full 0 w y)).re

def secondSquared (w : ℂ) (y : ℝ) : ℝ :=
  16 * (full 1 w y * star (full 0 w y)).re +
    8 * y * ((full 2 w y * star (full 0 w y)).re + Complex.normSq (full 1 w y))

theorem firstSquared_eq_deriv (q t y : ℝ) (hq : 0 < q) (hq1 : q < 1) :
    firstSquared ((q : ℂ) * arc t) y = deriv (squaredValue q t) y := by
  have hw : ‖(q : ℂ) * arc t‖ < 1 := by simpa [abs_of_pos hq] using hq1
  have h := full_zero_hasDerivAt hw y
  have heq : full 0 ((q : ℂ) * arc t) = innerSeries q t := by
    funext z
    exact full_zero_eq_innerSeries q t z
  rw [heq] at h
  rw [deriv_squaredValue_y q t y hq hq1, h.deriv]
  rfl

theorem firstSquared_hasDerivAt {w : ℂ} (hw : ‖w‖ < 1) (y : ℝ) :
    HasDerivAt (firstSquared w) (secondSquared w y) y := by
  have h0 := full_zero_hasDerivAt hw y
  have h1 := full_one_hasDerivAt hw y
  have hr0 := Complex.reCLM.hasFDerivAt.comp_hasDerivAt y h0
  have hi0 := Complex.imCLM.hasFDerivAt.comp_hasDerivAt y h0
  have hr1 := Complex.reCLM.hasFDerivAt.comp_hasDerivAt y h1
  have hi1 := Complex.imCLM.hasFDerivAt.comp_hasDerivAt y h1
  have h := (((hr0.mul hr0).add (hi0.mul hi0)).const_mul 4).add
    (((hasDerivAt_id y).const_mul 8).mul ((hr1.mul hr0).add (hi1.mul hi0)))
  convert h using 1
  · funext z
    simp [firstSquared, Complex.normSq_apply, Complex.mul_re, Complex.star_def]
  · simp only [secondSquared, Complex.normSq_apply, Complex.mul_re, Complex.star_def,
      Complex.conj_re, Complex.conj_im, id_eq, Function.comp_def, Pi.mul_apply,
      Pi.add_apply, Complex.reCLM_apply, Complex.imCLM_apply]
    ring

theorem squaredValue_deriv_hasDerivAt (q t y : ℝ) (hq : 0 < q) (hq1 : q < 1) :
    HasDerivAt (deriv (squaredValue q t)) (secondSquared ((q : ℂ) * arc t) y) y := by
  have hw : ‖(q : ℂ) * arc t‖ < 1 := by simpa [abs_of_pos hq] using hq1
  have heq : firstSquared ((q : ℂ) * arc t) = deriv (squaredValue q t) := by
    funext z
    exact firstSquared_eq_deriv q t z hq hq1
  rw [← heq]
  exact firstSquared_hasDerivAt hw y

theorem secondSquared_eq_deriv (q t y : ℝ) (hq : 0 < q) (hq1 : q < 1) :
    secondSquared ((q : ℂ) * arc t) y = deriv (deriv (squaredValue q t)) y :=
  (squaredValue_deriv_hasDerivAt q t y hq hq1).deriv.symm

def majorant (n : ℕ) : ℝ := 2 * 11 ^ n * (3 / 10 : ℝ) ^ triangular n

theorem majorant_nonneg (n : ℕ) : 0 ≤ majorant n := by unfold majorant; positivity

theorem majorant_step (n : ℕ) (hn : 9 ≤ n) :
    majorant (n + 1) ≤ (1 / 2 : ℝ) * majorant n := by
  have hp : (3 / 10 : ℝ) ^ (n + 1) ≤ (3 / 10 : ℝ) ^ 10 :=
    pow_le_pow_of_le_one (by norm_num) (by norm_num) (by omega)
  have hratio : 11 * (3 / 10 : ℝ) ^ (n + 1) ≤ 1 / 2 := by
    have hr : 11 * (3 / 10 : ℝ) ^ 10 < 1 / 2 := by norm_num
    linarith
  have hmul := mul_le_mul_of_nonneg_right hratio (majorant_nonneg n)
  simpa [majorant, triangular_succ, pow_add, pow_succ, mul_comm, mul_left_comm,
    mul_assoc] using hmul

theorem majorant_shift_le (n : ℕ) :
    majorant (n + 9) ≤ majorant 9 * (1 / 2 : ℝ) ^ n := by
  induction n with
  | zero => simp
  | succ n ih =>
      have hs := majorant_step (n + 9) (by omega)
      have hm := mul_le_mul_of_nonneg_left ih (by norm_num : (0 : ℝ) ≤ 1 / 2)
      rw [pow_succ, show n + 1 + 9 = n + 9 + 1 by omega]
      linarith

theorem summable_majorant_shift : Summable (fun n : ℕ => majorant (n + 9)) := by
  apply Summable.of_nonneg_of_le (fun _ => majorant_nonneg _) majorant_shift_le
  exact (summable_geometric_of_lt_one (by norm_num : (0 : ℝ) ≤ 1 / 2)
    (by norm_num : (1 / 2 : ℝ) < 1)).mul_left (majorant 9)

theorem summable_majorant : Summable majorant :=
  (summable_nat_add_iff 9).mp summable_majorant_shift

theorem majorant_tail_lt : (∑' n : ℕ, majorant (n + 9)) < (1 / 10 ^ 8 : ℝ) := by
  have hgeom : Summable (fun n : ℕ => majorant 9 * (1 / 2 : ℝ) ^ n) :=
    (summable_geometric_of_lt_one (by norm_num : (0 : ℝ) ≤ 1 / 2)
      (by norm_num : (1 / 2 : ℝ) < 1)).mul_left (majorant 9)
  have h := summable_majorant_shift.tsum_le_tsum majorant_shift_le hgeom
  rw [tsum_mul_left, tsum_geometric_of_lt_one (by norm_num : (0 : ℝ) ≤ 1 / 2)
    (by norm_num : (1 / 2 : ℝ) < 1)] at h
  apply h.trans_lt
  norm_num [majorant, triangular, Nat.choose]

theorem norm_polynomial_le (order : Fin 3) (n : ℕ) {y : ℝ}
    (hy : y ∈ Set.Icc (0 : ℝ) 1) : ‖(polynomial order n y : ℂ)‖ ≤ 2 * 11 ^ n := by
  have hyn : ‖(y : ℂ)‖ ≤ 1 := by simpa [abs_of_nonneg hy.1] using hy.2
  fin_cases order
  · have h := norm_oddCosineComplex_le (by norm_num : (0 : ℝ) ≤ 1) hyn n
    norm_num at h
    have hp : (7 : ℝ) ^ n ≤ 11 ^ n := pow_le_pow_left₀ (by norm_num) (by norm_num) n
    norm_num [polynomial] at ⊢
    nlinarith [pow_nonneg (by norm_num : (0 : ℝ) ≤ 11) n]
  · have h := norm_firstComplex_le (by norm_num : (0 : ℝ) ≤ 1) hyn n
    norm_num at h
    norm_num [polynomial] at ⊢
    nlinarith [pow_nonneg (by norm_num : (0 : ℝ) ≤ 11) n]
  · have h := norm_secondComplex_le (by norm_num : (0 : ℝ) ≤ 1) hyn n
    norm_num [polynomial] at h ⊢
    exact h

theorem norm_term_le (order : Fin 3) {w : ℂ} {y : ℝ}
    (hw : ‖w‖ ≤ 3 / 10) (hy : y ∈ Set.Icc (0 : ℝ) 1) (n : ℕ) :
    ‖term order w y n‖ ≤ majorant n := by
  rw [term, norm_mul, norm_pow]
  have h := mul_le_mul (pow_le_pow_left₀ (norm_nonneg w) hw (triangular n))
    (norm_polynomial_le order n hy) (norm_nonneg _) (by positivity : (0 : ℝ) ≤ (3 / 10) ^ triangular n)
  simpa [majorant, mul_comm, mul_left_comm, mul_assoc] using h

theorem norm_error_lt (order : Fin 3) {w : ℂ} {y : ℝ}
    (hw : ‖w‖ ≤ 3 / 10) (hy : y ∈ Set.Icc (0 : ℝ) 1) :
    ‖error order w y‖ < (1 / 10 ^ 8 : ℝ) := by
  have hs := summable_majorant.of_norm_bounded (norm_term_le order hw hy)
  have hsum := hs.sum_add_tsum_nat_add 9
  have heq : error order w y = ∑' n : ℕ, term order w y (n + 9) := by
    unfold error full finitePart
    rw [← hsum]
    ring
  rw [heq]
  exact (tsum_of_norm_bounded summable_majorant_shift.hasSum
    (fun n => norm_term_le order hw hy (n + 9))).trans_lt majorant_tail_lt

theorem error_coordinates (order : Fin 3) {w : ℂ} {y : ℝ}
    (hw : ‖w‖ ≤ 3 / 10) (hy : y ∈ Set.Icc (0 : ℝ) 1) :
    |(error order w y).re| < (1 / 10 ^ 8 : ℝ) ∧
      |(error order w y).im| < (1 / 10 ^ 8 : ℝ) := by
  have h := norm_error_lt order hw hy
  exact ⟨(Complex.abs_re_le_norm _).trans_lt h, (Complex.abs_im_le_norm _).trans_lt h⟩

theorem full_eq_finite_add_error (order : Fin 3) (w : ℂ) (y : ℝ) :
    full order w y = finitePart order w y + error order w y := by unfold error; ring

end
end Erdos513.ThetaAngularJets
