/-
Positive finite Fourier kernels for the bilateral limit passage in Section11
of Howe--Huffman--Kohlmeyer--Kruer, Hexagon2611.00583v1.
The kernel is a normalized squared geometric sum. Its positivity and exact
unit integral are proved here, rather than assumed as an approximation theorem.
Prepared with AI assistance; the imported Tomar integration conventions retain
their Apache2.0 attribution.
-/
import Erdos513.AnalyticTransport
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Analysis.Asymptotics.SpecificAsymptotics

namespace Erdos513.Fejer

open Complex MeasureTheory intervalIntegral Filter
open scoped Real Topology

noncomputable section

def character (k : ℤ) (x : ℝ) : ℂ := Complex.exp ((k:ℂ)*(x:ℂ)*I)

@[simp] theorem character_zero (x : ℝ) : character 0 x=1 := by simp [character]

theorem character_add (k l : ℤ) (x : ℝ) :
    character (k+l) x=character k x*character l x := by
  simp only [character,Int.cast_add,add_mul,Complex.exp_add]

theorem character_sub (k l : ℤ) (x : ℝ) :
    character (k-l) x=character k x*star (character l x) := by
  simp only [character,Int.cast_sub,sub_mul,Complex.exp_sub,div_eq_mul_inv]
  congr 1
  rw [← Complex.exp_neg]
  change Complex.exp (-((l:ℂ)*(x:ℂ)*I))=(starRingEnd ℂ) (Complex.exp ((l:ℂ)*(x:ℂ)*I))
  rw [← Complex.exp_conj]
  congr 1
  simp

@[simp] theorem norm_character (k : ℤ) (x : ℝ) : ‖character k x‖=1 := by
  simp [character,Complex.norm_exp]

theorem continuous_character (k : ℤ) : Continuous (character k) := by
  unfold character
  fun_prop

theorem periodic_character (k : ℤ) : Function.Periodic (character k) (2*π) := by
  intro x
  have he : (k:ℂ)*((x+2*π:ℝ):ℂ)*I=
      (k:ℂ)*(x:ℂ)*I+(k:ℂ)*(2*π*I) := by push_cast; ring
  simp only [character,he,Complex.exp_add,Complex.exp_int_mul_two_pi_mul_I,mul_one]

theorem integral_character (k : ℤ) :
    (∫ x in (0:ℝ)..2*π, character k x)=if k=0 then (2*π:ℂ) else 0 := by
  by_cases hk : k=0
  · simp [hk,character,smul_eq_mul]
  · have hc : (k:ℂ)*I≠0 := mul_ne_zero (by exact_mod_cast hk) I_ne_zero
    have he : (fun x : ℝ => character k x)=fun x : ℝ => Complex.exp (((k:ℂ)*I)*x) := by
      funext x
      unfold character
      congr 1
      ring
    rw [he,integral_exp_mul_complex hc]
    have he' : ((k:ℂ)*I)*((2*π:ℝ):ℂ)=(k:ℂ)*(2*π*I) := by push_cast; ring
    rw [he',Complex.exp_int_mul_two_pi_mul_I]
    simp [hk]

def geometric (N : ℕ) (x : ℝ) : ℂ := ∑ j ∈ Finset.range N, character (j:ℤ) x

def kernel (N : ℕ) (x : ℝ) : ℂ :=
  (N:ℂ)⁻¹*∑ i ∈ Finset.range N, ∑ j ∈ Finset.range N, character ((i:ℤ)-j) x

theorem kernel_eq_normSq (N : ℕ) (x : ℝ) :
    kernel N x=((N:ℝ)⁻¹*Complex.normSq (geometric N x):ℝ) := by
  simp only [kernel,character_sub,← Finset.mul_sum,← Finset.sum_mul,
    ← Complex.mul_conj,geometric,Complex.ofReal_mul,Complex.ofReal_inv,
    Complex.ofReal_natCast]
  simp

theorem kernel_eq_norm (N : ℕ) (x : ℝ) : kernel N x=(‖kernel N x‖:ℂ) := by
  rw [kernel_eq_normSq,Complex.norm_real,Real.norm_eq_abs,
    abs_of_nonneg (mul_nonneg (inv_nonneg.mpr (Nat.cast_nonneg N)) (Complex.normSq_nonneg _))]

theorem continuous_kernel (N : ℕ) : Continuous (kernel N) := by
  unfold kernel
  exact continuous_const.mul (continuous_finsetSum (Finset.range N) fun i _ =>
    continuous_finsetSum (Finset.range N) fun j _ => continuous_character _)

theorem periodic_kernel (N : ℕ) : Function.Periodic (kernel N) (2*π) := by
  intro x
  simp only [kernel,periodic_character _ x]

theorem integral_kernel (N : ℕ) (hN : N≠0) :
    (∫ x in (0:ℝ)..2*π, kernel N x)=(2*π:ℂ) := by
  have hi (i j : ℕ) : IntervalIntegrable (character ((i:ℤ)-j)) volume 0 (2*π) :=
    (continuous_character _).intervalIntegrable _ _
  simp only [kernel]
  rw [intervalIntegral.integral_const_mul,intervalIntegral.integral_finsetSum]
  · simp_rw [intervalIntegral.integral_finsetSum (fun j _ => hi _ j),integral_character]
    have he (i j : ℕ) : ((i:ℤ)-j=0) ↔ i=j := by omega
    simp_rw [he]
    simp only [Finset.sum_ite_eq,Finset.mem_range]
    have hs : (∑ i ∈ Finset.range N, if i<N then (2*π:ℂ) else 0)=
        (N:ℂ)*(2*π) := by
      rw [Finset.sum_congr rfl (fun i hi => if_pos (Finset.mem_range.mp hi))]
      simp
    rw [hs,← mul_assoc,inv_mul_cancel₀ (by exact_mod_cast hN),one_mul]
  · intro i _
    exact (continuous_finsetSum (Finset.range N) fun j _ =>
      continuous_character ((i:ℤ)-j)).intervalIntegrable _ _

theorem l1_kernel (N : ℕ) (hN : N≠0) : Mt51a.l1 (kernel N)=1 := by
  have h := integral_kernel N hN
  conv_lhs at h =>
    arg 1
    ext x
    rw [kernel_eq_norm]
  rw [intervalIntegral.integral_ofReal] at h
  have hr := congrArg Complex.re h
  norm_num only [Complex.ofReal_re,Complex.mul_re,Complex.ofReal_im,mul_zero,sub_zero] at hr
  unfold Mt51a.l1
  rw [hr]
  exact inv_mul_cancel₀ (by positivity)

theorem l1_kernel_shift (N : ℕ) (hN : N≠0) (x : ℝ) :
    Mt51a.l1 (fun θ => kernel N (θ-x))=1 := by
  rw [Mt51a.l1_comp_sub (periodic_kernel N),l1_kernel N hN]

end
end Erdos513.Fejer
