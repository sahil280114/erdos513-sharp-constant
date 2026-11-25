/- Root-of-unity mean bounds for the actual two-sided mixed test.
Section 7, Howe--Huffman--Kohlmeyer--Kruer, Hexagon2611.00583v1.
Prepared with AI assistance. -/
import Erdos513.CyclicFourier

namespace Erdos513.MixedCyclicSynthesis

open Complex CyclicFourier
open scoped BigOperators
noncomputable section

variable {D : ℕ} [NeZero D]

theorem mean_character (r : ZMod D) :
    mean (fun j => ZMod.stdAddChar (r*j))=if r=0 then 1 else 0 := by
  classical
  by_cases hr : r=0
  · simp [hr,mean,NeZero.ne D]
  · have h := AddChar.sum_eq_zero_of_ne_one (ZMod.isPrimitive_stdAddChar D hr)
    simp only [AddChar.mulShift_apply] at h
    simp only [mean,h,mul_zero,if_neg hr]

def synthesis {ι : Type*} [Fintype ι] (r : ι → ZMod D) (a : ι → ℂ) (j : ZMod D) : ℂ :=
  ∑ i, a i*ZMod.stdAddChar (r i*j)

theorem synthesis_mul_star {ι : Type*} [Fintype ι] (r : ι → ZMod D) (a : ι → ℂ) (j : ZMod D) :
    synthesis r a j*star (synthesis r a j)=
      ∑ i, ∑ l, (a i*star (a l))*ZMod.stdAddChar ((r i-r l)*j) := by
  simp only [synthesis,star_sum,Finset.sum_mul,Finset.mul_sum,star_mul]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro i _
  apply Finset.sum_congr rfl
  intro l _
  rw [sub_mul,sub_eq_add_neg,AddChar.map_add_eq_mul,AddChar.map_neg_eq_conj]
  simp only [Complex.star_def]
  ring

theorem synthesis_mean_sq {ι : Type*} [Fintype ι] (r : ι → ZMod D)
    (hr : Function.Injective r) (a : ι → ℂ) :
    realMean (fun j => ‖synthesis r a j‖^2)=∑ i, ‖a i‖^2 := by
  classical
  have he : mean (fun j => synthesis r a j*star (synthesis r a j))=
      ∑ i, (a i*star (a i)) := by
    simp only [synthesis_mul_star,mean_sum,mean_const_mul,mean_character]
    have hi (i l : ι) : (r i-r l=0)↔i=l := by
      rw [sub_eq_zero]
      exact hr.eq_iff
    simp_rw [hi]
    simp
  simp only [Complex.star_def,Complex.mul_conj,mean_ofReal,Complex.ofReal_sum] at he
  have he' := congrArg Complex.re he
  simpa only [Complex.re_sum,Complex.ofReal_re,Complex.normSq_eq_norm_sq] using he'

def meanAbs (v : ZMod D → ℂ) : ℝ := (D:ℝ)⁻¹*∑ j, ‖v j‖

theorem meanAbs_sq_le (v : ZMod D → ℂ) :
    (meanAbs v)^2≤realMean (fun j => ‖v j‖^2) := by
  have hd : (D:ℝ)≠0 := by exact_mod_cast NeZero.ne D
  have hcs : (∑ j, ‖v j‖)^2≤(D:ℝ)*(∑ j, ‖v j‖^2) := by
    simpa only [one_mul,one_pow,Finset.sum_const,Finset.card_univ,ZMod.card,nsmul_eq_mul,mul_one]
      using Finset.sum_mul_sq_le_sq_mul_sq Finset.univ (fun _ : ZMod D => (1:ℝ)) (fun j => ‖v j‖)
  unfold meanAbs realMean
  calc
    _ = ((D:ℝ)⁻¹)^2*(∑ j, ‖v j‖)^2 := by ring
    _ ≤ ((D:ℝ)⁻¹)^2*((D:ℝ)*(∑ j, ‖v j‖^2)) :=
      mul_le_mul_of_nonneg_left hcs (sq_nonneg _)
    _ = _ := by field_simp

theorem meanAbs_synthesis_le {ι : Type*} [Fintype ι] (r : ι → ZMod D)
    (hr : Function.Injective r) (a : ι → ℂ) :
    meanAbs (synthesis r a)≤Real.sqrt (∑ i, ‖a i‖^2) := by
  apply Real.le_sqrt_of_sq_le
  rw [←synthesis_mean_sq r hr a]
  exact meanAbs_sq_le _

theorem cons_injective {m : ℕ} (r : Fin m → ZMod D)
    (hr : Function.Injective r) (hz : ∀ i, r i≠0) :
    Function.Injective (Fin.cons 0 r) := by
  intro i j hij
  cases i using Fin.cases with
  | zero =>
    cases j using Fin.cases with
    | zero => rfl
    | succ j =>
      simp only [Fin.cons_zero,Fin.cons_succ] at hij
      exact False.elim (hz j hij.symm)
  | succ i =>
    cases j using Fin.cases with
    | zero =>
      simp only [Fin.cons_zero,Fin.cons_succ] at hij
      exact False.elim (hz i hij)
    | succ j =>
      simp only [Fin.cons_succ] at hij
      exact congrArg Fin.succ (hr hij)

end
end Erdos513.MixedCyclicSynthesis
