/-
Shared tools for the cyclic estimates of the Section 9 peak models:
homogenisation of a normalised three-component mean bound and elementary
identities for the standard additive character.
Original mathematics: Will Howe, Grant Huffman, Jensen Kohlmeyer, Liam Kruer,
Hexagon 2611.00583v1, Section 8.1. Reused Lean foundations: Tejasvi Singh
Tomar (Apache-2.0). New formalization prepared with AI assistance.
-/
import Erdos513.CyclicSparseMoments

namespace Erdos513.CyclicPeakBasic

open Complex
local notation "cj" => (starRingEnd ℂ)

section Homogeneous

variable {ι : Type*} [Fintype ι]

/-- A normalised mean bound whose loss is quadratic in the squared magnitudes
extends to all amplitudes, including the zero vector. -/
theorem homogenize_three (w : ι → ℝ) (α β γ : ι → ℂ) (Q : ℝ → ℝ → ℝ → ℝ)
    (hQ : ∀ s X Y Z : ℝ, Q (X/s) (Y/s) (Z/s) = Q X Y Z/s^2)
    (h : ∀ p q t : ℂ, normSq p+normSq q+normSq t = 1 →
      (∑ j, w j*‖p*α j+q*β j+t*γ j‖) ≤ 1-Q (normSq p) (normSq q) (normSq t))
    (p q t : ℂ) :
    (∑ j, w j*‖p*α j+q*β j+t*γ j‖) ≤
      Real.sqrt (normSq p+normSq q+normSq t)-
        Q (normSq p) (normSq q) (normSq t)/(Real.sqrt (normSq p+normSq q+normSq t))^3 := by
  let A := Real.sqrt (normSq p+normSq q+normSq t)
  change (∑ j, w j*‖p*α j+q*β j+t*γ j‖) ≤ A-Q (normSq p) (normSq q) (normSq t)/A^3
  have hA0le : 0 ≤ A := Real.sqrt_nonneg _
  have hA2 : A^2 = normSq p+normSq q+normSq t :=
    Real.sq_sqrt (add_nonneg (add_nonneg (normSq_nonneg p) (normSq_nonneg q)) (normSq_nonneg t))
  by_cases hA0 : A = 0
  · have hp : normSq p = 0 := by nlinarith [normSq_nonneg p,normSq_nonneg q,normSq_nonneg t]
    have hq : normSq q = 0 := by nlinarith [normSq_nonneg p,normSq_nonneg q,normSq_nonneg t]
    have ht : normSq t = 0 := by nlinarith [normSq_nonneg p,normSq_nonneg q,normSq_nonneg t]
    have hp0 := normSq_eq_zero.mp hp
    have hq0 := normSq_eq_zero.mp hq
    have ht0 := normSq_eq_zero.mp ht
    simp [hp0,hq0,ht0,hA0]
  · have hAp : 0 < A := lt_of_le_of_ne hA0le (Ne.symm hA0)
    have hAC : (A:ℂ) ≠ 0 := by exact_mod_cast hA0
    let p' := p/(A:ℂ)
    let q' := q/(A:ℂ)
    let t' := t/(A:ℂ)
    have hnormA : normSq (A:ℂ) = A^2 := by rw [normSq_ofReal]; ring
    have hp' : normSq p' = normSq p/A^2 := by simp only [p',normSq_div,hnormA]
    have hq' : normSq q' = normSq q/A^2 := by simp only [q',normSq_div,hnormA]
    have ht' : normSq t' = normSq t/A^2 := by simp only [t',normSq_div,hnormA]
    have hsum : normSq p'+normSq q'+normSq t' = 1 := by
      rw [hp',hq',ht',← add_div,← add_div,← hA2]
      exact div_self (pow_ne_zero _ hA0)
    have hh := h p' q' t' hsum
    have hpoint (j : ι) : ‖p'*α j+q'*β j+t'*γ j‖ = ‖p*α j+q*β j+t*γ j‖/A := by
      have he : p'*α j+q'*β j+t'*γ j = (p*α j+q*β j+t*γ j)/(A:ℂ) := by
        dsimp only [p',q',t']
        field_simp
      rw [he,norm_div,Complex.norm_real,Real.norm_eq_abs,abs_of_pos hAp]
    have hs : (∑ j, w j*‖p*α j+q*β j+t*γ j‖)/A ≤
        1-Q (normSq p) (normSq q) (normSq t)/(A^2)^2 := by
      have hl : (∑ j, w j*‖p'*α j+q'*β j+t'*γ j‖) = (∑ j, w j*‖p*α j+q*β j+t*γ j‖)/A := by
        rw [Finset.sum_div]
        apply Finset.sum_congr rfl
        intro j _
        rw [hpoint j,mul_div_assoc]
      rw [hl,hp',hq',ht',hQ] at hh
      exact hh
    have hfin : (1-Q (normSq p) (normSq q) (normSq t)/(A^2)^2)*A =
        A-Q (normSq p) (normSq q) (normSq t)/A^3 := by
      have hA3 : A^3 ≠ 0 := pow_ne_zero _ hA0
      have hA4 : (A^2)^2 ≠ 0 := pow_ne_zero _ (pow_ne_zero _ hA0)
      rw [sub_mul,one_mul,div_mul_eq_mul_div]
      congr 1
      rw [div_eq_div_iff hA4 hA3]
      ring
    calc
      _ ≤ (1-Q (normSq p) (normSq q) (normSq t)/(A^2)^2)*A := (div_le_iff₀ hAp).1 hs
      _ = _ := hfin

end Homogeneous

section Characters

variable {N : ℕ} [NeZero N]

/-- A nontrivial standard character sums to zero. -/
theorem sum_stdAddChar_mul_eq_zero (r : ZMod N) (hr : r ≠ 0) :
    ∑ j : ZMod N, ZMod.stdAddChar (r*j) = 0 := by
  have h := AddChar.sum_eq_zero_of_ne_one (ZMod.isPrimitive_stdAddChar N hr)
  simpa only [AddChar.mulShift_apply] using h

theorem norm_stdAddChar (x : ZMod N) : ‖ZMod.stdAddChar x‖ = 1 := by
  rw [ZMod.stdAddChar_apply,Circle.norm_coe]

theorem conj_stdAddChar (x : ZMod N) : cj (ZMod.stdAddChar x) = ZMod.stdAddChar (-x) := by
  rw [CyclicSparseMoments.conj_eq_inv_of_normSq_eq_one (CyclicMoments.normSq_stdAddChar x),
    AddChar.map_neg_eq_inv]

theorem stdAddChar_pow_mul_pow (u v j : ZMod N) (k l : ℕ) :
    (ZMod.stdAddChar (u*j))^k*(ZMod.stdAddChar (v*j))^l =
      ZMod.stdAddChar (((k:ZMod N)*u+(l:ZMod N)*v)*j) := by
  rw [← AddChar.map_nsmul_eq_pow,← AddChar.map_nsmul_eq_pow,← AddChar.map_add_eq_mul]
  congr 1
  simp only [nsmul_eq_mul]
  ring

theorem conj_stdAddChar_pow_mul_pow (u v j : ZMod N) (k l : ℕ) :
    (cj (ZMod.stdAddChar (u*j)))^k*(ZMod.stdAddChar (v*j))^l =
      ZMod.stdAddChar ((-(k:ZMod N)*u+(l:ZMod N)*v)*j) := by
  rw [conj_stdAddChar,← AddChar.map_nsmul_eq_pow,← AddChar.map_nsmul_eq_pow,
    ← AddChar.map_add_eq_mul]
  congr 1
  simp only [nsmul_eq_mul]
  ring

/-- Removing the common character of a translated residue triple. -/
theorem norm_translated_three (r0 u v j : ZMod N) (p q t : ℂ) :
    ‖p*ZMod.stdAddChar (r0*j)+q*ZMod.stdAddChar ((r0+u)*j)+t*ZMod.stdAddChar ((r0+v)*j)‖ =
      ‖p+q*ZMod.stdAddChar (u*j)+t*ZMod.stdAddChar (v*j)‖ := by
  have hfactor : p*ZMod.stdAddChar (r0*j)+q*ZMod.stdAddChar ((r0+u)*j)+
      t*ZMod.stdAddChar ((r0+v)*j) =
      ZMod.stdAddChar (r0*j)*(p+q*ZMod.stdAddChar (u*j)+t*ZMod.stdAddChar (v*j)) := by
    simp only [add_mul,AddChar.map_add_eq_mul]
    ring
  rw [hfactor,norm_mul,norm_stdAddChar,one_mul]

end Characters

end Erdos513.CyclicPeakBasic
