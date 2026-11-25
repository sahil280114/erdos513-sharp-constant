/-
Normalized finite cyclic Fourier identities for the Section 12 comparison in
Howe--Huffman--Kohlmeyer--Kruer, Hexagon 2611.00583v1.
The transform is the actual Mathlib discrete Fourier transform. No frequency
is excluded: period one, zero and self-opposite frequencies, and repeated
shifts are included.
New formalization prepared with AI assistance, November 2026.
Released under the Apache License 2.0.
-/
import Erdos513.CyclicMoments
import Mathlib.Analysis.Fourier.ZMod

namespace Erdos513.CyclicFourier

open Complex
open scoped BigOperators
local notation "cj" => (starRingEnd ℂ)

variable {N : ℕ} [NeZero N]

/-- The normalized negative-exponent Fourier coefficient. -/
noncomputable def coefficient (v : ZMod N → ℂ) (ω : ZMod N) : ℂ :=
  (N:ℂ)⁻¹ * ZMod.dft v ω

noncomputable def mean (v : ZMod N → ℂ) : ℂ := (N:ℂ)⁻¹ * ∑ k, v k

noncomputable def realMean (v : ZMod N → ℝ) : ℝ := (N:ℝ)⁻¹ * ∑ k, v k

def shift (v : ZMod N → ℂ) (r : ZMod N) (k : ZMod N) : ℂ := v (k+r)

theorem coefficient_apply (v : ZMod N → ℂ) (ω : ZMod N) :
    coefficient v ω = (N:ℂ)⁻¹ * ∑ k, ZMod.stdAddChar (-(k*ω))*v k := by
  simp only [coefficient,ZMod.dft_apply,smul_eq_mul]

@[simp] theorem coefficient_zero (v : ZMod N → ℂ) : coefficient v 0 = mean v := by
  simp only [coefficient,ZMod.dft_apply_zero,mean]

@[simp] theorem mean_ofReal (v : ZMod N → ℝ) :
    mean (fun k => (v k:ℂ)) = (realMean v:ℂ) := by
  simp only [mean,realMean,ofReal_mul,ofReal_inv,ofReal_natCast,ofReal_sum]

theorem mean_sum {ι : Type*} [Fintype ι] (v : ι → ZMod N → ℂ) :
    mean (fun k => ∑ i, v i k) = ∑ i, mean (v i) := by
  simp only [mean,Finset.mul_sum]
  rw [Finset.sum_comm]

theorem mean_const_mul (a : ℂ) (v : ZMod N → ℂ) :
    mean (fun k => a*v k) = a*mean v := by
  simp only [mean,← Finset.mul_sum]
  ring

theorem mean_add (v w : ZMod N → ℂ) :
    mean (fun k => v k+w k) = mean v+mean w := by
  simp only [mean,Finset.sum_add_distrib,mul_add]

/-- Actual Fourier inversion in the normalized convention. -/
theorem inversion (v : ZMod N → ℂ) (k : ZMod N) :
    (∑ ω, coefficient v ω*ZMod.stdAddChar (ω*k)) = v k := by
  have h : ZMod.dft.symm (ZMod.dft v) k = v k := by
    rw [LinearEquiv.symm_apply_apply]
  rw [ZMod.invDFT_apply] at h
  simp only [smul_eq_mul] at h
  calc
    _ = (N:ℂ)⁻¹ * ∑ ω, ZMod.stdAddChar (ω*k)*ZMod.dft v ω := by
      rw [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro ω _
      dsimp only [coefficient]
      ring
    _ = v k := h

/-- Shift by `r` has multiplier `χ(rω)`, with no restriction on either index. -/
theorem coefficient_shift (v : ZMod N → ℂ) (r ω : ZMod N) :
    coefficient (shift v r) ω = ZMod.stdAddChar (r*ω)*coefficient v ω := by
  have hs : (∑ k : ZMod N, ZMod.stdAddChar (-(k*ω))*v (k+r)) =
      ∑ k : ZMod N, ZMod.stdAddChar (-((k-r)*ω))*v k := by
    apply Fintype.sum_equiv (Equiv.addRight r)
    intro k
    simp
  rw [coefficient_apply,coefficient_apply]
  change (N:ℂ)⁻¹*(∑ k : ZMod N, ZMod.stdAddChar (-(k*ω))*v (k+r)) = _
  rw [hs]
  have he (k : ZMod N) : -((k-r)*ω) = r*ω+(-(k*ω)) := by ring
  simp_rw [he,AddChar.map_add_eq_mul]
  simp only [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro k _
  ring

theorem coefficient_add (v w : ZMod N → ℂ) (ω : ZMod N) :
    coefficient (fun k => v k+w k) ω = coefficient v ω+coefficient w ω := by
  simp only [coefficient_apply,mul_add,Finset.sum_add_distrib]

theorem coefficient_const_mul (a : ℂ) (v : ZMod N → ℂ) (ω : ZMod N) :
    coefficient (fun k => a*v k) ω = a*coefficient v ω := by
  simp only [coefficient_apply,Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro k _
  ring

theorem coefficient_conj (v : ZMod N → ℂ) (ω : ZMod N) :
    coefficient (fun k => cj (v k)) ω = cj (coefficient v (-ω)) := by
  simp only [coefficient_apply,mul_neg,neg_neg,map_mul,map_inv₀,map_natCast,map_sum]
  congr 1
  apply Finset.sum_congr rfl
  intro k _
  rw [← AddChar.map_neg_eq_conj]

/-- Mean pairing with a positive character extracts the opposite coefficient. -/
theorem mean_mul_character (v : ZMod N → ℂ) (ω : ZMod N) :
    mean (fun k => v k*ZMod.stdAddChar (ω*k)) = coefficient v (-ω) := by
  rw [mean,coefficient_apply]
  congr 1
  apply Finset.sum_congr rfl
  intro k _
  simp only [mul_neg,neg_neg]
  rw [mul_comm k ω,mul_comm]

/-- Bilinear Parseval pairs opposite frequencies, before any conjugation. -/
theorem mean_mul (v w : ZMod N → ℂ) :
    mean (fun k => v k*w k) = ∑ ω, coefficient v (-ω)*coefficient w ω := by
  calc
    _ = mean (fun k => ∑ ω, coefficient w ω*(v k*ZMod.stdAddChar (ω*k))) := by
      congr 1
      funext k
      rw [← inversion w k,Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro ω _
      ring
    _ = ∑ ω, coefficient w ω*mean (fun k => v k*ZMod.stdAddChar (ω*k)) := by
      rw [mean_sum]
      simp_rw [mean_const_mul]
    _ = _ := by
      simp_rw [mean_mul_character]
      apply Finset.sum_congr rfl
      intro ω _
      ring

/-- Sesquilinear Parseval with the exact normalized spatial mean. -/
theorem mean_conj_mul (v w : ZMod N → ℂ) :
    mean (fun k => cj (v k)*w k) = ∑ ω, cj (coefficient v ω)*coefficient w ω := by
  rw [mean_mul]
  simp only [coefficient_conj,neg_neg]

/-- Parseval for the actual squared magnitudes. -/
theorem parseval_normSq (v : ZMod N → ℂ) :
    realMean (fun k => normSq (v k)) = ∑ ω, normSq (coefficient v ω) := by
  have h := mean_conj_mul v v
  simp_rw [← normSq_eq_conj_mul_self] at h
  rw [mean_ofReal] at h
  exact_mod_cast h

theorem parseval (v : ZMod N → ℂ) :
    (N:ℝ)⁻¹*(∑ k, ‖v k‖^2) = ∑ ω, ‖coefficient v ω‖^2 := by
  simpa only [realMean,normSq_eq_norm_sq] using parseval_normSq v

/-- Exact opposite-frequency formula for a shifted bilinear product. -/
theorem mean_mul_shift (v w : ZMod N → ℂ) (r : ZMod N) :
    mean (fun k => v k*w (k+r)) =
      ∑ ω, coefficient v (-ω)*coefficient w ω*ZMod.stdAddChar (r*ω) := by
  change mean (fun k => v k*shift w r k) = _
  rw [mean_mul]
  simp_rw [coefficient_shift]
  apply Finset.sum_congr rfl
  intro ω _
  ring

theorem real_coefficient_neg (v : ZMod N → ℝ) (ω : ZMod N) :
    coefficient (fun k => (v k:ℂ)) (-ω) = cj (coefficient (fun k => (v k:ℂ)) ω) := by
  have h := coefficient_conj (fun k => (v k:ℂ)) (-ω)
  simpa using h

/-- Symmetrizing opposite frequencies remains valid at self-opposite modes. -/
theorem opposite_pair_sum (v : ZMod N → ℂ) (r : ZMod N) :
    (∑ ω, coefficient v (-ω)*coefficient v ω*ZMod.stdAddChar (r*ω)) =
      ∑ ω, coefficient v (-ω)*coefficient v ω*ZMod.stdAddChar (-(r*ω)) := by
  apply Fintype.sum_equiv (Equiv.neg _)
  intro ω
  simp only [Equiv.neg_apply,neg_neg,mul_neg]
  ring

/-- The quadratic product mean pairs opposite frequencies with the real
character, the exact finite counterpart of the cosine multiplier. -/
theorem mean_self_mul_shift_cosine (v : ZMod N → ℂ) (r : ZMod N) :
    mean (fun k => v k*v (k+r)) =
      ∑ ω, coefficient v (-ω)*coefficient v ω*((ZMod.stdAddChar (r*ω)).re:ℂ) := by
  have he := opposite_pair_sum v r
  have hc (ω : ZMod N) :
      (ZMod.stdAddChar (r*ω)+ZMod.stdAddChar (-(r*ω)))/2 =
        ((ZMod.stdAddChar (r*ω)).re:ℂ) := by
    rw [AddChar.map_neg_eq_conj,Complex.add_conj]
    push_cast
    ring
  calc
    _ = ((∑ ω, coefficient v (-ω)*coefficient v ω*ZMod.stdAddChar (r*ω))+
        (∑ ω, coefficient v (-ω)*coefficient v ω*ZMod.stdAddChar (-(r*ω))))/2 := by
      rw [mean_mul_shift,← he]
      ring
    _ = ∑ ω, coefficient v (-ω)*coefficient v ω*
        ((ZMod.stdAddChar (r*ω)+ZMod.stdAddChar (-(r*ω)))/2) := by
      rw [← Finset.sum_add_distrib,Finset.sum_div]
      apply Finset.sum_congr rfl
      intro ω _
      ring
    _ = _ := by simp_rw [hc]

theorem coefficient_sum {ι : Type*} [Fintype ι] (v : ι → ZMod N → ℂ) (ω : ZMod N) :
    coefficient (fun k => ∑ i, v i k) ω = ∑ i, coefficient (v i) ω := by
  simp only [coefficient_apply,Finset.mul_sum]
  rw [Finset.sum_comm]

/-- Taking a real part couples opposite Fourier frequencies exactly. -/
theorem coefficient_realPart (v : ZMod N → ℂ) (ω : ZMod N) :
    coefficient (fun k => ((v k).re:ℂ)) ω =
      (coefficient v ω+cj (coefficient v (-ω)))/2 := by
  have he : (fun k => ((v k).re:ℂ)) = fun k => (1/2:ℂ)*(v k+cj (v k)) := by
    funext k
    rw [Complex.add_conj]
    push_cast
    ring
  rw [he,coefficient_const_mul,coefficient_add,coefficient_conj]
  ring

section FiniteOperators

variable {ι : Type*} [Fintype ι]

/-- A finite linear combination of cyclic shifts. The shift map need not be
injective, so repeated shifts and collapsed small periods are included. -/
noncomputable def applyShifts (a : ι → ℂ) (r : ι → ZMod N) (v : ZMod N → ℂ)
    (k : ZMod N) : ℂ := ∑ i, a i*v (k+r i)

noncomputable def shiftSymbol (a : ι → ℂ) (r : ι → ZMod N) (ω : ZMod N) : ℂ :=
  ∑ i, a i*ZMod.stdAddChar (r i*ω)

/-- Exact diagonalization of the actual finite-shift operator. -/
theorem coefficient_applyShifts (a : ι → ℂ) (r : ι → ZMod N)
    (v : ZMod N → ℂ) (ω : ZMod N) :
    coefficient (applyShifts a r v) ω = shiftSymbol a r ω*coefficient v ω := by
  change coefficient (fun k => ∑ i, a i*v (k+r i)) ω = _
  rw [coefficient_sum]
  simp_rw [coefficient_const_mul]
  change (∑ i, a i*coefficient (shift v (r i)) ω) = _
  simp_rw [coefficient_shift]
  simp only [shiftSymbol,Finset.sum_mul]
  apply Finset.sum_congr rfl
  intro i _
  ring

/-- Parseval for the actual finite-shift operator, with its computed symbol. -/
theorem parseval_applyShifts (a : ι → ℂ) (r : ι → ZMod N) (v : ZMod N → ℂ) :
    realMean (fun k => normSq (applyShifts a r v k)) =
      ∑ ω, normSq (shiftSymbol a r ω)*normSq (coefficient v ω) := by
  rw [parseval_normSq]
  simp_rw [coefficient_applyShifts,normSq_mul]

theorem coefficient_realPart_applyShifts (a : ι → ℂ) (r : ι → ZMod N)
    (v : ZMod N → ℂ) (ω : ZMod N) :
    coefficient (fun k => ((applyShifts a r v k).re:ℂ)) ω =
      (shiftSymbol a r ω*coefficient v ω+
        cj (shiftSymbol a r (-ω)*coefficient v (-ω)))/2 := by
  rw [coefficient_realPart,coefficient_applyShifts,coefficient_applyShifts]

end FiniteOperators

end Erdos513.CyclicFourier
