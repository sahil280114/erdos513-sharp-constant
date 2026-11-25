/-
The exact second-order cyclic frequency polynomial in Section 12 of
Howe--Huffman--Kohlmeyer--Kruer, Hexagon2611.00583v1.
New formalization prepared with AI assistance, November 2026.
Released under the Apache License 2.0.
-/
import Erdos513.CyclicFourierSpectral
import Erdos513.ProductQuadratic
import Mathlib.Data.Nat.Choose.Cast

namespace Erdos513.CyclicFourier

open Complex
open scoped BigOperators
local notation "cj" => (starRingEnd ℂ)

theorem triangular_sum_succ (f : ℕ → ℕ → ℝ) (n : ℕ) :
    (∑ r ∈ Finset.range (n+1), ∑ s ∈ Finset.Ico (r+1) (n+1), f r s) =
      (∑ r ∈ Finset.range n, ∑ s ∈ Finset.Ico (r+1) n, f r s)+
        ∑ r ∈ Finset.range n, f r n := by
  rw [Finset.sum_range_succ]
  simp only [Finset.Ico_self,Finset.sum_empty,add_zero]
  rw [← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro r hr
  exact Finset.sum_Ico_succ_top (by have h := Finset.mem_range.mp hr; omega : r+1 ≤ n) (f r)

/-- Finite complex Parseval expansion into diagonal and strictly ordered pairs. -/
theorem normSq_sum_range_pairs (z : ℕ → ℂ) (n : ℕ) :
    normSq (∑ r ∈ Finset.range n, z r) =
      (∑ r ∈ Finset.range n, normSq (z r))+
        2*(∑ r ∈ Finset.range n, ∑ s ∈ Finset.Ico (r+1) n, (cj (z r)*z s).re) := by
  induction n with
  | zero => simp
  | succ n ih =>
      have hcross : (cj (∑ r ∈ Finset.range n, z r)*z n).re =
          ∑ r ∈ Finset.range n, (cj (z r)*z n).re := by
        simp [map_sum,Finset.sum_mul]
      have hadd : normSq ((∑ r ∈ Finset.range n, z r)+z n) =
          normSq (∑ r ∈ Finset.range n, z r)+normSq (z n)+
            2*(cj (∑ r ∈ Finset.range n, z r)*z n).re := by
        simpa using CyclicMoments.normSq_two_term (∑ r ∈ Finset.range n, z r) (z n) 1 (by norm_num)
      rw [Finset.sum_range_succ,hadd,ih,hcross,Finset.sum_range_succ,triangular_sum_succ]
      ring

variable {N : ℕ} [NeZero N]

theorem character_conj_product (r s : ℕ) (hrs : r ≤ s) (ω : ZMod N) :
    cj (ZMod.stdAddChar ((r:ZMod N)*ω))*ZMod.stdAddChar ((s:ZMod N)*ω) =
      ZMod.stdAddChar (((s-r:ℕ):ZMod N)*ω) := by
  rw [← AddChar.map_neg_eq_conj,← AddChar.map_add_eq_mul]
  congr 1
  rw [Nat.cast_sub hrs]
  ring

/-- The `K_n` polynomial is exactly half the squared weighted-character
multiplier minus its diagonal multiplicity. -/
theorem kCoeff_eq_weighted_character_square (n : ℕ) (ω : ZMod N) :
    2*SpectralPolynomials.kCoeff n (ZMod.stdAddChar ω).re =
      normSq (∑ r ∈ Finset.range n, ((n-r:ℕ):ℂ)*ZMod.stdAddChar ((r:ZMod N)*ω))-
        (Theta.triangular n:ℝ) := by
  let z : ℕ → ℂ := fun r => ((n-r:ℕ):ℂ)*ZMod.stdAddChar ((r:ZMod N)*ω)
  have hdiag (r : ℕ) : normSq (z r) = ((n-r:ℕ):ℝ)^2 := by
    simp only [z,normSq_mul,CyclicMoments.normSq_stdAddChar,mul_one]
    simp [Complex.normSq_apply,pow_two]
  have hcross (r s : ℕ) (hrs : r ≤ s) : (cj (z r)*z s).re =
      ((n-r:ℕ):ℝ)*((n-s:ℕ):ℝ)*SpectralPolynomials.chebyshev (s-r) (ZMod.stdAddChar ω).re := by
    have hchar := character_conj_product r s hrs ω
    have he : cj (z r)*z s =
        (((n-r:ℕ):ℂ)*((n-s:ℕ):ℂ))*ZMod.stdAddChar (((s-r:ℕ):ZMod N)*ω) := by
      simp only [z,map_mul,map_natCast]
      rw [← hchar]
      ring
    rw [he,chebyshev_character]
    simp
  have hsumdiag : (∑ r ∈ Finset.range n, ((n-r:ℕ):ℝ)^2) =
      2*(∑ r ∈ Finset.range n, ((n-r).choose 2:ℝ))+(Theta.triangular n:ℝ) := by
    calc
      _ = ∑ r ∈ Finset.range n, (2*((n-r).choose 2:ℝ)+((n-r:ℕ):ℝ)) := by
        apply Finset.sum_congr rfl
        intro r _
        rw [Nat.cast_choose_two]
        ring
      _ = 2*(∑ r ∈ Finset.range n, ((n-r).choose 2:ℝ))+
          ∑ r ∈ Finset.range n, ((n-r:ℕ):ℝ) := by
        rw [Finset.sum_add_distrib,← Finset.mul_sum]
      _ = _ := by
        congr 1
        exact_mod_cast CurvatureProfiles.sum_weights n
  have h := normSq_sum_range_pairs z n
  simp_rw [hdiag] at h
  have hpairs : (∑ r ∈ Finset.range n, ∑ s ∈ Finset.Ico (r+1) n, (cj (z r)*z s).re) =
      ∑ r ∈ Finset.range n, ∑ s ∈ Finset.Ico (r+1) n,
        ((n-r:ℕ):ℝ)*((n-s:ℕ):ℝ)*SpectralPolynomials.chebyshev (s-r) (ZMod.stdAddChar ω).re := by
    apply Finset.sum_congr rfl
    intro r _
    apply Finset.sum_congr rfl
    intro s hs
    exact hcross r s (by have h := (Finset.mem_Ico.mp hs).1; omega)
  rw [hpairs,hsumdiag] at h
  change 2*SpectralPolynomials.kCoeff n (ZMod.stdAddChar ω).re = normSq (∑ r ∈ Finset.range n, z r)-_
  rw [h,SpectralPolynomials.kCoeff]
  ring

end Erdos513.CyclicFourier
