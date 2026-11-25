/-
Real-component quadratic identities for the actual cyclic Fourier transform.
These are the finite algebra and Parseval bridges used in Section 12 of
Howe--Huffman--Kohlmeyer--Kruer, Hexagon 2611.00583v1.
New formalization prepared with AI assistance, November 2026.
Released under the Apache License 2.0.
-/
import Erdos513.CyclicFourier
import Erdos513.ScalarComparison

namespace Erdos513.CyclicFourier

open Complex
open scoped BigOperators
local notation "cj" => (starRingEnd ℂ)

variable {N : ℕ} [NeZero N]

theorem normSq_add_I_pair (a b : ℂ) :
    normSq (a+Complex.I*b)+normSq (cj a+Complex.I*cj b) =
      2*(normSq a+normSq b) := by
  simp only [normSq_apply,add_re,add_im,mul_re,mul_im,I_re,I_im,
    conj_re,conj_im,zero_mul,one_mul,zero_sub,zero_add]
  ring

/-- An even real frequency weight cancels the mixed real/imaginary component
energy by pairing opposite frequencies. Self-opposite modes are included. -/
theorem even_weight_real_component_energy (x y : ZMod N → ℝ) (E : ZMod N → ℝ)
    (hE : ∀ ω, E (-ω) = E ω) :
    (∑ ω, E ω*normSq (coefficient (fun k => (x k:ℂ)+Complex.I*(y k:ℂ)) ω)) =
      ∑ ω, E ω*(normSq (coefficient (fun k => (x k:ℂ)) ω)+
        normSq (coefficient (fun k => (y k:ℂ)) ω)) := by
  let a := coefficient (fun k => (x k:ℂ))
  let b := coefficient (fun k => (y k:ℂ))
  have hpoint (ω : ZMod N) :
      normSq (a ω+Complex.I*b ω)+normSq (a (-ω)+Complex.I*b (-ω)) =
        2*(normSq (a ω)+normSq (b ω)) := by
    change normSq (a ω+Complex.I*b ω)+
      normSq (coefficient (fun k => (x k:ℂ)) (-ω)+
        Complex.I*coefficient (fun k => (y k:ℂ)) (-ω)) = _
    rw [real_coefficient_neg,real_coefficient_neg]
    exact normSq_add_I_pair (a ω) (b ω)
  have hsym : (∑ ω, E ω*normSq (a (-ω)+Complex.I*b (-ω))) =
      ∑ ω, E ω*normSq (a ω+Complex.I*b ω) := by
    apply Fintype.sum_equiv (Equiv.neg _)
    intro ω
    simp only [Equiv.neg_apply,neg_neg,hE]
  have hs : (∑ ω, E ω*normSq (a ω+Complex.I*b ω))+
      (∑ ω, E ω*normSq (a (-ω)+Complex.I*b (-ω))) =
        2*∑ ω, E ω*(normSq (a ω)+normSq (b ω)) := by
    rw [← Finset.sum_add_distrib,Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro ω _
    calc
      _ = E ω*(normSq (a ω+Complex.I*b ω)+normSq (a (-ω)+Complex.I*b (-ω))) := by ring
      _ = _ := by rw [hpoint]; ring
  rw [hsym] at hs
  simp_rw [coefficient_add,coefficient_const_mul]
  change (∑ ω, E ω*normSq (a ω+Complex.I*b ω)) = ∑ ω, E ω*(normSq (a ω)+normSq (b ω))
  linarith

noncomputable def hermitianQuadratic (a b c : ℝ) (z w : ℂ) : ℝ :=
  a*normSq z+2*b*(cj z*w).re+c*normSq w

/-- A real symmetric matrix acts on the real and imaginary Fourier coordinates
as two copies of the same real quadratic form. -/
theorem hermitianQuadratic_split (a b c : ℝ) (z w : ℂ) :
    hermitianQuadratic a b c z w =
      (a*z.re^2+2*b*z.re*w.re+c*w.re^2)+
      (a*z.im^2+2*b*z.im*w.im+c*w.im^2) := by
  simp only [hermitianQuadratic,normSq_apply,mul_re,conj_re,conj_im]
  ring

theorem hermitianQuadratic_lower {a b c lower : ℝ}
    (h : ∀ x y : ℝ, lower*(x^2+y^2) ≤ a*x^2+2*b*x*y+c*y^2)
    (z w : ℂ) :
    lower*(normSq z+normSq w) ≤ hermitianQuadratic a b c z w := by
  have hr := h z.re w.re
  have hi := h z.im w.im
  rw [hermitianQuadratic_split]
  simp only [normSq_apply]
  nlinarith only [hr,hi]

/-- The certified determinant test supplies the real quadratic lower bound
needed for every complex Fourier mode. -/
theorem hermitianQuadratic_lower_of_determinant {a b c lower : ℝ}
    (ha : 0 < a-lower) (hd : 0 < (a-lower)*(c-lower)-b^2) (z w : ℂ) :
    lower*(normSq z+normSq w) ≤ hermitianQuadratic a b c z w := by
  apply hermitianQuadratic_lower
  intro x y
  by_cases hxy : x ≠ 0 ∨ y ≠ 0
  · have h := ScalarComparison.quadratic_positive ha hd hxy
    nlinarith only [h]
  · push Not at hxy
    simp [hxy.1,hxy.2]

theorem realMean_add (x y : ZMod N → ℝ) :
    realMean (fun k => x k+y k) = realMean x+realMean y := by
  simp only [realMean,Finset.sum_add_distrib,mul_add]

theorem real_pair_parseval (x y : ZMod N → ℝ) :
    realMean (fun k => (x k)^2+(y k)^2) =
      ∑ ω, (normSq (coefficient (fun k => (x k:ℂ)) ω)+
        normSq (coefficient (fun k => (y k:ℂ)) ω)) := by
  have hx := parseval_normSq (fun k => (x k:ℂ))
  have hy := parseval_normSq (fun k => (y k:ℂ))
  have hn (t : ℝ) : normSq (t:ℂ) = t^2 := by rw [normSq_ofReal]; ring
  simp only [hn] at hx hy
  rw [realMean_add,hx,hy,Finset.sum_add_distrib]

/-- A pointwise real matrix bound, applied to the actual Fourier coefficients,
controls the actual spatial mean squared size of both real components. -/
theorem spectral_quadratic_lower (x y : ZMod N → ℝ) (a b c : ZMod N → ℝ)
    (lower : ℝ)
    (h : ∀ ω u v, lower*(u^2+v^2) ≤ a ω*u^2+2*b ω*u*v+c ω*v^2) :
    lower*realMean (fun k => (x k)^2+(y k)^2) ≤
      ∑ ω, hermitianQuadratic (a ω) (b ω) (c ω)
        (coefficient (fun k => (x k:ℂ)) ω) (coefficient (fun k => (y k:ℂ)) ω) := by
  rw [real_pair_parseval,Finset.mul_sum]
  apply Finset.sum_le_sum
  intro ω _
  exact hermitianQuadratic_lower (h ω) _ _

/-- Closed matrix-entry hypotheses imply the spectral lower bound uniformly
for every positive period, including all self-opposite frequencies. -/
theorem spectral_quadratic_lower_of_determinants (x y : ZMod N → ℝ)
    (a b c : ZMod N → ℝ) (lower : ℝ)
    (ha : ∀ ω, 0 < a ω-lower)
    (hd : ∀ ω, 0 < (a ω-lower)*(c ω-lower)-(b ω)^2) :
    lower*realMean (fun k => (x k)^2+(y k)^2) ≤
      ∑ ω, hermitianQuadratic (a ω) (b ω) (c ω)
        (coefficient (fun k => (x k:ℂ)) ω) (coefficient (fun k => (y k:ℂ)) ω) := by
  rw [real_pair_parseval,Finset.mul_sum]
  apply Finset.sum_le_sum
  intro ω _
  exact hermitianQuadratic_lower_of_determinant (ha ω) (hd ω) _ _

section TwoOperators

variable {ι κ : Type*} [Fintype ι] [Fintype κ]

/-- Actual Parseval for two finite-shift operators acting on the two real
components, before any matrix rearrangement. Repeated shifts are allowed. -/
theorem parseval_two_real_operators (a : ι → ℂ) (r : ι → ZMod N)
    (b : κ → ℂ) (s : κ → ZMod N) (x y : ZMod N → ℝ) :
    realMean (fun k => normSq (applyShifts a r (fun j => (x j:ℂ)) k+
      applyShifts b s (fun j => (y j:ℂ)) k)) =
      ∑ ω, normSq (shiftSymbol a r ω*coefficient (fun k => (x k:ℂ)) ω+
        shiftSymbol b s ω*coefficient (fun k => (y k:ℂ)) ω) := by
  rw [parseval_normSq]
  simp_rw [coefficient_add,coefficient_applyShifts]

end TwoOperators

end Erdos513.CyclicFourier
