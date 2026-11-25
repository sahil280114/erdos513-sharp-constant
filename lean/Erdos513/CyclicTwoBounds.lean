/-
The order-at-least-three and order-at-least-four two-character estimates from
Section 8 of Howe--Huffman--Kohlmeyer--Kruer, Hexagon 2611.00583v1.
New formalization prepared with AI assistance, November 2026.
Released under the Apache License 2.0.
-/
import Erdos513.CyclicMoments

namespace Erdos513.CyclicTwoBounds

open Complex
local notation "cj" => (starRingEnd ℂ)

section Weighted

variable {ι : Type*} [Fintype ι]

/-- Exact low moments under cancellation of just the first two phase powers. -/
theorem weighted_low_moments (w : ι → ℝ) (φ : ι → ℂ) (a : ℂ)
    (hw1 : ∑ i, w i = 1) (hunit : ∀ i, normSq (φ i) = 1)
    (hmom : ∀ k : ℕ, 1 ≤ k → k ≤ 2 → ∑ i, (w i:ℂ)*(φ i)^k = 0) :
    (∑ i, w i*(2*(a*φ i).re)) = 0 ∧
    (∑ i, w i*(2*(a*φ i).re)^2) = 2*normSq a ∧
    (∑ i, w i*(2*(a*φ i).re)^3) = 2*∑ i, w i*((a*φ i)^3).re := by
  have h1 : ∑ i, w i*(a*φ i).re = 0 := by
    simpa using CyclicMoments.weighted_re_power_eq_zero w φ a 1 (hmom 1 (by omega) (by omega))
  have h2 := CyclicMoments.weighted_re_power_eq_zero w φ a 2 (hmom 2 (by omega) (by omega))
  have hnorm (i : ι) : normSq (a*φ i) = normSq a := by simp [normSq_mul,hunit i]
  have hlinear (d : ℝ) (g : ι → ℝ) :
      (∑ i, w i*(d*g i)) = d*∑ i, w i*g i := by
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro i _
    ring
  refine ⟨?_,?_,?_⟩
  · rw [hlinear,h1,mul_zero]
  · simp only [CyclicMoments.realPart_moment_two,hnorm,mul_add,Finset.sum_add_distrib]
    rw [hlinear,h2,← Finset.sum_mul,hw1]
    ring
  · simp only [CyclicMoments.realPart_moment_three,hnorm,mul_add,Finset.sum_add_distrib]
    rw [hlinear,hlinear,h1]
    ring

theorem weighted_cubic_real_bound (w : ι → ℝ) (φ : ι → ℂ) (a : ℂ)
    (hw : ∀ i, 0 ≤ w i) (hw1 : ∑ i, w i = 1) (hunit : ∀ i, normSq (φ i) = 1) :
    (∑ i, w i*((a*φ i)^3).re) ≤ ‖a‖^3 := by
  have hnorm (i : ι) : ‖φ i‖ = 1 := by
    have h := hunit i
    rw [Complex.normSq_eq_norm_sq] at h
    nlinarith [norm_nonneg (φ i)]
  calc
    _ ≤ ∑ i, w i*‖a‖^3 := by
      apply Finset.sum_le_sum
      intro i _
      apply mul_le_mul_of_nonneg_left _ (hw i)
      have h := Complex.re_le_norm ((a*φ i)^3)
      simpa only [norm_pow,norm_mul,hnorm i,mul_one] using h
    _ = _ := by rw [← Finset.sum_mul,hw1,one_mul]

end Weighted

theorem pair_product_norm_le_half (p q : ℂ) (hS : normSq p+normSq q = 1) :
    ‖cj p*q‖ ≤ (1/2:ℝ) := by
  rw [norm_mul,norm_conj]
  rw [Complex.normSq_eq_norm_sq,Complex.normSq_eq_norm_sq] at hS
  nlinarith [sq_nonneg (‖p‖-‖q‖)]

theorem lossFactor_half_ge : (1/10:ℝ) ≤ CyclicLoss.lossFactor (1/2) := by
  have hs0 := Real.sqrt_nonneg (1+(1/2:ℝ))
  have hs2 := Real.sq_sqrt (by norm_num : (0:ℝ) ≤ 1+1/2)
  have hs : Real.sqrt (1+(1/2:ℝ)) ≤ 49/40 := by nlinarith
  have hd : 2*(1+Real.sqrt (1+(1/2:ℝ)))^2 ≤ 10 := by nlinarith
  exact one_div_le_one_div_of_le (by positivity) hd

section WeightedBounds

variable {ι : Type*} [Fintype ι]

/-- One phase cancellation already gives the Euclidean comparison. -/
theorem weighted_two_character_euclidean_bound (w : ι → ℝ) (φ : ι → ℂ)
    (hw : ∀ i, 0 ≤ w i) (hw1 : ∑ i, w i = 1) (hunit : ∀ i, normSq (φ i) = 1)
    (hmom : ∑ i, (w i:ℂ)*φ i = 0) (p q : ℂ) (hS : normSq p+normSq q = 1) :
    (∑ i, w i*‖p+q*φ i‖) ≤ 1 := by
  let a := cj p*q
  let z : ι → ℝ := fun i => 2*(a*φ i).re
  have hzsq (i : ι) : 1+z i = normSq (p+q*φ i) := by
    rw [CyclicMoments.normSq_two_term p q (φ i) (hunit i),hS]
  have hz (i : ι) : -1 ≤ z i := by
    have h := normSq_nonneg (p+q*φ i)
    rw [← hzsq] at h
    linarith
  have hsqrt (i : ι) : Real.sqrt (1+z i) = ‖p+q*φ i‖ := by
    rw [hzsq]
    exact (Complex.norm_def _).symm
  have h1 : ∑ i, w i*(a*φ i).re = 0 := by
    simpa using CyclicMoments.weighted_re_power_eq_zero w φ a 1 (by simpa using hmom)
  have hmean : ∑ i, w i*z i = 0 := by
    calc
      _ = 2*∑ i, w i*(a*φ i).re := by
        rw [Finset.mul_sum]
        apply Finset.sum_congr rfl
        intro i _
        dsimp [z]
        ring
      _ = 0 := by rw [h1,mul_zero]
  have h := CyclicLoss.weighted_loss_nonneg w z hw hw1 hz hmean
  simp only [hsqrt] at h
  linarith

/-- The `1/5` loss requires only the first two vanishing phase moments. -/
theorem weighted_two_character_fifth_bound (w : ι → ℝ) (φ : ι → ℂ)
    (hw : ∀ i, 0 ≤ w i) (hw1 : ∑ i, w i = 1) (hunit : ∀ i, normSq (φ i) = 1)
    (hmom : ∀ k : ℕ, 1 ≤ k → k ≤ 2 → ∑ i, (w i:ℂ)*(φ i)^k = 0)
    (p q : ℂ) (hS : normSq p+normSq q = 1) :
    (∑ i, w i*‖p+q*φ i‖) ≤ 1-normSq p*normSq q/5 := by
  let a := cj p*q
  let z : ι → ℝ := fun i => 2*(a*φ i).re
  have hzsq (i : ι) : 1+z i = normSq (p+q*φ i) := by
    rw [CyclicMoments.normSq_two_term p q (φ i) (hunit i),hS]
  have hz (i : ι) : -1 ≤ z i := by
    have h := normSq_nonneg (p+q*φ i)
    rw [← hzsq] at h
    linarith
  have hsqrt (i : ι) : Real.sqrt (1+z i) = ‖p+q*φ i‖ := by
    rw [hzsq]
    exact (Complex.norm_def _).symm
  obtain ⟨h1,h2,h3⟩ := weighted_low_moments w φ a hw1 hunit hmom
  have ha : normSq a = normSq p*normSq q := by simp [a,normSq_mul,normSq_conj]
  have hbound := weighted_cubic_real_bound w φ a hw hw1 hunit
  have haHalf : ‖a‖ ≤ (1/2:ℝ) := pair_product_norm_le_half p q hS
  have hmul := mul_le_mul_of_nonneg_left haHalf (sq_nonneg ‖a‖)
  have hm : (∑ i, w i*(z i)^3) ≤ (1/2:ℝ)*(∑ i, w i*(z i)^2) := by
    change (∑ i, w i*(2*(a*φ i).re)^3) ≤ (1/2:ℝ)*(∑ i, w i*(2*(a*φ i).re)^2)
    rw [h3,h2,Complex.normSq_eq_norm_sq]
    nlinarith only [hbound,hmul]
  have hv0 : 0 ≤ ∑ i, w i*(z i)^2 := Finset.sum_nonneg (fun i _ => mul_nonneg (hw i) (sq_nonneg _))
  have hJ := CyclicLoss.weighted_jensen_loss w z hw hw1 hz h1
  have hH : (1/10:ℝ) ≤ CyclicLoss.lossFactor ((∑ i, w i*(z i)^3)/(∑ i, w i*(z i)^2)) := by
    apply lossFactor_half_ge.trans
    apply CyclicLoss.lossFactor_antitone
    by_cases hvz : ∑ i, w i*(z i)^2 = 0
    · simp [hvz]
    · exact (div_le_iff₀ (lt_of_le_of_ne hv0 (Ne.symm hvz))).2 hm
  have hL := mul_le_mul_of_nonneg_left hH hv0
  have hv : (∑ i, w i*(z i)^2) = 2*(normSq p*normSq q) := by
    simpa only [ha] using h2
  have hh := hL.trans hJ
  rw [hv] at hh
  simp only [hsqrt] at hh
  linarith

/-- A third vanishing phase moment gives the stronger `1/4` loss. -/
theorem weighted_two_character_quarter_bound (w : ι → ℝ) (φ : ι → ℂ)
    (hw : ∀ i, 0 ≤ w i) (hw1 : ∑ i, w i = 1) (hunit : ∀ i, normSq (φ i) = 1)
    (hmom : ∀ k : ℕ, 1 ≤ k → k ≤ 3 → ∑ i, (w i:ℂ)*(φ i)^k = 0)
    (p q : ℂ) (hS : normSq p+normSq q = 1) :
    (∑ i, w i*‖p+q*φ i‖) ≤ 1-normSq p*normSq q/4 := by
  let a := cj p*q
  let z : ι → ℝ := fun i => 2*(a*φ i).re
  have hzsq (i : ι) : 1+z i = normSq (p+q*φ i) := by
    rw [CyclicMoments.normSq_two_term p q (φ i) (hunit i),hS]
  have hz (i : ι) : -1 ≤ z i := by
    have h := normSq_nonneg (p+q*φ i)
    rw [← hzsq] at h
    linarith
  have hsqrt (i : ι) : Real.sqrt (1+z i) = ‖p+q*φ i‖ := by
    rw [hzsq]
    exact (Complex.norm_def _).symm
  obtain ⟨h1,h2,h3⟩ := weighted_low_moments w φ a hw1 hunit
    (fun k hk1 hk2 => hmom k hk1 (by omega))
  have hpow3 := CyclicMoments.weighted_re_power_eq_zero w φ a 3 (hmom 3 (by omega) (by omega))
  rw [hpow3,mul_zero] at h3
  have ha : normSq a = normSq p*normSq q := by simp [a,normSq_mul,normSq_conj]
  have h := CyclicLoss.weighted_cubic_loss w z hw hw1 hz h1
  change (∑ i, w i*(2*(a*φ i).re)^2)/8-(∑ i, w i*(2*(a*φ i).re)^3)/16 ≤ _ at h
  rw [h2,h3,ha] at h
  simp only [hsqrt] at h
  linarith

end WeightedBounds

section Cyclic

variable {N : ℕ} [NeZero N]

theorem uniform_moments_below_order (r : ZMod N) (m : ℕ) (hr : m+1 ≤ addOrderOf r) :
    ∀ k : ℕ, 1 ≤ k → k ≤ m →
      ∑ j : ZMod N, (((N:ℝ)⁻¹:ℝ):ℂ)*(ZMod.stdAddChar (r*j))^k = 0 := by
  intro k hk1 hkm
  rw [← Finset.mul_sum,CyclicMoments.sum_stdAddChar_pow_eq_zero r (by omega) (by omega),mul_zero]

/-- Homogeneity transfers any normalized two-character coefficient bound,
including the all-zero amplitude case. -/
theorem cyclic_two_bound_homogenize (η : ℝ) (r : ZMod N)
    (h : ∀ p q : ℂ, normSq p+normSq q = 1 →
      (∑ j : ZMod N, (N:ℝ)⁻¹*‖p+q*ZMod.stdAddChar (r*j)‖) ≤
        1-η*(normSq p*normSq q)) (p q : ℂ) :
    let A := Real.sqrt (normSq p+normSq q)
    (∑ j : ZMod N, (N:ℝ)⁻¹*‖p+q*ZMod.stdAddChar (r*j)‖) ≤
      A-η*(normSq p*normSq q)/A^3 := by
  let A := Real.sqrt (normSq p+normSq q)
  change (∑ j : ZMod N, (N:ℝ)⁻¹*‖p+q*ZMod.stdAddChar (r*j)‖) ≤
    A-η*(normSq p*normSq q)/A^3
  have hA0le : 0 ≤ A := Real.sqrt_nonneg _
  have hA2 : A^2 = normSq p+normSq q := Real.sq_sqrt (add_nonneg (normSq_nonneg p) (normSq_nonneg q))
  by_cases hA0 : A = 0
  · have hp : normSq p = 0 := by nlinarith [normSq_nonneg p,normSq_nonneg q]
    have hq : normSq q = 0 := by nlinarith [normSq_nonneg p,normSq_nonneg q]
    have hp0 := normSq_eq_zero.mp hp
    have hq0 := normSq_eq_zero.mp hq
    simp [hp0,hq0,hA0]
  · have hAp : 0 < A := lt_of_le_of_ne hA0le (Ne.symm hA0)
    have hAC : (A:ℂ) ≠ 0 := by exact_mod_cast hA0
    let p' := p/(A:ℂ)
    let q' := q/(A:ℂ)
    have hnormA : normSq (A:ℂ) = A^2 := by rw [normSq_ofReal]; ring
    have hp' : normSq p' = normSq p/A^2 := by simp only [p',normSq_div,hnormA]
    have hq' : normSq q' = normSq q/A^2 := by simp only [q',normSq_div,hnormA]
    have hsum : normSq p'+normSq q' = 1 := by
      rw [hp',hq',← add_div,← hA2]
      exact div_self (pow_ne_zero _ hA0)
    have hh := h p' q' hsum
    have hpoint (j : ZMod N) : ‖p'+q'*ZMod.stdAddChar (r*j)‖ =
        ‖p+q*ZMod.stdAddChar (r*j)‖/A := by
      have he : p'+q'*ZMod.stdAddChar (r*j) = (p+q*ZMod.stdAddChar (r*j))/(A:ℂ) := by
        dsimp [p',q']
        field_simp
      rw [he,norm_div,Complex.norm_real,Real.norm_eq_abs,abs_of_pos hAp]
    have hs : (∑ j : ZMod N, (N:ℝ)⁻¹*‖p+q*ZMod.stdAddChar (r*j)‖)/A ≤
        1-η*((normSq p/A^2)*(normSq q/A^2)) := by
      simpa only [hpoint,← mul_div_assoc,← Finset.sum_div,hp',hq'] using hh
    calc
      _ ≤ (1-η*((normSq p/A^2)*(normSq q/A^2)))*A := (div_le_iff₀ hAp).1 hs
      _ = _ := by field_simp

/-- The actual order-at-least-three estimate with coefficient `1/5`, for
unrestricted complex amplitudes. -/
theorem cyclic_two_character_fifth_bound (r : ZMod N) (hr : 3 ≤ addOrderOf r)
    (p q : ℂ) :
    let A := Real.sqrt (normSq p+normSq q)
    (∑ j : ZMod N, (N:ℝ)⁻¹*‖p+q*ZMod.stdAddChar (r*j)‖) ≤
      A-normSq p*normSq q/(5*A^3) := by
  have hh (p q : ℂ) (hS : normSq p+normSq q = 1) :
      (∑ j : ZMod N, (N:ℝ)⁻¹*‖p+q*ZMod.stdAddChar (r*j)‖) ≤
        1-(1/5:ℝ)*(normSq p*normSq q) := by
    have h := weighted_two_character_fifth_bound (fun _ : ZMod N => (N:ℝ)⁻¹)
      (fun j => ZMod.stdAddChar (r*j)) (by intro j; positivity)
      CyclicMoments.uniform_weight_sum (fun j => CyclicMoments.normSq_stdAddChar (r*j))
      (uniform_moments_below_order r 2 hr) p q hS
    linarith
  have h := cyclic_two_bound_homogenize (1/5) r hh p q
  dsimp only at h ⊢
  convert h using 1; ring

/-- The actual order-at-least-four estimate with coefficient `1/4`. -/
theorem cyclic_two_character_quarter_bound (r : ZMod N) (hr : 4 ≤ addOrderOf r)
    (p q : ℂ) :
    let A := Real.sqrt (normSq p+normSq q)
    (∑ j : ZMod N, (N:ℝ)⁻¹*‖p+q*ZMod.stdAddChar (r*j)‖) ≤
      A-normSq p*normSq q/(4*A^3) := by
  have hh (p q : ℂ) (hS : normSq p+normSq q = 1) :
      (∑ j : ZMod N, (N:ℝ)⁻¹*‖p+q*ZMod.stdAddChar (r*j)‖) ≤
        1-(1/4:ℝ)*(normSq p*normSq q) := by
    have h := weighted_two_character_quarter_bound (fun _ : ZMod N => (N:ℝ)⁻¹)
      (fun j => ZMod.stdAddChar (r*j)) (by intro j; positivity)
      CyclicMoments.uniform_weight_sum (fun j => CyclicMoments.normSq_stdAddChar (r*j))
      (uniform_moments_below_order r 3 hr) p q hS
    linarith
  have h := cyclic_two_bound_homogenize (1/4) r hh p q
  dsimp only at h ⊢
  convert h using 1; ring

/-- Actual distinct relative characters, including order two, satisfy the
homogeneous Euclidean mean bound. -/
theorem cyclic_two_character_euclidean_bound (r : ZMod N) (hr : 2 ≤ addOrderOf r)
    (p q : ℂ) :
    (∑ j : ZMod N, (N:ℝ)⁻¹*‖p+q*ZMod.stdAddChar (r*j)‖) ≤
      Real.sqrt (normSq p+normSq q) := by
  have hh (p q : ℂ) (hS : normSq p+normSq q = 1) :
      (∑ j : ZMod N, (N:ℝ)⁻¹*‖p+q*ZMod.stdAddChar (r*j)‖) ≤
        1-(0:ℝ)*(normSq p*normSq q) := by
    have hmom := uniform_moments_below_order r 1 hr 1 (by omega) (by omega)
    have h := weighted_two_character_euclidean_bound (fun _ : ZMod N => (N:ℝ)⁻¹)
      (fun j => ZMod.stdAddChar (r*j)) (by intro j; positivity)
      CyclicMoments.uniform_weight_sum (fun j => CyclicMoments.normSq_stdAddChar (r*j))
      (by simpa using hmom) p q hS
    simpa only [zero_mul,sub_zero] using h
  simpa only [zero_mul,zero_div,sub_zero] using cyclic_two_bound_homogenize 0 r hh p q

theorem cyclic_two_residue_euclidean_bound (r₀ r₁ : ZMod N)
    (hr : 2 ≤ addOrderOf (r₁-r₀)) (p q : ℂ) :
    (∑ j : ZMod N, (N:ℝ)⁻¹*
        ‖p*ZMod.stdAddChar (r₀*j)+q*ZMod.stdAddChar (r₁*j)‖) ≤
      Real.sqrt (normSq p+normSq q) := by
  simpa only [CyclicMoments.norm_two_characters] using
    cyclic_two_character_euclidean_bound (r₁-r₀) hr p q

theorem cyclic_two_residue_fifth_bound (r₀ r₁ : ZMod N)
    (hr : 3 ≤ addOrderOf (r₁-r₀)) (p q : ℂ) :
    let A := Real.sqrt (normSq p+normSq q)
    (∑ j : ZMod N, (N:ℝ)⁻¹*
        ‖p*ZMod.stdAddChar (r₀*j)+q*ZMod.stdAddChar (r₁*j)‖) ≤
      A-normSq p*normSq q/(5*A^3) := by
  simpa only [CyclicMoments.norm_two_characters] using
    cyclic_two_character_fifth_bound (r₁-r₀) hr p q

theorem cyclic_two_residue_quarter_bound (r₀ r₁ : ZMod N)
    (hr : 4 ≤ addOrderOf (r₁-r₀)) (p q : ℂ) :
    let A := Real.sqrt (normSq p+normSq q)
    (∑ j : ZMod N, (N:ℝ)⁻¹*
        ‖p*ZMod.stdAddChar (r₀*j)+q*ZMod.stdAddChar (r₁*j)‖) ≤
      A-normSq p*normSq q/(4*A^3) := by
  simpa only [CyclicMoments.norm_two_characters] using
    cyclic_two_character_quarter_bound (r₁-r₀) hr p q

end Cyclic

end Erdos513.CyclicTwoBounds
