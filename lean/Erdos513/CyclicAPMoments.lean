/-
The arithmetic-progression three-character comparison from Section 8 of
Howe--Huffman--Kohlmeyer--Kruer, Hexagon 2611.00583v1.
New formalization prepared with AI assistance, November 2026.
Released under the Apache License 2.0.
-/
import Erdos513.CyclicSparseMoments

namespace Erdos513.CyclicAPMoments

open Complex
local notation "cj" => (starRingEnd ℂ)

section Weighted

variable {ι : Type*} [Fintype ι]

/-- Two positive harmonics require only six vanishing phase moments. -/
theorem weighted_two_harmonic_moments (w : ι → ℝ) (φ : ι → ℂ) (a b : ℂ)
    (hw1 : ∑ i, w i = 1) (hunit : ∀ i, normSq (φ i) = 1)
    (hmom : ∀ k : ℕ, 1 ≤ k → k ≤ 6 → ∑ i, (w i : ℂ) * (φ i) ^ k = 0) :
    (∑ i, w i * (2 * (a * φ i + b * (φ i) ^ 2).re)) = 0 ∧
    (∑ i, w i * (2 * (a * φ i + b * (φ i) ^ 2).re) ^ 2) =
      2 * (normSq a + normSq b) ∧
    (∑ i, w i * (2 * (a * φ i + b * (φ i) ^ 2).re) ^ 3) =
      6 * (a ^ 2 * cj b).re := by
  have h (d : ℂ) (k : ℕ) (hk1 : 1 ≤ k) (hk6 : k ≤ 6) :
      ∑ i, w i * (d * (φ i) ^ k).re = 0 :=
    CyclicSparseMoments.weighted_harmonic_eq_zero w φ d k (hmom k hk1 hk6)
  have h1 (d : ℂ) : ∑ i, w i * (d * φ i).re = 0 := by
    simpa using h d 1 (by omega) (by omega)
  have h2 (d : ℂ) := h d 2 (by omega) (by omega)
  have h3 (d : ℂ) := h d 3 (by omega) (by omega)
  have h4 (d : ℂ) := h d 4 (by omega) (by omega)
  have h5 (d : ℂ) := h d 5 (by omega) (by omega)
  have h6 (d : ℂ) := h d 6 (by omega) (by omega)
  have hlinear (d : ℝ) (g : ι → ℝ) :
      (∑ i, w i * (d * g i)) = d * ∑ i, w i * g i := by
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro i _
    ring
  have hsq : ∑ i, w i * (CyclicSparseMoments.squarePositive a b 0 (φ i)).re = 0 := by
    simp only [CyclicSparseMoments.squarePositive,zero_mul,mul_zero,zero_pow (by omega : 2≠0),
      add_zero,zero_add,add_re,mul_add,Finset.sum_add_distrib,h1,h2,h3,h4]
  have hcu : ∑ i, w i * (CyclicSparseMoments.cubePositive a b 0 (φ i)).re = 0 := by
    simp only [CyclicSparseMoments.cubePositive,map_zero,zero_mul,mul_zero,
      zero_pow (by omega : 2≠0),zero_pow (by omega : 3≠0),
      add_zero,zero_add,add_re,mul_add,Finset.sum_add_distrib,h1,h2,h3,h4,h5,h6]
  have hsqPoint (i : ι) : (2*(a*φ i+b*(φ i)^2).re)^2 =
      2*(normSq a+normSq b)+2*(CyclicSparseMoments.squarePositive a b 0 (φ i)).re := by
    simpa only [zero_mul,add_zero,normSq_zero] using
      CyclicSparseMoments.three_harmonic_square a b 0 (φ i) (hunit i)
  have hcuPoint (i : ι) : (2*(a*φ i+b*(φ i)^2).re)^3 =
      6*(a^2*cj b).re+2*(CyclicSparseMoments.cubePositive a b 0 (φ i)).re := by
    simpa only [zero_mul,mul_zero,add_zero,map_zero] using
      CyclicSparseMoments.three_harmonic_cube a b 0 (φ i) (hunit i)
  refine ⟨?_,?_,?_⟩
  · rw [hlinear]
    simp only [add_re,mul_add,Finset.sum_add_distrib,h1,h2,add_zero,mul_zero]
  · simp only [hsqPoint,mul_add,Finset.sum_add_distrib]
    simp only [hlinear,← Finset.sum_mul,hw1,one_mul,hsq,mul_zero,add_zero]
  · simp only [hcuPoint,mul_add,Finset.sum_add_distrib]
    simp only [hlinear,← Finset.sum_mul,hw1,one_mul,hcu,mul_zero,add_zero]

end Weighted

/-- The actual AP scalar test has the two asserted harmonics. -/
theorem normSq_ap_test (p q t x : ℂ) (hx : normSq x = 1) :
    normSq (p+q*x+t*x^2) = normSq p+normSq q+normSq t+
      2*((cj p*q+cj q*t)*x+(cj p*t)*x^2).re := by
  have hx0 : x ≠ 0 := by intro h; simp [h] at hx
  have hcj := CyclicSparseMoments.conj_eq_inv_of_normSq_eq_one hx
  have he : (normSq (p+q*x+t*x^2):ℂ) =
      (normSq p+normSq q+normSq t:ℝ)+
      (((cj p*q+cj q*t)*x+(cj p*t)*x^2)+cj ((cj p*q+cj q*t)*x+(cj p*t)*x^2)) := by
    simp only [ofReal_add,normSq_eq_conj_mul_self,map_add,map_mul,map_pow,
      starRingEnd_apply,star_star] at *
    rw [hcj]
    field_simp
    ring
  rw [Complex.add_conj] at he
  exact_mod_cast he

/-- The first AP harmonic retains the difference of the endpoint magnitudes. -/
theorem normSq_first_harmonic_lower (p q t : ℂ) :
    normSq q*(‖p‖-‖t‖)^2 ≤ normSq (cj p*q+cj q*t) := by
  have h := abs_norm_sub_norm_le (cj p*q) (-(cj q*t))
  simp only [norm_neg,sub_neg_eq_add,norm_mul,norm_conj] at h
  have he : |‖p‖*‖q‖-‖q‖*‖t‖| = ‖q‖*|‖p‖-‖t‖| := by
    rw [show ‖p‖*‖q‖-‖q‖*‖t‖ = ‖q‖*(‖p‖-‖t‖) by ring,
      abs_mul,abs_of_nonneg (norm_nonneg q)]
  rw [he] at h
  have hs := (sq_le_sq₀ (by positivity) (norm_nonneg _)).mpr h
  simpa only [mul_pow,sq_abs,← Complex.normSq_eq_norm_sq] using hs

theorem norm_last_harmonic_le_half (p q t : ℂ)
    (hS : normSq p+normSq q+normSq t = 1) :
    ‖cj p*t‖ ≤ (1/2:ℝ) := by
  rw [norm_mul,norm_conj]
  rw [Complex.normSq_eq_norm_sq,Complex.normSq_eq_norm_sq,Complex.normSq_eq_norm_sq] at hS
  nlinarith [sq_nonneg (‖p‖-‖t‖),sq_nonneg ‖q‖]

/-- The cubic tangent loss dominates the AP correction, uniformly in phases. -/
theorem ap_tangent_correction (p q t : ℂ)
    (hS : normSq p+normSq q+normSq t = 1) :
    normSq p*normSq t/4 + normSq q*(‖p‖-‖t‖)^2/16 ≤
      2*(normSq (cj p*q+cj q*t)+normSq (cj p*t))/8 -
        6*((cj p*q+cj q*t)^2*cj (cj p*t)).re/16 := by
  have hW := norm_last_harmonic_le_half p q t hS
  have hU := normSq_first_harmonic_lower p q t
  have hRe := Complex.re_le_norm ((cj p*q+cj q*t)^2*cj (cj p*t))
  have hnorm : ‖(cj p*q+cj q*t)^2*cj (cj p*t)‖ =
      normSq (cj p*q+cj q*t)*‖cj p*t‖ := by
    simp only [norm_mul,norm_pow,norm_conj,Complex.normSq_eq_norm_sq]
  rw [hnorm] at hRe
  have hmul := mul_le_mul_of_nonneg_left hW (normSq_nonneg (cj p*q+cj q*t))
  have hWsq : normSq (cj p*t) = normSq p*normSq t := by simp [normSq_mul,normSq_conj]
  rw [hWsq]
  nlinarith only [hU,hRe,hmul]

section WeightedBound

variable {ι : Type*} [Fintype ι]

/-- The complete normalized AP mean bound from actual unit phase samples. -/
theorem weighted_ap_mean_bound (w : ι → ℝ) (φ : ι → ℂ)
    (hw : ∀ i, 0 ≤ w i) (hw1 : ∑ i, w i = 1) (hunit : ∀ i, normSq (φ i) = 1)
    (hmom : ∀ k : ℕ, 1 ≤ k → k ≤ 6 → ∑ i, (w i : ℂ)*(φ i)^k = 0)
    (p q t : ℂ) (hS : normSq p+normSq q+normSq t = 1) :
    (∑ i, w i*‖p+q*φ i+t*(φ i)^2‖) ≤
      1-(normSq p*normSq t/4+normSq q*(‖p‖-‖t‖)^2/16) := by
  let U := cj p*q+cj q*t
  let W := cj p*t
  let z : ι → ℝ := fun i => 2*(U*φ i+W*(φ i)^2).re
  have hzsq (i : ι) : 1+z i = normSq (p+q*φ i+t*(φ i)^2) := by
    rw [normSq_ap_test p q t (φ i) (hunit i),hS]
  have hz (i : ι) : -1 ≤ z i := by
    have h := normSq_nonneg (p+q*φ i+t*(φ i)^2)
    rw [← hzsq] at h
    linarith
  have hsqrt (i : ι) : Real.sqrt (1+z i) = ‖p+q*φ i+t*(φ i)^2‖ := by
    rw [hzsq]
    exact (Complex.norm_def _).symm
  obtain ⟨h1,h2,h3⟩ := weighted_two_harmonic_moments w φ U W hw1 hunit hmom
  have h := CyclicLoss.weighted_cubic_loss w z hw hw1 hz h1
  change (∑ i, w i*(2*(U*φ i+W*(φ i)^2).re)^2)/8-
      (∑ i, w i*(2*(U*φ i+W*(φ i)^2).re)^3)/16 ≤ _ at h
  rw [h2,h3] at h
  simp only [hsqrt] at h
  have hc := ap_tangent_correction p q t hS
  change normSq p*normSq t/4+normSq q*(‖p‖-‖t‖)^2/16 ≤
    2*(normSq U+normSq W)/8-6*(U^2*cj W).re/16 at hc
  linarith

end WeightedBound

section CyclicBound

variable {N : ℕ} [NeZero N]

/-- The actual order-at-least-seven hypothesis annihilates exactly the needed
positive phase moments. -/
theorem uniform_ap_moments (r : ZMod N) (hr : 7 ≤ addOrderOf r) :
    ∀ k : ℕ, 1 ≤ k → k ≤ 6 →
      ∑ j : ZMod N, (((N:ℝ)⁻¹:ℝ):ℂ)*(ZMod.stdAddChar (r*j))^k = 0 := by
  intro k hk1 hk6
  rw [← Finset.mul_sum,CyclicMoments.sum_stdAddChar_pow_eq_zero r (by omega) (by omega),mul_zero]

theorem cyclic_ap_mean_bound (r : ZMod N) (hr : 7 ≤ addOrderOf r)
    (p q t : ℂ) (hS : normSq p+normSq q+normSq t = 1) :
    (∑ j : ZMod N, (N:ℝ)⁻¹ *
        ‖p+q*ZMod.stdAddChar (r*j)+t*(ZMod.stdAddChar (r*j))^2‖) ≤
      1-(normSq p*normSq t/4+normSq q*(‖p‖-‖t‖)^2/16) :=
  weighted_ap_mean_bound (fun _ : ZMod N => (N:ℝ)⁻¹)
    (fun j => ZMod.stdAddChar (r*j)) (by intro j; positivity)
    CyclicMoments.uniform_weight_sum (fun j => CyclicMoments.normSq_stdAddChar (r*j))
    (uniform_ap_moments r hr) p q t hS

/-- The full homogeneous AP comparison, with an explicit all-zero case. -/
theorem cyclic_ap_mean_bound_homogeneous (r : ZMod N) (hr : 7 ≤ addOrderOf r)
    (p q t : ℂ) :
    let A := Real.sqrt (normSq p+normSq q+normSq t)
    (∑ j : ZMod N, (N:ℝ)⁻¹ *
        ‖p+q*ZMod.stdAddChar (r*j)+t*(ZMod.stdAddChar (r*j))^2‖) ≤
      A-(normSq p*normSq t/4+normSq q*(‖p‖-‖t‖)^2/16)/A^3 := by
  let A := Real.sqrt (normSq p+normSq q+normSq t)
  change (∑ j : ZMod N, (N:ℝ)⁻¹ *
      ‖p+q*ZMod.stdAddChar (r*j)+t*(ZMod.stdAddChar (r*j))^2‖) ≤
    A-(normSq p*normSq t/4+normSq q*(‖p‖-‖t‖)^2/16)/A^3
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
    have hnp' : ‖p'‖ = ‖p‖/A := by
      simp only [p',norm_div,Complex.norm_real,Real.norm_eq_abs,abs_of_pos hAp]
    have hnt' : ‖t'‖ = ‖t‖/A := by
      simp only [t',norm_div,Complex.norm_real,Real.norm_eq_abs,abs_of_pos hAp]
    have hsum : normSq p'+normSq q'+normSq t' = 1 := by
      rw [hp',hq',ht',← add_div,← add_div,← hA2]
      exact div_self (pow_ne_zero _ hA0)
    have h := cyclic_ap_mean_bound r hr p' q' t' hsum
    have hpoint (j : ZMod N) :
        ‖p'+q'*ZMod.stdAddChar (r*j)+t'*(ZMod.stdAddChar (r*j))^2‖ =
        ‖p+q*ZMod.stdAddChar (r*j)+t*(ZMod.stdAddChar (r*j))^2‖/A := by
      have he : p'+q'*ZMod.stdAddChar (r*j)+t'*(ZMod.stdAddChar (r*j))^2 =
          (p+q*ZMod.stdAddChar (r*j)+t*(ZMod.stdAddChar (r*j))^2)/(A:ℂ) := by
        dsimp [p',q',t']
        field_simp
      rw [he,norm_div,Complex.norm_real,Real.norm_eq_abs,abs_of_pos hAp]
    have hs : (∑ j : ZMod N, (N:ℝ)⁻¹ *
        ‖p+q*ZMod.stdAddChar (r*j)+t*(ZMod.stdAddChar (r*j))^2‖)/A ≤
        1-((normSq p/A^2)*(normSq t/A^2)/4+
          (normSq q/A^2)*(‖p‖/A-‖t‖/A)^2/16) := by
      simpa only [hpoint,← mul_div_assoc,← Finset.sum_div,hp',hq',ht',hnp',hnt'] using h
    calc
      _ ≤ (1-((normSq p/A^2)*(normSq t/A^2)/4+
          (normSq q/A^2)*(‖p‖/A-‖t‖/A)^2/16))*A := (div_le_iff₀ hAp).1 hs
      _ = _ := by field_simp

theorem stdAddChar_two (r j : ZMod N) :
    (ZMod.stdAddChar (r*j))^2 = ZMod.stdAddChar ((2 • r)*j) := by
  rw [← AddChar.map_nsmul_eq_pow]
  congr 1
  simp [nsmul_eq_mul,mul_assoc]

/-- The complete AP comparison written with actual residue classes. -/
theorem cyclic_ap_residue_bound (r : ZMod N) (hr : 7 ≤ addOrderOf r)
    (p q t : ℂ) :
    let A := Real.sqrt (normSq p+normSq q+normSq t)
    (∑ j : ZMod N, (N:ℝ)⁻¹ *
        ‖p+q*ZMod.stdAddChar (r*j)+t*ZMod.stdAddChar ((2 • r)*j)‖) ≤
      A-(normSq p*normSq t/4+normSq q*(‖p‖-‖t‖)^2/16)/A^3 := by
  simpa only [stdAddChar_two] using cyclic_ap_mean_bound_homogeneous r hr p q t

/-- A common residue translation multiplies by a unit character. -/
theorem norm_translated_ap_test (s r j : ZMod N) (p q t : ℂ) :
    ‖p*ZMod.stdAddChar (s*j)+q*ZMod.stdAddChar ((s+r)*j)+
        t*ZMod.stdAddChar ((s+2 • r)*j)‖ =
      ‖p+q*ZMod.stdAddChar (r*j)+t*ZMod.stdAddChar ((2 • r)*j)‖ := by
  have hfactor : p*ZMod.stdAddChar (s*j)+q*ZMod.stdAddChar ((s+r)*j)+
      t*ZMod.stdAddChar ((s+2 • r)*j) =
      ZMod.stdAddChar (s*j)*(p+q*ZMod.stdAddChar (r*j)+t*ZMod.stdAddChar ((2 • r)*j)) := by
    simp only [add_mul,AddChar.map_add_eq_mul]
    ring
  rw [hfactor,norm_mul,ZMod.stdAddChar_apply,Circle.norm_coe,one_mul]

/-- Arbitrarily translated arithmetic-progressions have the same homogeneous
bound and the same distinction between middle and endpoint magnitudes. -/
theorem cyclic_translated_ap_residue_bound (s r : ZMod N) (hr : 7 ≤ addOrderOf r)
    (p q t : ℂ) :
    let A := Real.sqrt (normSq p+normSq q+normSq t)
    (∑ j : ZMod N, (N:ℝ)⁻¹ *
        ‖p*ZMod.stdAddChar (s*j)+q*ZMod.stdAddChar ((s+r)*j)+
          t*ZMod.stdAddChar ((s+2 • r)*j)‖) ≤
      A-(normSq p*normSq t/4+normSq q*(‖p‖-‖t‖)^2/16)/A^3 := by
  simpa only [norm_translated_ap_test] using cyclic_ap_residue_bound r hr p q t

end CyclicBound

end Erdos513.CyclicAPMoments
