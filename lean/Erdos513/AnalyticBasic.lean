/-
Analytic bridges for the sharp Erdős 513 target.

The foundational entire-function and maximum-term definitions and lemmas below
are imported from Tejasvi Singh Tomar's Apache-2.0 development; see the notices
in Erdos513/Tomar and the pinned source in vendor/maximum-term-bound.

This file proves constant-independent consequences. It does not assert the
sharp bound or any of the manuscript's unformalized comparison theorems.
-/
import Erdos513.Tomar.Corollaries
import Mathlib.Analysis.Calculus.Deriv.Polynomial
import Mathlib.Analysis.SpecialFunctions.ExpDeriv

namespace Erdos513.Analytic

open Filter

/-- The actual maximum-term / maximum-modulus quotient. -/
noncomputable def ratio (f : ℂ → ℂ) (r : ℝ) : ℝ :=
  Mt51a.maxTerm f r / Mt51a.maxModulus f r

/-- The limit inferior appearing in the original Erdős problem. -/
noncomputable def lowerRatio (f : ℂ → ℂ) : ℝ :=
  liminf (ratio f) atTop

theorem maxTerm_pos {f : ℂ → ℂ} (hf : Mt51a.IsTranscendentalEntire f)
    {r : ℝ} (hr : 0 < r) : 0 < Mt51a.maxTerm f r := by
  obtain ⟨k, -, hk⟩ := Mt51a.exists_coeff_ne_zero_ge hf 0
  exact lt_of_lt_of_le (Mt51a.term_pos hr hk)
    (le_ciSup (Mt51a.bddAbove_term hf.1 hr) k)

theorem ratio_pos {f : ℂ → ℂ} (hf : Mt51a.IsTranscendentalEntire f)
    {r : ℝ} (hr : 0 < r) : 0 < ratio f r :=
  div_pos (maxTerm_pos hf hr) (Mt51a.maxModulus_pos hf hr)

theorem ratio_nonneg {f : ℂ → ℂ} (hf : Mt51a.IsTranscendentalEntire f)
    {r : ℝ} (hr : 0 < r) : 0 ≤ ratio f r :=
  (ratio_pos hf hr).le

theorem ratio_le_one {f : ℂ → ℂ} (hf : Mt51a.IsTranscendentalEntire f)
    {r : ℝ} (hr : 0 < r) : ratio f r ≤ 1 := by
  unfold ratio
  exact (div_le_one (Mt51a.maxModulus_pos hf hr)).2
    (Mt51a.maxTerm_le_maxModulus hf.1 hr)

theorem ratio_eventually_mem_Ioc {f : ℂ → ℂ} (hf : Mt51a.IsTranscendentalEntire f) :
    ∀ᶠ r : ℝ in atTop, ratio f r ∈ Set.Ioc (0 : ℝ) 1 := by
  filter_upwards [eventually_gt_atTop (0 : ℝ)] with r hr
  exact ⟨ratio_pos hf hr, ratio_le_one hf hr⟩

theorem ratio_bounded_below {f : ℂ → ℂ} (hf : Mt51a.IsTranscendentalEntire f) :
    atTop.IsBoundedUnder (· ≥ ·) (ratio f) := by
  refine ⟨0, ?_⟩
  filter_upwards [ratio_eventually_mem_Ioc hf] with r hr
  exact hr.1.le

theorem ratio_bounded_above {f : ℂ → ℂ} (hf : Mt51a.IsTranscendentalEntire f) :
    atTop.IsBoundedUnder (· ≤ ·) (ratio f) := by
  refine ⟨1, ?_⟩
  filter_upwards [ratio_eventually_mem_Ioc hf] with r hr
  exact hr.2

theorem lowerRatio_nonneg {f : ℂ → ℂ} (hf : Mt51a.IsTranscendentalEntire f) :
    0 ≤ lowerRatio f := by
  apply le_liminf_of_le (ratio_bounded_above hf).isCoboundedUnder_ge
  filter_upwards [ratio_eventually_mem_Ioc hf] with r hr
  exact hr.1.le

theorem lowerRatio_le_one {f : ℂ → ℂ} (hf : Mt51a.IsTranscendentalEntire f) :
    lowerRatio f ≤ 1 := by
  apply liminf_le_of_frequently_le _ (ratio_bounded_below hf)
  exact ((ratio_eventually_mem_Ioc hf).mono (fun _ h => h.2)).frequently

/-- An arbitrary constant bound at arbitrarily late radii gives the required liminf bound. -/
theorem lowerRatio_le_of_frequently {f : ℂ → ℂ} (hf : Mt51a.IsTranscendentalEntire f)
    {β : ℝ} (h : ∃ᶠ r : ℝ in atTop,
      Mt51a.maxTerm f r ≤ β * Mt51a.maxModulus f r) : lowerRatio f ≤ β := by
  apply liminf_le_of_frequently_le _ (ratio_bounded_below hf)
  refine (h.and_eventually (eventually_gt_atTop (0 : ℝ))).mono ?_
  rintro r ⟨hbound, hr⟩
  exact (div_le_iff₀ (Mt51a.maxModulus_pos hf hr)).2 hbound

/-- A universal liminf bound controls the supremum in the original definition of `B`. -/
theorem B_le_of_lowerRatio_le {β : ℝ} (hβ : 0 ≤ β)
    (h : ∀ f : ℂ → ℂ, Mt51a.IsTranscendentalEntire f → lowerRatio f ≤ β) :
    Mt51a.B ≤ β := by
  unfold Mt51a.B
  rcases isEmpty_or_nonempty {f : ℂ → ℂ // Mt51a.IsTranscendentalEntire f} with hE | hN
  · rw [Real.iSup_of_isEmpty]
    exact hβ
  · exact ciSup_le (fun f => h f.1 f.2)

theorem B_le_one : Mt51a.B ≤ 1 :=
  B_le_of_lowerRatio_le zero_le_one (fun _ hf => lowerRatio_le_one hf)

theorem lowerRatio_le_B {f : ℂ → ℂ} (hf : Mt51a.IsTranscendentalEntire f) :
    lowerRatio f ≤ Mt51a.B := by
  unfold Mt51a.B
  apply le_ciSup (f := fun g : {f : ℂ → ℂ // Mt51a.IsTranscendentalEntire f} => lowerRatio g.1)
    ⟨1, ?_⟩ ⟨f, hf⟩
  rintro _ ⟨g, rfl⟩
  exact lowerRatio_le_one g.2

/-- Iterated analytic and algebraic derivatives agree for a polynomial function. -/
theorem iteratedDeriv_polynomial (n : ℕ) (p : Polynomial ℂ) :
    iteratedDeriv n (fun z => p.eval z) =
      fun z => (Polynomial.derivative^[n] p).eval z := by
  rw [iteratedDeriv_eq_iterate]
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [Function.iterate_succ_apply', Function.iterate_succ_apply', ih]
    funext z
    exact Polynomial.deriv _

/-- Nonemptiness of the original class is proved by the ordinary complex exponential. -/
theorem exp_isTranscendentalEntire : Mt51a.IsTranscendentalEntire Complex.exp := by
  refine ⟨Complex.differentiable_exp, ?_⟩
  intro p
  by_contra h
  push Not at h
  have heq : Complex.exp = fun z => p.eval z := funext h
  have hd := congrArg (fun f : ℂ → ℂ => iteratedDeriv (p.natDegree + 1) f 0) heq
  have he : iteratedDeriv (p.natDegree + 1) Complex.exp 0 = 1 := by
    rw [iteratedDeriv_eq_iterate, Complex.iter_deriv_exp, Complex.exp_zero]
  have hp : iteratedDeriv (p.natDegree + 1) (fun z => p.eval z) 0 = 0 := by
    rw [iteratedDeriv_polynomial, Polynomial.iterate_derivative_eq_zero (Nat.lt_succ_self _)]
    simp
  rw [he, hp] at hd
  exact one_ne_zero hd

theorem transcendentalEntire_nonempty :
    Nonempty {f : ℂ → ℂ // Mt51a.IsTranscendentalEntire f} :=
  ⟨⟨Complex.exp, exp_isTranscendentalEntire⟩⟩

theorem B_nonneg : 0 ≤ Mt51a.B :=
  (lowerRatio_nonneg exp_isTranscendentalEntire).trans
    (lowerRatio_le_B exp_isTranscendentalEntire)

/-- Once the sharp upper bound and an attaining function are proved, they identify `B`. -/
theorem B_eq_of_upper_and_attainer {β : ℝ} (hβ : 0 ≤ β)
    (hupper : ∀ f : ℂ → ℂ, Mt51a.IsTranscendentalEntire f → lowerRatio f ≤ β)
    (f : ℂ → ℂ) (hf : Mt51a.IsTranscendentalEntire f) (hattain : lowerRatio f = β) :
    Mt51a.B = β := by
  apply le_antisymm (B_le_of_lowerRatio_le hβ hupper)
  rw [← hattain]
  exact lowerRatio_le_B hf

end Erdos513.Analytic
