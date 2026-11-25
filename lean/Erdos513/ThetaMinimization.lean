/-
Topological prerequisites for the theta minimax in Section 4.
Only compact-domain minimum existence is proved here. The manuscript's global
localization, critical equations, uniqueness and interval enclosures are separate.
-/
import Erdos513.ThetaContinuity
import Erdos513.ThetaPairing
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Inverse
import Mathlib.Topology.Order.Compact

namespace Erdos513.Theta

open scoped Topology

theorem exists_cos_sq_eq {y : ℝ} (hy : y ∈ Set.Icc (0 : ℝ) 1) :
    ∃ x : ℝ, Real.cos x ^ 2 = y := by
  refine ⟨Real.arccos (Real.sqrt y), ?_⟩
  rw [Real.cos_arccos (by linarith [Real.sqrt_nonneg y]) (Real.sqrt_le_one.mpr hy.2),
    Real.sq_sqrt hy.1]

theorem norm_bilateral_eq_sqrt_squaredValue (q t : ℝ) (hq : 0 < q) (hq1 : q < 1)
    (x : ℝ) :
    ‖bilateral q t (arc t * Complex.exp ((x : ℂ) * Complex.I) ^ 2)‖ =
      Real.sqrt (squaredValue q t (Real.cos x ^ 2)) := by
  simpa only [Real.sqrt_sq_eq_abs, abs_norm] using
    congrArg Real.sqrt (norm_bilateral_sq_eq_squaredValue q t hq hq1 x)

/-- The family circle norm is exactly the maximum of the original infinite
theta expression's square root over the full angular interval. -/
theorem bilateralNorm_eq_sSup_sqrt (q t : ℝ) (hq : 0 < q) (hq1 : q < 1) :
    bilateralNorm q t =
      sSup ((fun y : ℝ => Real.sqrt (squaredValue q t y)) '' Set.Icc (0 : ℝ) 1) := by
  have hc : Continuous (fun y : ℝ => Real.sqrt (squaredValue q t y)) := by
    rw [continuous_iff_continuousAt]
    intro y
    apply Real.continuous_sqrt.continuousAt.comp
    exact (continuousAt_squaredValue q t y hq hq1).comp
      (f := fun y : ℝ => (q, t, y)) (by fun_prop)
  have hb := ((isCompact_Icc : IsCompact (Set.Icc (0 : ℝ) 1)).image hc).bddAbove
  have hn : ((fun y : ℝ => Real.sqrt (squaredValue q t y)) '' Set.Icc (0 : ℝ) 1).Nonempty :=
    ⟨_, 0, by norm_num, rfl⟩
  apply le_antisymm
  · apply maxModulus_le_of_pointwise (bilateral q t) zero_le_one
    intro z hz
    obtain ⟨x, rfl⟩ := exists_pairing_angle t hz
    rw [norm_bilateral_eq_sqrt_squaredValue q t hq hq1]
    exact le_csSup hb ⟨_, cos_sq_mem x, rfl⟩
  · apply csSup_le hn
    rintro _ ⟨y, hy, rfl⟩
    obtain ⟨x, hx⟩ := exists_cos_sq_eq hy
    change Real.sqrt (squaredValue q t y) ≤ bilateralNorm q t
    rw [← hx, ← norm_bilateral_eq_sqrt_squaredValue q t hq hq1]
    apply norm_le_maxModulus_of_continuousOn (bilateral q t)
      (continuousOn_bilateral_sphere q t hq hq1 zero_lt_one)
    simp [norm_pow, Complex.norm_exp]

/-- The bilateral circle norm varies continuously throughout the admissible
radial range, with arbitrary real phase parameter. -/
theorem continuousOn_bilateralNorm :
    ContinuousOn (fun p : ℝ × ℝ => bilateralNorm p.1 p.2)
      {p | p.1 ∈ Set.Ioo (0 : ℝ) 1} := by
  rw [continuousOn_iff_continuous_domRestrict]
  change Continuous (fun p : {p : ℝ × ℝ // p.1 ∈ Set.Ioo (0 : ℝ) 1} =>
    bilateralNorm p.val.1 p.val.2)
  let f : {p : ℝ × ℝ // p.1 ∈ Set.Ioo (0 : ℝ) 1} → ℝ → ℝ :=
    fun p y => Real.sqrt (squaredValue p.val.1 p.val.2 y)
  have hf : Continuous (Function.uncurry f) := by
    rw [continuous_iff_continuousAt]
    intro p
    apply Real.continuous_sqrt.continuousAt.comp
    exact (continuousAt_squaredValue p.1.val.1 p.1.val.2 p.2
      p.1.property.1 p.1.property.2).comp
      (f := fun a : {p : ℝ × ℝ // p.1 ∈ Set.Ioo (0 : ℝ) 1} × ℝ =>
        (a.1.val.1, a.1.val.2, a.2)) (by fun_prop)
  have hs := (isCompact_Icc : IsCompact (Set.Icc (0 : ℝ) 1)).continuous_sSup (f := f) hf
  convert hs using 1
  funext p
  exact bilateralNorm_eq_sSup_sqrt p.val.1 p.val.2 p.property.1 p.property.2

/-- Every nonempty closed rectangle strictly inside `0<q<1` contains a genuine
minimum of the analytic family norm. This makes no numerical localization claim. -/
theorem exists_minimum_on_rectangle {a b c d : ℝ} (ha : 0 < a) (hab : a ≤ b)
    (hb : b < 1) (hcd : c ≤ d) :
    ∃ q ∈ Set.Icc a b, ∃ t ∈ Set.Icc c d,
      ∀ q' ∈ Set.Icc a b, ∀ t' ∈ Set.Icc c d, bilateralNorm q t ≤ bilateralNorm q' t' := by
  let S : Set (ℝ × ℝ) := Set.Icc a b ×ˢ Set.Icc c d
  have hS : IsCompact S := isCompact_Icc.prod isCompact_Icc
  have hSne : S.Nonempty := ⟨(a, c), ⟨⟨le_rfl, hab⟩, ⟨le_rfl, hcd⟩⟩⟩
  have hsub : S ⊆ {p | p.1 ∈ Set.Ioo (0 : ℝ) 1} := by
    intro p hp
    exact ⟨ha.trans_le hp.1.1, hp.1.2.trans_lt hb⟩
  have hc : ContinuousOn (fun p : ℝ × ℝ => bilateralNorm p.1 p.2) S :=
    continuousOn_bilateralNorm.mono hsub
  obtain ⟨p, hp, hmin⟩ := hS.exists_isMinOn hSne hc
  refine ⟨p.1, hp.1, p.2, hp.2, ?_⟩
  intro q' hq' t' ht'
  exact (isMinOn_iff.mp hmin) (q', t') ⟨hq', ht'⟩

end Erdos513.Theta
