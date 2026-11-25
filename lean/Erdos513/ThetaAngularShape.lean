/-
The analytic angular sign-pattern argument from Section 4 of
Howe--Huffman--Kohlmeyer--Kruer, Hexagon2611.00583v1.
This generic calculus module uses actual derivatives, the intermediate value
theorem, and derivative monotonicity. No maximizer is assumed.
New formalization prepared with AI assistance, November 2026.
Released under the Apache License 2.0.
-/
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Topology.Order.IntermediateValue
import Mathlib.Tactic

namespace Erdos513.ThetaAngularShape

open Set

/-- The seven source sign certificates, together with the continuity needed
by the mean value and intermediate value theorems. Actual twice differentiable
functions satisfy the two continuity premises. -/
structure SignPattern (f : ℝ → ℝ) : Prop where
  continuous : ContinuousOn f (Icc (0:ℝ) 1)
  derivativeContinuous : ContinuousOn (deriv f) (Icc (0:ℝ) 1)
  first_positive_left : ∀ x ∈ Icc (0:ℝ) (62/100), 0 < deriv f x
  second_negative_central : ∀ x ∈ Icc (62/100:ℝ) (66/100), deriv (deriv f) x < 0
  first_negative_middle : ∀ x ∈ Icc (66/100:ℝ) (86/100), deriv f x < 0
  second_positive_right : ∀ x ∈ Icc (86/100:ℝ) (90/100), 0 < deriv (deriv f) x
  first_positive_right : ∀ x ∈ Icc (90/100:ℝ) 1, 0 < deriv f x
  first_positive_at_left : 0 < deriv f (633/1000)
  first_negative_at_right : deriv f (643/1000) < 0

variable {f : ℝ → ℝ}

theorem SignPattern.derivative_strictAnti_central (h : SignPattern f) :
    StrictAntiOn (deriv f) (Icc (62/100:ℝ) (66/100)) := by
  apply strictAntiOn_of_deriv_neg (convex_Icc _ _)
  · exact h.derivativeContinuous.mono (by intro x hx; constructor <;> linarith [hx.1,hx.2])
  · intro x hx
    exact h.second_negative_central x (interior_subset hx)

theorem SignPattern.derivative_strictMono_right (h : SignPattern f) :
    StrictMonoOn (deriv f) (Icc (86/100:ℝ) (90/100)) := by
  apply strictMonoOn_of_deriv_pos (convex_Icc _ _)
  · exact h.derivativeContinuous.mono (by intro x hx; constructor <;> linarith [hx.1,hx.2])
  · intro x hx
    exact h.second_positive_right x (interior_subset hx)

/-- In particular the derivative is injective on the entire closed source
bracket, not only at a selected interior zero. -/
theorem SignPattern.derivative_injective_bracket (h : SignPattern f) :
    Set.InjOn (deriv f) (Icc (633/1000:ℝ) (643/1000)) := by
  apply h.derivative_strictAnti_central.injOn.mono
  intro x hx
  constructor <;> linarith [hx.1,hx.2]

/-- The two strict endpoint signs and continuity give a unique actual zero
of the derivative in the open bracket. -/
theorem SignPattern.existsUnique_root (h : SignPattern f) :
    ∃! Y : ℝ, Y ∈ Ioo (633/1000:ℝ) (643/1000) ∧ deriv f Y = 0 := by
  have hc : ContinuousOn (deriv f) (Icc (633/1000:ℝ) (643/1000)) :=
    h.derivativeContinuous.mono (by intro x hx; constructor <;> linarith [hx.1,hx.2])
  have hmem : (0:ℝ) ∈ Icc (deriv f (643/1000)) (deriv f (633/1000)) :=
    ⟨h.first_negative_at_right.le,h.first_positive_at_left.le⟩
  obtain ⟨Y,hY,hzero⟩ := intermediate_value_Icc' (by norm_num : (633/1000:ℝ) ≤ 643/1000) hc hmem
  have hleft : (633/1000:ℝ) < Y := by
    apply lt_of_le_of_ne hY.1
    intro heq
    have hp := h.first_positive_at_left
    rw [heq,hzero] at hp
    exact (lt_irrefl 0 hp)
  have hright : Y < (643/1000:ℝ) := by
    apply lt_of_le_of_ne hY.2
    intro heq
    have hn := h.first_negative_at_right
    rw [← heq,hzero] at hn
    exact (lt_irrefl 0 hn)
  refine ⟨Y,⟨⟨hleft,hright⟩,hzero⟩,?_⟩
  intro Z hZ
  exact h.derivative_injective_bracket ⟨hZ.1.1.le,hZ.1.2.le⟩ hY (hZ.2.trans hzero.symm)

theorem SignPattern.derivative_positive_before_root (h : SignPattern f) {Y x : ℝ}
    (hY : Y ∈ Icc (633/1000:ℝ) (643/1000)) (hzero : deriv f Y = 0)
    (hx : x ∈ Ico (0:ℝ) Y) : 0 < deriv f x := by
  by_cases hleft : x ≤ 62/100
  · exact h.first_positive_left x ⟨hx.1,hleft⟩
  · have hxc : x ∈ Icc (62/100:ℝ) (66/100) := by
      constructor <;> linarith [hY.1,hY.2,hx.2]
    have hYc : Y ∈ Icc (62/100:ℝ) (66/100) := by
      constructor <;> linarith [hY.1,hY.2]
    have hp := h.derivative_strictAnti_central hxc hYc hx.2
    simpa only [hzero] using hp

theorem SignPattern.derivative_negative_after_root (h : SignPattern f) {Y x : ℝ}
    (hY : Y ∈ Icc (633/1000:ℝ) (643/1000)) (hzero : deriv f Y = 0)
    (hx : x ∈ Ioc Y (86/100:ℝ)) : deriv f x < 0 := by
  by_cases hcentral : x ≤ 66/100
  · have hxc : x ∈ Icc (62/100:ℝ) (66/100) := by
      constructor <;> linarith [hY.1,hY.2,hx.1]
    have hYc : Y ∈ Icc (62/100:ℝ) (66/100) := by
      constructor <;> linarith [hY.1,hY.2]
    have hn := h.derivative_strictAnti_central hYc hxc hx.1
    simpa only [hzero] using hn
  · exact h.first_negative_middle x ⟨by linarith,hx.2⟩

theorem SignPattern.strictMono_before_root (h : SignPattern f) {Y : ℝ}
    (hY : Y ∈ Icc (633/1000:ℝ) (643/1000)) (hzero : deriv f Y = 0) :
    StrictMonoOn f (Icc (0:ℝ) Y) := by
  apply strictMonoOn_of_deriv_pos (convex_Icc _ _)
  · exact h.continuous.mono (by intro x hx; constructor <;> linarith [hx.1,hx.2,hY.2])
  · intro x hx
    have hi : x ∈ Ioo (0:ℝ) Y := by simpa only [interior_Icc] using hx
    exact h.derivative_positive_before_root hY hzero ⟨hi.1.le,hi.2⟩

theorem SignPattern.strictAnti_after_root (h : SignPattern f) {Y : ℝ}
    (hY : Y ∈ Icc (633/1000:ℝ) (643/1000)) (hzero : deriv f Y = 0) :
    StrictAntiOn f (Icc Y (86/100:ℝ)) := by
  apply strictAntiOn_of_deriv_neg (convex_Icc _ _)
  · exact h.continuous.mono (by intro x hx; constructor <;> linarith [hx.1,hx.2,hY.1])
  · intro x hx
    have hi : x ∈ Ioo Y (86/100:ℝ) := by simpa only [interior_Icc] using hx
    exact h.derivative_negative_after_root hY hzero ⟨hi.1,hi.2.le⟩

theorem SignPattern.strictMono_final (h : SignPattern f) :
    StrictMonoOn f (Icc (90/100:ℝ) 1) := by
  apply strictMonoOn_of_deriv_pos (convex_Icc _ _)
  · exact h.continuous.mono (by intro x hx; constructor <;> linarith [hx.1,hx.2])
  · intro x hx
    exact h.first_positive_right x (interior_subset hx)

/-- An increasing derivative prevents an interior value from exceeding both
endpoint values. This is the one-dimensional convexity argument proved
directly from the mean value theorem. -/
theorem le_max_endpoints_of_derivative_strictMono {a b x : ℝ}
    (hc : ContinuousOn f (Icc a b)) (hd : StrictMonoOn (deriv f) (Icc a b))
    (hx : x ∈ Icc a b) : f x ≤ max (f a) (f b) := by
  by_cases hsign : 0 ≤ deriv f x
  · have hi : StrictMonoOn f (Icc x b) := by
      apply strictMonoOn_of_deriv_pos (convex_Icc _ _)
      · exact hc.mono (by intro z hz; exact ⟨hx.1.trans hz.1,hz.2⟩)
      · intro z hz
        have hz' : z ∈ Ioo x b := by simpa only [interior_Icc] using hz
        exact hsign.trans_lt (hd hx ⟨hx.1.trans hz'.1.le,hz'.2.le⟩ hz'.1)
    exact (hi.monotoneOn ⟨le_rfl,hx.2⟩ ⟨hx.2,le_rfl⟩ hx.2).trans (le_max_right _ _)
  · have hi : StrictAntiOn f (Icc a x) := by
      apply strictAntiOn_of_deriv_neg (convex_Icc _ _)
      · exact hc.mono (by intro z hz; exact ⟨hz.1,hz.2.trans hx.2⟩)
      · intro z hz
        have hz' : z ∈ Ioo a x := by simpa only [interior_Icc] using hz
        exact (hd ⟨hz'.1.le,hz'.2.le.trans hx.2⟩ hx hz'.2).trans (lt_of_not_ge hsign)
    exact (hi.antitoneOn ⟨le_rfl,hx.1⟩ ⟨hx.1,le_rfl⟩ hx.1).trans (le_max_left _ _)

theorem SignPattern.le_root_before (h : SignPattern f) {Y x : ℝ}
    (hY : Y ∈ Icc (633/1000:ℝ) (643/1000)) (hzero : deriv f Y = 0)
    (hx : x ∈ Icc (0:ℝ) (86/100)) : f x ≤ f Y := by
  rcases le_total x Y with hxy | hyx
  · exact (h.strictMono_before_root hY hzero).monotoneOn
      ⟨hx.1,hxy⟩ ⟨by linarith [hY.1],le_rfl⟩ hxy
  · exact (h.strictAnti_after_root hY hzero).antitoneOn
      ⟨le_rfl,by linarith [hY.2]⟩ ⟨hyx,hx.2⟩ hyx

/-- The first stationary point is a strict maximum on the entire initial
part of the angular interval. -/
theorem SignPattern.lt_root_before (h : SignPattern f) {Y x : ℝ}
    (hY : Y ∈ Icc (633/1000:ℝ) (643/1000)) (hzero : deriv f Y = 0)
    (hx : x ∈ Icc (0:ℝ) (86/100)) (hne : x ≠ Y) : f x < f Y := by
  rcases lt_or_gt_of_ne hne with hxy | hyx
  · exact h.strictMono_before_root hY hzero
      ⟨hx.1,hxy.le⟩ ⟨by linarith [hY.1],le_rfl⟩ hxy
  · exact h.strictAnti_after_root hY hzero
      ⟨le_rfl,by linarith [hY.2]⟩ ⟨hyx.le,hx.2⟩ hyx

theorem SignPattern.root_unique_before (h : SignPattern f) {Y x : ℝ}
    (hY : Y ∈ Icc (633/1000:ℝ) (643/1000)) (hzero : deriv f Y = 0)
    (hx : x ∈ Icc (0:ℝ) (86/100)) (hxzero : deriv f x = 0) : x = Y := by
  by_contra hne
  rcases lt_or_gt_of_ne hne with hxy | hyx
  · have hp := h.derivative_positive_before_root hY hzero ⟨hx.1,hxy⟩
    rw [hxzero] at hp
    exact lt_irrefl 0 hp
  · have hn := h.derivative_negative_after_root hY hzero ⟨hyx,hx.2⟩
    rw [hxzero] at hn
    exact lt_irrefl 0 hn

/-- The only candidates for the global maximum are the unique first peak
and the endpoint `1`. The later turning interval is handled by its strictly
increasing derivative, not by assuming a global maximizer. -/
theorem SignPattern.le_max_endpoint_root (h : SignPattern f) {Y x : ℝ}
    (hY : Y ∈ Icc (633/1000:ℝ) (643/1000)) (hzero : deriv f Y = 0)
    (hx : x ∈ Icc (0:ℝ) 1) : f x ≤ max (f 1) (f Y) := by
  by_cases hfirst : x ≤ 86/100
  · exact (h.le_root_before hY hzero ⟨hx.1,hfirst⟩).trans (le_max_right _ _)
  · by_cases hmiddle : x ≤ 90/100
    · have hm : f x ≤ max (f (86/100)) (f (90/100)) :=
        le_max_endpoints_of_derivative_strictMono
          (h.continuous.mono (by intro z hz; constructor <;> linarith [hz.1,hz.2]))
          h.derivative_strictMono_right ⟨by linarith,hmiddle⟩
      apply hm.trans
      apply max_le
      · exact (h.le_root_before hY hzero (by norm_num : (86/100:ℝ) ∈ Icc 0 (86/100))).trans
          (le_max_right _ _)
      · have ht := h.strictMono_final.monotoneOn
          (by norm_num : (90/100:ℝ) ∈ Icc (90/100) 1)
          (by norm_num : (1:ℝ) ∈ Icc (90/100) 1) (by norm_num : (90/100:ℝ) ≤ 1)
        exact ht.trans (le_max_left _ _)
    · have ht := h.strictMono_final.monotoneOn ⟨by linarith,hx.2⟩
        (by norm_num : (1:ℝ) ∈ Icc (90/100) 1) hx.2
      exact ht.trans (le_max_left _ _)

/-- At an equal-height critical point in the source bracket, the endpoint
value bounds the actual function on the entire unit interval. -/
theorem SignPattern.le_endpoint_of_root_equal (h : SignPattern f) {Y : ℝ}
    (hY : Y ∈ Icc (633/1000:ℝ) (643/1000)) (hzero : deriv f Y = 0)
    (hequal : f 1 = f Y) : ∀ x ∈ Icc (0:ℝ) 1, f x ≤ f 1 := by
  intro x hx
  have hb := h.le_max_endpoint_root hY hzero hx
  simpa only [← hequal,max_self] using hb

/-- Existence, location, uniqueness of the first critical maximum, its
strict peak property, and the global two-candidate bound. -/
theorem SignPattern.exists_unique_peak_and_global_bound (h : SignPattern f) :
    ∃ Y : ℝ, Y ∈ Ioo (633/1000:ℝ) (643/1000) ∧ deriv f Y = 0 ∧
      (∀ x ∈ Icc (0:ℝ) (86/100), deriv f x = 0 → x = Y) ∧
      (∀ x ∈ Icc (0:ℝ) (86/100), x ≠ Y → f x < f Y) ∧
      (∀ x ∈ Icc (0:ℝ) 1, f x ≤ max (f 1) (f Y)) := by
  obtain ⟨Y,hY,_⟩ := h.existsUnique_root
  have hYc : Y ∈ Icc (633/1000:ℝ) (643/1000) := ⟨hY.1.1.le,hY.1.2.le⟩
  exact ⟨Y,hY.1,hY.2,
    fun _ hx hz => h.root_unique_before hYc hY.2 hx hz,
    fun _ hx hn => h.lt_root_before hYc hY.2 hx hn,
    fun _ hx => h.le_max_endpoint_root hYc hY.2 hx⟩

/-- The later turning point exists and is unique; its derivative crosses in
the opposite direction, so it is the valley rather than another peak. -/
theorem SignPattern.existsUnique_valley_root (h : SignPattern f) :
    ∃! M : ℝ, M ∈ Ioo (86/100:ℝ) (90/100) ∧ deriv f M = 0 := by
  have hc : ContinuousOn (deriv f) (Icc (86/100:ℝ) (90/100)) :=
    h.derivativeContinuous.mono (by intro x hx; constructor <;> linarith [hx.1,hx.2])
  have hl : deriv f (86/100) < 0 := h.first_negative_middle _ (by norm_num)
  have hr : 0 < deriv f (90/100) := h.first_positive_right _ (by norm_num)
  obtain ⟨M,hM,hzero⟩ := intermediate_value_Icc (by norm_num : (86/100:ℝ) ≤ 90/100) hc
    (show (0:ℝ) ∈ Icc (deriv f (86/100)) (deriv f (90/100)) from ⟨hl.le,hr.le⟩)
  have hleft : (86/100:ℝ) < M := by
    apply lt_of_le_of_ne hM.1
    intro heq
    rw [heq,hzero] at hl
    exact lt_irrefl 0 hl
  have hright : M < (90/100:ℝ) := by
    apply lt_of_le_of_ne hM.2
    intro heq
    rw [← heq,hzero] at hr
    exact lt_irrefl 0 hr
  refine ⟨M,⟨⟨hleft,hright⟩,hzero⟩,?_⟩
  intro Z hZ
  exact h.derivative_strictMono_right.injOn ⟨hZ.1.1.le,hZ.1.2.le⟩ hM (hZ.2.trans hzero.symm)

theorem SignPattern.strictAnti_peak_to_valley (h : SignPattern f) {Y M : ℝ}
    (hY : Y ∈ Icc (633/1000:ℝ) (643/1000)) (hYzero : deriv f Y = 0)
    (hM : M ∈ Icc (86/100:ℝ) (90/100)) (hMzero : deriv f M = 0) :
    StrictAntiOn f (Icc Y M) := by
  apply strictAntiOn_of_deriv_neg (convex_Icc _ _)
  · exact h.continuous.mono (by intro x hx; constructor <;> linarith [hx.1,hx.2,hY.1,hM.2])
  · intro x hx
    have hi : x ∈ Ioo Y M := by simpa only [interior_Icc] using hx
    by_cases hleft : x ≤ 86/100
    · exact h.derivative_negative_after_root hY hYzero ⟨hi.1,hleft⟩
    · have hp := h.derivative_strictMono_right
        (show x ∈ Icc (86/100:ℝ) (90/100) from ⟨by linarith,hi.2.le.trans hM.2⟩) hM hi.2
      simpa only [hMzero] using hp

theorem SignPattern.strictMono_after_valley (h : SignPattern f) {M : ℝ}
    (hM : M ∈ Icc (86/100:ℝ) (90/100)) (hMzero : deriv f M = 0) :
    StrictMonoOn f (Icc M 1) := by
  apply strictMonoOn_of_deriv_pos (convex_Icc _ _)
  · exact h.continuous.mono (by intro x hx; constructor <;> linarith [hx.1,hx.2,hM.1])
  · intro x hx
    have hi : x ∈ Ioo M (1:ℝ) := by simpa only [interior_Icc] using hx
    by_cases hright : 90/100 ≤ x
    · exact h.first_positive_right x ⟨hright,hi.2.le⟩
    · have hp := h.derivative_strictMono_right hM
        (show x ∈ Icc (86/100:ℝ) (90/100) from ⟨hM.1.trans hi.1.le,by linarith⟩) hi.1
      simpa only [hMzero] using hp

theorem SignPattern.critical_points_exactly (h : SignPattern f) {Y M x : ℝ}
    (hY : Y ∈ Icc (633/1000:ℝ) (643/1000)) (hYzero : deriv f Y = 0)
    (hM : M ∈ Icc (86/100:ℝ) (90/100)) (hMzero : deriv f M = 0)
    (hx : x ∈ Icc (0:ℝ) 1) : deriv f x = 0 ↔ x=Y ∨ x=M := by
  constructor
  · intro hz
    by_cases hleft : x ≤ 86/100
    · exact Or.inl (h.root_unique_before hY hYzero ⟨hx.1,hleft⟩ hz)
    · by_cases hright : 90/100 ≤ x
      · have hp := h.first_positive_right x ⟨hright,hx.2⟩
        rw [hz] at hp
        exact False.elim (lt_irrefl 0 hp)
      · exact Or.inr (h.derivative_strictMono_right.injOn ⟨by linarith,by linarith⟩ hM
          (hz.trans hMzero.symm))
  · rintro (rfl | rfl) <;> assumption

/-- Complete angular shape: one interior peak, one later valley, strict
increase/decrease/increase, and no further critical points on the unit interval. -/
theorem SignPattern.complete_shape (h : SignPattern f) :
    ∃ Y M : ℝ, Y ∈ Ioo (633/1000:ℝ) (643/1000) ∧
      M ∈ Ioo (86/100:ℝ) (90/100) ∧ deriv f Y = 0 ∧ deriv f M = 0 ∧
      StrictMonoOn f (Icc (0:ℝ) Y) ∧ StrictAntiOn f (Icc Y M) ∧ StrictMonoOn f (Icc M 1) ∧
      (∀ x ∈ Icc (0:ℝ) 1, deriv f x = 0 ↔ x=Y ∨ x=M) ∧
      (∀ x ∈ Icc (0:ℝ) 1, f x ≤ max (f 1) (f Y)) := by
  obtain ⟨Y,hY,_⟩ := h.existsUnique_root
  obtain ⟨M,hM,_⟩ := h.existsUnique_valley_root
  have hYc : Y ∈ Icc (633/1000:ℝ) (643/1000) := ⟨hY.1.1.le,hY.1.2.le⟩
  have hMc : M ∈ Icc (86/100:ℝ) (90/100) := ⟨hM.1.1.le,hM.1.2.le⟩
  exact ⟨Y,M,hY.1,hM.1,hY.2,hM.2,h.strictMono_before_root hYc hY.2,
    h.strictAnti_peak_to_valley hYc hY.2 hMc hM.2,h.strictMono_after_valley hMc hM.2,
    fun _ hx => h.critical_points_exactly hYc hY.2 hMc hM.2 hx,
    fun _ hx => h.le_max_endpoint_root hYc hY.2 hx⟩

end Erdos513.ThetaAngularShape
