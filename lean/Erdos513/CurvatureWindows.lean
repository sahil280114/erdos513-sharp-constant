/-
Centered finite windows for the bilateral curvature profiles of Sections 11--12
of Howe--Huffman--Kohlmeyer--Kruer, Hexagon2611.00583v1.

The finite-window energy is the actual supremum over a complete angular period.
Its continuity and the approximation inequalities are proved here, not assumed.
-/
import Erdos513.CurvatureProfiles
import Mathlib.Topology.Order.Compact
import Mathlib.Algebra.Field.Periodic

namespace Erdos513.CurvatureProfiles

open scoped Topology BigOperators

def shift (w : Curvatures) (a : ℤ) : Curvatures := fun j => w (a + j)

@[simp] theorem positiveProduct_shift (w : Curvatures) (a k : ℤ) (n : ℕ) :
    positiveProduct (shift w a) k n = positiveProduct w (a + k) n := by
  simp [positiveProduct, shift, add_assoc]

@[simp] theorem negativeProduct_shift (w : Curvatures) (a k : ℤ) (n : ℕ) :
    negativeProduct (shift w a) k n = negativeProduct w (a + k) n := by
  simp [negativeProduct, shift, sub_eq_add_neg, add_assoc]

@[simp] theorem profileTerm_shift (w : Curvatures) (a k : ℤ) (x : ℝ) (n : ℕ) :
    profileTerm (shift w a) k x n = profileTerm w (a + k) x n := by
  simp [profileTerm]

@[simp] theorem truncatedProfile_shift (w : Curvatures) (a k : ℤ) (N : ℕ) (x : ℝ) :
    truncatedProfile (shift w a) k N x = truncatedProfile w (a + k) N x := by
  simp [truncatedProfile]

@[simp] theorem profile_shift (w : Curvatures) (a k : ℤ) (x : ℝ) :
    profile (shift w a) k x = profile w (a + k) x := by
  simp [profile]

/-- Extend a finite forward block by zero; only its stated coordinates are used
by the centered truncation below. -/
def extendWindow (N : ℕ) (v : Fin (2 * N + 1) → ℂ) (j : ℤ) : ℂ :=
  if h : 0 ≤ j ∧ j < (2 * N + 1 : ℕ) then v ⟨j.toNat, by omega⟩ else 0

@[fun_prop] theorem continuous_extendWindow (N : ℕ) : Continuous (extendWindow N) := by
  apply continuous_pi
  intro j
  by_cases h : 0 ≤ j ∧ j < (2 * N + 1 : ℕ)
  · simp only [extendWindow, dite_eq_left h]
    exact continuous_apply _
  · simp only [extendWindow, dite_eq_right h]
    exact continuous_const

def forwardWindow (w : Curvatures) (a : ℤ) (N : ℕ) : Fin (2 * N + 1) → ℂ :=
  fun i => w (a + (i.val : ℤ))

noncomputable def windowTruncation (N : ℕ) (v : Fin (2 * N + 1) → ℂ) (x : ℝ) : ℂ :=
  truncatedProfile (extendWindow N v) (N : ℤ) N x

@[fun_prop] theorem continuous_windowTruncation (N : ℕ) :
    Continuous (fun p : (Fin (2 * N + 1) → ℂ) × ℝ => windowTruncation N p.1 p.2) := by
  have hm : Continuous (fun p : (Fin (2 * N + 1) → ℂ) × ℝ =>
      (extendWindow N p.1, p.2)) :=
    ((continuous_extendWindow N).comp continuous_fst).prodMk continuous_snd
  exact (continuous_truncatedProfile (N : ℤ) N).comp
    (f := fun p : (Fin (2 * N + 1) → ℂ) × ℝ => (extendWindow N p.1, p.2)) hm

/-- The center of a length `2N+1` forward block is at index `a+N`.
This shift is necessary when closing a one-sided word. -/
theorem windowTruncation_forwardWindow (w : Curvatures) (a : ℤ) (N : ℕ) (x : ℝ) :
    windowTruncation N (forwardWindow w a N) x =
      truncatedProfile w (a + (N : ℤ)) N x := by
  change truncatedProfile (extendWindow N (forwardWindow w a N)) (N : ℤ) N x = _
  rw [← truncatedProfile_shift w a (N : ℤ) N x]
  apply truncatedProfile_congr_window
  intro j hj
  have hj0 : 0 ≤ j := by simp only [Set.mem_Icc] at hj; omega
  have hj1 : j < (2 * N + 1 : ℕ) := by
    simp only [Set.mem_Icc] at hj
    omega
  have hjall : 0 ≤ j ∧ j < (2 * N + 1 : ℕ) := ⟨hj0, hj1⟩
  rw [extendWindow, dite_eq_left hjall]
  change w (a + (j.toNat : ℤ)) = w (a + j)
  rw [Int.toNat_of_nonneg hj0]

/-- The supremum is over one full real angular period. -/
noncomputable def windowEnergy (N : ℕ) (v : Fin (2 * N + 1) → ℂ) : ℝ :=
  sSup ((fun x : ℝ => ‖windowTruncation N v x‖) '' Set.Icc 0 (2 * Real.pi))

@[fun_prop] theorem continuous_windowEnergy (N : ℕ) : Continuous (windowEnergy N) := by
  exact (isCompact_Icc : IsCompact (Set.Icc (0 : ℝ) (2 * Real.pi))).continuous_sSup
    ((continuous_windowTruncation N).norm)

theorem norm_windowTruncation_le_windowEnergy (N : ℕ) (v : Fin (2 * N + 1) → ℂ)
    {x : ℝ} (hx : x ∈ Set.Icc 0 (2 * Real.pi)) :
    ‖windowTruncation N v x‖ ≤ windowEnergy N v := by
  apply le_csSup
  · apply IsCompact.bddAbove
    have hc : Continuous (fun x : ℝ => windowTruncation N v x) :=
      (continuous_windowTruncation N).comp (f := fun x : ℝ => (v, x))
        (continuous_const.prodMk continuous_id)
    exact (isCompact_Icc : IsCompact (Set.Icc (0 : ℝ) (2 * Real.pi))).image hc.norm
  · exact ⟨x, hx, rfl⟩

theorem windowEnergy_le (N : ℕ) (v : Fin (2 * N + 1) → ℂ) {C : ℝ}
    (h : ∀ x ∈ Set.Icc 0 (2 * Real.pi), ‖windowTruncation N v x‖ ≤ C) :
    windowEnergy N v ≤ C := by
  apply csSup_le
  · refine ⟨‖windowTruncation N v 0‖, 0, ?_, rfl⟩
    exact ⟨le_rfl, by positivity⟩
  · rintro _ ⟨x, hx, rfl⟩
    exact h x hx

theorem windowEnergy_forwardWindow_le {w : Curvatures} {R C : ℝ}
    (hR : 0 ≤ R) (hR1 : R < 1) (hw : boundedBy w R) (a : ℤ) (N : ℕ)
    (hcap : ∀ x ∈ Set.Icc 0 (2 * Real.pi), ‖profile w (a + (N : ℤ)) x‖ ≤ C) :
    windowEnergy N (forwardWindow w a N) ≤ C + tailBound R N := by
  apply windowEnergy_le
  intro x hx
  rw [windowTruncation_forwardWindow]
  have he := norm_profile_sub_truncated_le hR hR1 hw (a + (N : ℤ)) N x
  have hc := hcap x hx
  have ht := norm_sub_norm_le (truncatedProfile w (a + (N : ℤ)) N x)
    (profile w (a + (N : ℤ)) x)
  rw [norm_sub_rev] at ht
  linarith

theorem norm_profile_le_windowEnergy_add_tail {w : Curvatures} {R : ℝ}
    (hR : 0 ≤ R) (hR1 : R < 1) (hw : boundedBy w R) (a : ℤ) (N : ℕ)
    {x : ℝ} (hx : x ∈ Set.Icc 0 (2 * Real.pi)) :
    ‖profile w (a + (N : ℤ)) x‖ ≤
      windowEnergy N (forwardWindow w a N) + tailBound R N := by
  have he := norm_profile_sub_truncated_le hR hR1 hw (a + (N : ℤ)) N x
  have hc := norm_windowTruncation_le_windowEnergy N (forwardWindow w a N) hx
  rw [windowTruncation_forwardWindow] at hc
  have ht := norm_sub_norm_le (profile w (a + (N : ℤ)) x)
    (truncatedProfile w (a + (N : ℤ)) N x)
  linarith

end Erdos513.CurvatureProfiles
