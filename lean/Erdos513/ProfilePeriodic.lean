/-
Actual Gaussian-profile periodic closing for Section 12 of
Howe--Huffman--Kohlmeyer--Kruer, Hexagon2611.00583v1.

A strict cap for a bilateral sequence in a compact curvature alphabet is
transferred to a periodic bilateral sequence. The finite-window approximation,
its angular supremum and its uniform error are the actual profile quantities.
-/
import Erdos513.CurvatureWindows
import Erdos513.PeriodicApproximation
import Mathlib.Data.Nat.Periodic

namespace Erdos513.CurvatureProfiles

open Filter
open scoped Topology

theorem phase_periodic (n : ℕ) : Function.Periodic (phase n) (2 * Real.pi) := by
  intro x
  unfold phase
  have he : ((((2 * (n : ℝ) + 1) * (x + 2 * Real.pi) : ℝ) : ℂ) * Complex.I) =
      ((((2 * (n : ℝ) + 1) * x : ℝ) : ℂ) * Complex.I) +
      ((2 * n + 1 : ℕ) : ℂ) * (2 * Real.pi * Complex.I) := by
    push_cast
    ring
  rw [he, Complex.exp_add, Complex.exp_nat_mul_two_pi_mul_I, mul_one]

theorem phase_neg_add_period (n : ℕ) (x : ℝ) :
    phase n (-(x + 2 * Real.pi)) = phase n (-x) := by
  simpa only [zero_sub] using (phase_periodic n).const_sub (0 : ℝ) x

theorem profile_periodic_angle (w : Curvatures) (k : ℤ) :
    Function.Periodic (profile w k) (2 * Real.pi) := by
  intro x
  apply tsum_congr
  intro n
  simp only [profileTerm, phase_periodic n x, phase_neg_add_period]

theorem profile_periodic_index {w : Curvatures} {L : ℤ}
    (hw : Function.Periodic w L) (x : ℝ) :
    Function.Periodic (fun k : ℤ => profile w k x) L := by
  intro k
  have hs : shift w L = w := by
    funext j
    simpa only [shift, add_comm] using hw j
  have hp := profile_shift w L k x
  rw [hs] at hp
  simpa only [add_comm] using hp.symm

/-- Extend a natural-number periodic word to all integer indices. -/
def periodicExtension (v : ℕ → ℂ) (L : ℕ) : Curvatures :=
  fun j => v (j % (L : ℤ)).toNat

theorem periodicExtension_periodic (v : ℕ → ℂ) (L : ℕ) :
    Function.Periodic (periodicExtension v L) (L : ℤ) := by
  intro j
  simp only [periodicExtension, Int.add_emod_right]

@[simp] theorem periodicExtension_nat (v : ℕ → ℂ) (L : ℕ)
    (hv : Function.Periodic v L) (k : ℕ) :
    periodicExtension v L (k : ℤ) = v k := by
  rw [periodicExtension, ← Int.natCast_mod, Int.toNat_natCast]
  exact hv.map_mod_nat k

theorem forwardWindow_periodicExtension (v : ℕ → ℂ) (L : ℕ)
    (hv : Function.Periodic v L) (k N : ℕ) :
    forwardWindow (periodicExtension v L) (k : ℤ) N =
      Periodic.window v (2 * N + 1) k := by
  funext i
  change periodicExtension v L ((k : ℤ) + (i.val : ℤ)) = v (k + i.val)
  rw [← Nat.cast_add, periodicExtension_nat v L hv]

/-- Periodic closing for the actual infinite half-angle profiles. In particular,
the result permits curvature zero and imposes no nonvanishing hypothesis.

The assumption here is a cap on profiles of an already given curvature sequence;
constructing that sequence from an arbitrary entire function is a separate step. -/
theorem exists_periodic_profile_cap
    (K : Set ℂ) (hK : IsCompact K) {R C A : ℝ}
    (hKR : ∀ z ∈ K, ‖z‖ ≤ R) (hR1 : R < 1)
    (w : Curvatures) (hwK : ∀ j, w j ∈ K) (hCA : C < A)
    (hwcap : ∀ k : ℤ, ∀ x : ℝ, ‖profile w k x‖ ≤ C) :
    ∃ (L : ℕ) (v : Curvatures), 0 < L ∧
      (∀ j, v j ∈ K) ∧ Function.Periodic v (L : ℤ) ∧
      (∀ k : ℤ, ∀ x : ℝ, ‖profile v k x‖ < A) := by
  have hwR : boundedBy w R := fun j => hKR _ (hwK j)
  have hR : 0 ≤ R := (norm_nonneg (w 0)).trans (hwR 0)
  obtain ⟨N, hN⟩ := ((tendsto_tailBound_zero hR hR1).eventually_lt_const
    (show (0 : ℝ) < (A - C) / 3 by linarith)).exists
  have hslack : C + tailBound R N < A - tailBound R N := by linarith
  have hF : Continuous (fun u : Fin (2 * N + 1) → K =>
      windowEnergy N (fun i => (u i : ℂ))) := by
    apply (continuous_windowEnergy N).comp
      (f := fun u : Fin (2 * N + 1) → K => fun i => (u i : ℂ))
    fun_prop
  have hlocal : ∀ k : ℕ,
      windowEnergy N (Periodic.window (fun n : ℕ => w (n : ℤ)) (2 * N + 1) k) ≤
        C + tailBound R N := by
    intro k
    have hwin : Periodic.window (fun n : ℕ => w (n : ℤ)) (2 * N + 1) k =
        forwardWindow w (k : ℤ) N := by
      funext i
      simp only [Periodic.window, forwardWindow, Nat.cast_add]
    rw [hwin]
    exact windowEnergy_forwardWindow_le hR hR1 hwR (k : ℤ) N
      (fun x _ => hwcap _ x)
  obtain ⟨L, v, hL, hvK, hv, hvF⟩ := Periodic.exists_periodic_in_compact_set
    K hK (fun n : ℕ => w (n : ℤ)) (fun n => hwK _) (2 * N + 1)
    (windowEnergy N) hF hslack hlocal
  let vZ := periodicExtension v L
  have hvZK : ∀ j, vZ j ∈ K := fun j => hvK _
  have hvZR : boundedBy vZ R := fun j => hKR _ (hvZK j)
  have hvZper : Function.Periodic vZ (L : ℤ) := periodicExtension_periodic v L
  refine ⟨L, vZ, hL, hvZK, hvZper, ?_⟩
  intro k x
  obtain ⟨y, hy, hxy⟩ := (profile_periodic_angle vZ k).exists_mem_Ico₀
    (by positivity : (0 : ℝ) < 2 * Real.pi) x
  rw [hxy]
  obtain ⟨j, hj, hkj⟩ := (profile_periodic_index hvZper y).exists_mem_Ico
    (by exact_mod_cast hL : (0 : ℤ) < (L : ℤ)) k (N : ℤ)
  rw [hkj]
  let a : ℕ := (j - (N : ℤ)).toNat
  have ha : (a : ℤ) + (N : ℤ) = j := by
    dsimp [a]
    rw [Int.toNat_of_nonneg (by linarith [hj.1])]
    ring
  rw [← ha]
  have herr := norm_profile_le_windowEnergy_add_tail hR hR1 hvZR (a : ℤ) N
    (show y ∈ Set.Icc 0 (2 * Real.pi) from ⟨hy.1, hy.2.le⟩)
  have hwin : forwardWindow vZ (a : ℤ) N = Periodic.window v (2 * N + 1) a :=
    forwardWindow_periodicExtension v L hv a N
  rw [hwin] at herr
  have hclosed := hvF a
  linarith

end Erdos513.CurvatureProfiles
