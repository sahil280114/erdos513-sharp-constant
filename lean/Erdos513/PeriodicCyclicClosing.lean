/-
Periodic closing in the exact finite cyclic convention used by Section12.
Based on Howe--Huffman--Kohlmeyer--Kruer, Hexagon2611.00583v1.
The input is an already localized bilateral curvature profile. The reduction
from an arbitrary entire function to that input remains a separate obligation.
-/
import Erdos513.ProfilePeriodic
import Erdos513.CurvatureMeanTest
import Erdos513.LocalizationGeometry

namespace Erdos513.PeriodicCyclicClosing

open CurvatureProfiles CurvatureVariations CurvatureMeanTest

noncomputable section

def cyclicRestriction (u : ℤ → ℂ) (N : ℕ) (k : ZMod N) : ℂ := u (k.val:ℤ)

theorem periodic_emod {u : ℤ → ℂ} {p : ℤ} (hu : Function.Periodic u p) (j : ℤ) :
    u (j%p)=u j := by
  have he : j%p=j-(j/p)*p := by
    have h := Int.emod_add_mul_ediv j p
    linear_combination h
  rw [he]
  exact hu.sub_int_mul_eq (j/p)

theorem lift_cyclicRestriction {N : ℕ} [NeZero N] {u : ℤ → ℂ}
    (hu : Function.Periodic u (N:ℤ)) : lift (cyclicRestriction u N) = u := by
  funext j
  change u (((j:ZMod N).val):ℤ)=u j
  rw [ZMod.val_intCast]
  exact periodic_emod hu j

theorem cyclicProfile_restriction {N : ℕ} [NeZero N] {u : ℤ → ℂ}
    (hu : Function.Periodic u (N:ℤ)) (k : ZMod N) (x : ℝ) :
    cyclicProfile (cyclicRestriction u N) x k = profile u (k.val:ℤ) x := by
  rw [cyclicProfile,lift_cyclicRestriction hu]

/-- Periodic closing yields an actual finite cyclic sequence, with the same
compact alphabet and a strict cap on every actual infinite profile. -/
theorem exists_cyclic_profile_cap
    (K : Set ℂ) (hK : IsCompact K) {R C A : ℝ}
    (hKR : ∀ z ∈ K, ‖z‖ ≤ R) (hR1 : R < 1)
    (u : Curvatures) (huK : ∀ j, u j ∈ K) (hCA : C < A)
    (hcap : ∀ k : ℤ, ∀ x : ℝ, ‖profile u k x‖ ≤ C) :
    ∃ (N : ℕ) (hN : 0 < N) (v : ZMod N → ℂ),
      (∀ k, v k ∈ K) ∧
      (letI : NeZero N := ⟨hN.ne'⟩; ∀ k x, ‖cyclicProfile v x k‖ < A) := by
  obtain ⟨N,v,hN,hvK,hper,hv⟩ :=
    exists_periodic_profile_cap K hK hKR hR1 u huK hCA hcap
  letI : NeZero N := ⟨hN.ne'⟩
  refine ⟨N,hN,cyclicRestriction v N,fun k => hvK _,?_⟩
  intro k x
  rw [cyclicProfile_restriction hper]
  exact hv _ _

/-- The closed curvature alphabet used by the perturbative comparison. -/
def perturbationAlphabet (w : ℂ) : Set ℂ :=
  Metric.closedBall (0:ℂ) SpectralTail.radius ∩
    Metric.closedBall w ScalarComparison.epsilon

theorem perturbationAlphabet_mem (w z : ℂ) :
    z ∈ perturbationAlphabet w ↔
      ‖z‖ ≤ SpectralTail.radius ∧ ‖z-w‖ ≤ ScalarComparison.epsilon := by
  simp [perturbationAlphabet,Metric.mem_closedBall,dist_eq_norm]

theorem perturbationAlphabet_compact (w : ℂ) : IsCompact (perturbationAlphabet w) :=
  (isCompact_closedBall (0:ℂ) SpectralTail.radius).inter_right Metric.isClosed_closedBall

/-- A localized bilateral strict cap produces a finite periodic deviation
with exactly the radius and epsilon hypotheses used by the spectral proof. -/
theorem exists_cyclic_deviation_cap {q t C A : ℝ}
    (hq : q ∈ Set.Icc (28010/100000:ℝ) (28040/100000:ℝ))
    (ht : t ∈ Set.Icc (43450/100000:ℝ) (43472/100000:ℝ))
    (u : Curvatures)
    (hu : ∀ j, ‖u j-LocalizationGeometry.center‖ ≤ (1/40:ℝ))
    (hCA : C < A) (hcap : ∀ k x, ‖profile u k x‖ ≤ C) :
    ∃ (N : ℕ) (hN : 0 < N) (v : ZMod N → ℂ),
      (∀ k, ‖(q:ℂ)*Theta.arc t+v k‖ ≤ SpectralTail.radius) ∧
      (∀ k, ‖v k‖ ≤ ScalarComparison.epsilon) ∧
      (letI : NeZero N := ⟨hN.ne'⟩;
        ∀ k x, ‖fullProfile ((q:ℂ)*Theta.arc t) v x k‖ < A) := by
  let w := (q:ℂ)*Theta.arc t
  have huK : ∀ j, u j ∈ perturbationAlphabet w := by
    intro j
    rw [perturbationAlphabet_mem]
    have h := LocalizationGeometry.localized_disk_bounds hq ht (hu j)
    exact ⟨h.1.le,h.2.le⟩
  obtain ⟨N,hN,v,hvK,hv⟩ := exists_cyclic_profile_cap
    (perturbationAlphabet w) (perturbationAlphabet_compact w)
    (fun z hz => ((perturbationAlphabet_mem w z).mp hz).1)
    SpectralTail.radius_lt_one u huK hCA hcap
  letI : NeZero N := ⟨hN.ne'⟩
  refine ⟨N,hN,fun k => v k-w,?_,?_,?_⟩
  · intro k
    simpa [w] using ((perturbationAlphabet_mem w (v k)).mp (hvK k)).1
  · intro k
    exact ((perturbationAlphabet_mem w (v k)).mp (hvK k)).2
  · intro k x
    simpa [fullProfile,w] using hv k x

end
end Erdos513.PeriodicCyclicClosing
