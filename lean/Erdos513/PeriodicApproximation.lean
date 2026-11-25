/-
Compact-alphabet periodic approximation for the finite-window closing argument
in Section 12 of Howe--Huffman--Kohlmeyer--Kruer, Hexagon 2611.00583v1.
New formalization prepared with AI assistance, November 2026.
Released under the Apache License 2.0.
-/
import Erdos513.Periodic
import Mathlib.Topology.MetricSpace.Pseudo.Basic
import Mathlib.Topology.MetricSpace.Pseudo.Pi
import Mathlib.Topology.UniformSpace.HeineCantor

namespace Erdos513.Periodic

variable {α β : Type*}

/-- Closing a quantized word preserves every strict finite-window energy bound.
No topological assumptions are needed for this finite-alphabet step. -/
theorem exists_periodic_of_quantization [Finite β] (u : ℕ → α) (n : ℕ)
    (encode : α → β) (decode : β → α) (F : (Fin n → α) → ℝ) (A : ℝ)
    (hu : ∀ k, F (fun i => decode (encode (u (k + i.val)))) < A) :
    ∃ (L : ℕ) (v : ℕ → α), 0 < L ∧
      (∀ k, v (k + L) = v k) ∧ (∀ k, F (window v n k) < A) := by
  obtain ⟨L, w, hL, hw, henergy⟩ := exists_periodic_satisfying
    (fun k => encode (u k)) n (fun x => F (fun i => decode (x i)) < A) hu
  refine ⟨L, fun k => decode (w k), hL, ?_, ?_⟩
  · intro k
    exact congrArg decode (hw k)
  · exact henergy

/-- A continuous finite-window energy on a compact metric alphabet admits a
periodic word obeying any strictly larger cap than the original infinite word.

The finite-window hypothesis is explicit: this theorem does not assert that
an infinite-profile energy is continuous in finitely many coordinates. -/
theorem exists_periodic_of_compact_energy [PseudoMetricSpace α] [CompactSpace α]
    (u : ℕ → α) (n : ℕ) (F : (Fin n → α) → ℝ) (hF : Continuous F)
    {C A : ℝ} (hCA : C < A) (hu : ∀ k, F (window u n k) ≤ C) :
    ∃ (L : ℕ) (v : ℕ → α), 0 < L ∧
      (∀ k, v (k + L) = v k) ∧ (∀ k, F (window v n k) < A) := by
  classical
  have huc : UniformContinuous F := CompactSpace.uniformContinuous_of_continuous hF
  obtain ⟨δ, hδ, hδF⟩ := Metric.uniformContinuous_iff.1 huc (A - C) (sub_pos.mpr hCA)
  obtain ⟨s, _, hs, hcover⟩ := finite_cover_balls_of_compact
    (isCompact_univ : IsCompact (Set.univ : Set α)) hδ
  let : Fintype s := hs.fintype
  have happrox : ∀ x : α, ∃ y : s, dist (y : α) x < δ := by
    intro x
    obtain ⟨y, hy⟩ := Set.mem_iUnion.1 (hcover (Set.mem_univ x))
    obtain ⟨hys, hball⟩ := Set.mem_iUnion.1 hy
    exact ⟨⟨y, hys⟩, by simpa only [Metric.mem_ball, dist_comm] using hball⟩
  choose encode hencode using happrox
  apply exists_periodic_of_quantization u n encode Subtype.val F A
  intro k
  have hd : dist (fun i : Fin n => (encode (u (k + i.val)) : α)) (window u n k) < δ := by
    apply (dist_pi_lt_iff hδ).2
    intro i
    exact hencode (u (k + i.val))
  have he := hδF hd
  rw [Real.dist_eq] at he
  have hdiff := lt_of_le_of_lt (le_abs_self _) he
  have hc := hu k
  linarith

/-- Set-valued version: every value of the resulting periodic word remains in
the specified compact set. Continuity is required only on its finite product. -/
theorem exists_periodic_in_compact_set [PseudoMetricSpace α]
    (K : Set α) (hK : IsCompact K) (u : ℕ → α) (huK : ∀ k, u k ∈ K)
    (n : ℕ) (F : (Fin n → α) → ℝ)
    (hF : Continuous (fun x : Fin n → K => F (fun i => (x i : α))))
    {C A : ℝ} (hCA : C < A) (hu : ∀ k, F (window u n k) ≤ C) :
    ∃ (L : ℕ) (v : ℕ → α), 0 < L ∧
      (∀ k, v k ∈ K) ∧ (∀ k, v (k + L) = v k) ∧
      (∀ k, F (window v n k) < A) := by
  let : CompactSpace K := isCompact_iff_compactSpace.mp hK
  obtain ⟨L, w, hL, hw, he⟩ := exists_periodic_of_compact_energy
    (fun k => (⟨u k, huK k⟩ : K)) n (fun x => F (fun i => (x i : α))) hF hCA hu
  refine ⟨L, fun k => (w k : α), hL, fun k => (w k).property, ?_, he⟩
  intro k
  exact congrArg Subtype.val (hw k)

/-- Transfer periodic closing to a full energy with a uniformly vanishing
finite-window approximation error. The error estimate is required for all
words, so it applies to both the original and the periodic word. -/
theorem exists_periodic_of_uniform_window_approximation
    [PseudoMetricSpace α] [CompactSpace α]
    (u : ℕ → α) (energy : (ℕ → α) → ℕ → ℝ) (length : ℕ → ℕ)
    (F : ∀ m, (Fin (length m) → α) → ℝ) (hF : ∀ m, Continuous (F m))
    (ε : ℕ → ℝ) (hε : Filter.Tendsto ε Filter.atTop (nhds 0))
    (happrox : ∀ m v k, |energy v k - F m (window v (length m) k)| ≤ ε m)
    {C A : ℝ} (hCA : C < A) (hu : ∀ k, energy u k ≤ C) :
    ∃ (L : ℕ) (v : ℕ → α), 0 < L ∧
      (∀ k, v (k + L) = v k) ∧ (∀ k, energy v k < A) := by
  obtain ⟨m, hm⟩ := (hε.eventually_lt_const
    (show (0 : ℝ) < (A - C) / 3 by linarith)).exists
  have hslack : C + ε m < A - ε m := by linarith
  have hlocal : ∀ k, F m (window u (length m) k) ≤ C + ε m := by
    intro k
    have he := (abs_le.1 (happrox m u k)).1
    have hc := hu k
    linarith
  obtain ⟨L, v, hL, hv, he⟩ := exists_periodic_of_compact_energy
    u (length m) (F m) (hF m) hslack hlocal
  refine ⟨L, v, hL, hv, ?_⟩
  intro k
  have ht := (abs_le.1 (happrox m v k)).2
  have hf := he k
  linarith

/-- Compact-set version of the uniform-tail transfer. The uniform approximation
premise is restricted to words lying in the chosen compact set. -/
theorem exists_periodic_in_compact_set_of_uniform_window_approximation
    [PseudoMetricSpace α]
    (K : Set α) (hK : IsCompact K) (u : ℕ → α) (huK : ∀ k, u k ∈ K)
    (energy : (ℕ → α) → ℕ → ℝ) (length : ℕ → ℕ)
    (F : ∀ m, (Fin (length m) → α) → ℝ)
    (hF : ∀ m, Continuous (fun x : Fin (length m) → K => F m (fun i => (x i : α))))
    (ε : ℕ → ℝ) (hε : Filter.Tendsto ε Filter.atTop (nhds 0))
    (happrox : ∀ m v, (∀ j, v j ∈ K) →
      ∀ k, |energy v k - F m (window v (length m) k)| ≤ ε m)
    {C A : ℝ} (hCA : C < A) (hu : ∀ k, energy u k ≤ C) :
    ∃ (L : ℕ) (v : ℕ → α), 0 < L ∧
      (∀ k, v k ∈ K) ∧ (∀ k, v (k + L) = v k) ∧ (∀ k, energy v k < A) := by
  obtain ⟨m, hm⟩ := (hε.eventually_lt_const
    (show (0 : ℝ) < (A - C) / 3 by linarith)).exists
  have hslack : C + ε m < A - ε m := by linarith
  have hlocal : ∀ k, F m (window u (length m) k) ≤ C + ε m := by
    intro k
    have he := (abs_le.1 (happrox m u huK k)).1
    have hc := hu k
    linarith
  obtain ⟨L, v, hL, hvK, hv, he⟩ := exists_periodic_in_compact_set
    K hK u huK (length m) (F m) (hF m) hslack hlocal
  refine ⟨L, v, hL, hvK, hv, ?_⟩
  intro k
  have ht := (abs_le.1 (happrox m v hvK k)).2
  have hf := he k
  linarith

end Erdos513.Periodic
