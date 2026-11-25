/-
Translation to an attained maximum for genuine bounded bilateral curvature
models. All profile caps and every closed shift-invariant constraint persist
in the orbit closure. This is the attained-maximum reduction of Section 11,
Howe--Huffman--Kohlmeyer--Kruer, Hexagon2611.00583v1.
Prepared with AI assistance.
-/
import Erdos513.CurvatureCompactLimit
import Erdos513.CurvatureWindows
import Mathlib.Topology.Order.IsLUB

namespace Erdos513.CurvatureMaximum

open CurvatureProfiles Filter
open scoped Topology

noncomputable section

/-- The actual infinite Gaussian profiles preserve their cap under a joint
coefficient limit with a common radius strictly below one. -/
theorem profile_cap_of_tendsto {R C : ℝ} (hR : 0 ≤ R) (hR1 : R<1)
    {u : ℕ → Curvatures} {v : Curvatures}
    (hu : ∀ n, boundedBy (u n) R) (hv : boundedBy v R)
    (hcap : ∀ n k x, ‖profile (u n) k x‖ ≤ C)
    (hlim : Tendsto u atTop (𝓝 v)) : ∀ k x, ‖profile v k x‖ ≤ C := by
  intro k x
  have hp : Tendsto (fun n => (u n,x)) atTop (𝓝 (v,x)) :=
    hlim.prodMk_nhds tendsto_const_nhds
  have hp' : Tendsto (fun n => (u n,x)) atTop
      (𝓝[{p : Curvatures × ℝ | boundedBy p.1 R}] (v,x)) :=
    tendsto_nhdsWithin_iff.mpr ⟨hp,Eventually.of_forall (fun n => hu n)⟩
  have h := ((continuousOn_profile hR hR1 k) (v,x) hv).tendsto.comp hp'
  exact le_of_tendsto h.norm (Eventually.of_forall (fun n => hcap n k x))

/-- Translating a bounded capped model toward its curvature supremum gives
another genuine capped model whose maximum modulus is attained at index zero.
The output lies in the orbit closure, preserving arbitrary closed constraints. -/
theorem exists_attained_maximum {w : Curvatures} {R C : ℝ}
    (hR : 0 ≤ R) (hR1 : R<1) (hw : boundedBy w R)
    (hcap : ∀ k x, ‖profile w k x‖ ≤ C) :
    ∃ v : Curvatures,
      v ∈ closure (Set.range (shift w)) ∧ boundedBy v R ∧
      (∀ k x, ‖profile v k x‖ ≤ C) ∧
      ‖v 0‖=sSup (Set.range (fun k : ℤ => ‖w k‖)) ∧
      ∀ k, ‖v k‖ ≤ ‖v 0‖ := by
  let S := Set.range (fun k : ℤ => ‖w k‖)
  have hS : S.Nonempty := Set.range_nonempty _
  have hSb : BddAbove S := ⟨R,by rintro _ ⟨k,rfl⟩; exact hw k⟩
  obtain ⟨a,_,hlim,ha⟩ := exists_seq_tendsto_sSup hS hSb
  have hex (n : ℕ) : ∃ k : ℤ, ‖w k‖=a n := ha n
  choose b hb using hex
  let u (n : ℕ) := shift w (b n)
  have hu (n : ℕ) : boundedBy (u n) R := fun k => hw (b n+k)
  obtain ⟨v,hv,φ,hφ,hvlim⟩ := (isCompact_boundedBy R).tendsto_subseq hu
  have hclosed : v ∈ closure (Set.range (shift w)) := by
    apply isClosed_closure.mem_of_tendsto hvlim
    exact Eventually.of_forall (fun n => subset_closure ⟨b (φ n),rfl⟩)
  have hcapv : ∀ k x, ‖profile v k x‖ ≤ C := by
    apply profile_cap_of_tendsto hR hR1 (fun n => hu (φ n)) hv _ hvlim
    intro n k x
    simpa only [Function.comp_apply,u,profile_shift] using hcap (b (φ n)+k) x
  have hc (k : ℤ) : Tendsto (fun n => ‖u (φ n) k‖) atTop (𝓝 ‖v k‖) := by
    have hh : Continuous (fun z : Curvatures => ‖z k‖) := (continuous_apply k).norm
    exact (hh.tendsto v).comp hvlim
  have he : ‖v 0‖=sSup S := by
    apply tendsto_nhds_unique (hc 0)
    convert hlim.comp hφ.tendsto_atTop using 1
    ext n
    simp only [Function.comp_apply,u,shift,add_zero,hb]
  refine ⟨v,hclosed,hv,hcapv,he,fun k => ?_⟩
  rw [he]
  apply le_of_tendsto (hc k)
  exact Eventually.of_forall (fun n => le_csSup hSb ⟨b (φ n)+k,rfl⟩)

/-- Closed coordinate restrictions, such as annular sectors or disks, are
preserved by the preceding attained-maximum construction. -/
theorem coordinate_mem_of_orbit_closure {w v : Curvatures} {K : Set ℂ}
    (hK : IsClosed K) (hw : ∀ k, w k ∈ K)
    (hv : v ∈ closure (Set.range (shift w))) : ∀ k, v k ∈ K := by
  intro k
  have hs : IsClosed {u : Curvatures | u k ∈ K} := hK.preimage (continuous_apply k)
  have hin : Set.range (shift w) ⊆ {u : Curvatures | u k ∈ K} := by
    rintro _ ⟨j,rfl⟩
    exact hw (j+k)
  exact closure_minimal hin hs hv

end
end Erdos513.CurvatureMaximum
