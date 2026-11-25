/- The exact 224-knot telescoping obstruction from Sections 5 and 7.
Howe--Huffman--Kohlmeyer--Kruer, Hexagon2611.00583v1.
Prepared with AI assistance. -/
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Tactic

namespace Erdos513.MixedTelescoping

open scoped BigOperators

theorem sum_backward_difference (U : ℕ → ℝ) (m : ℕ) :
    ∑ k ∈ Finset.range m, (U k-U (k+1))=U 0-U m := by
  simp_rw [show ∀ k, U k-U (k+1)= -(U (k+1)-U k) by intro k; ring]
  rw [Finset.sum_neg_distrib,Finset.sum_range_sub]
  ring

/-- Only four endpoint terms survive a block of exact adjacent cancellations.
All local inequalities here retain their real pairing; there is no assumed
termwise cancellation of absolute values. -/
theorem block_bound (N L U V : ℕ → ℝ) (m : ℕ) {C c : ℝ}
    (hC : 0≤C) (hc : 0<c) (hCc : C<c)
    (hN : ∀ k<m, 2≤N k) (hmargin : ∀ k<m, c*L k≤N k)
    (hcap : ∀ k<m, N k+(U k-U (k+1))+(V (k+1)-V k)≤C*L k)
    (hU0 : |U 0|≤1/3) (hUm : |U m|≤1/3)
    (hV0 : |V 0|≤1/3) (hVm : |V m|≤1/3) :
    2*(m:ℝ)*(1-C/c)≤4/3 := by
  have hsumN : 2*(m:ℝ)≤∑ k ∈ Finset.range m, N k := by
    calc
      _ = ∑ _k ∈ Finset.range m, (2:ℝ) := by simp; ring
      _ ≤ _ := Finset.sum_le_sum (fun k hk => hN k (Finset.mem_range.mp hk))
  have hsumM : c*(∑ k ∈ Finset.range m, L k)≤∑ k ∈ Finset.range m, N k := by
    rw [Finset.mul_sum]
    exact Finset.sum_le_sum (fun k hk => hmargin k (Finset.mem_range.mp hk))
  have hsumC : (∑ k ∈ Finset.range m, N k)+(U 0-U m)+(V m-V 0)≤
      C*(∑ k ∈ Finset.range m, L k) := by
    calc
      _ = ∑ k ∈ Finset.range m, (N k+(U k-U (k+1))+(V (k+1)-V k)) := by
        rw [Finset.sum_add_distrib,Finset.sum_add_distrib,
          sum_backward_difference,Finset.sum_range_sub]
      _ ≤ ∑ k ∈ Finset.range m, C*L k :=
        Finset.sum_le_sum (fun k hk => hcap k (Finset.mem_range.mp hk))
      _ = _ := (Finset.mul_sum _ _ _).symm
  have hratio := mul_le_mul_of_nonneg_left hsumM (div_nonneg hC hc.le)
  have he : (C/c)*(c*(∑ k ∈ Finset.range m, L k))=C*(∑ k ∈ Finset.range m, L k) := by
    field_simp
  rw [he] at hratio
  have hends : -U 0+U m-V m+V 0≤4/3 := by
    rcases abs_le.mp hU0 with ⟨hU0l,hU0r⟩
    rcases abs_le.mp hUm with ⟨hUml,hUmr⟩
    rcases abs_le.mp hV0 with ⟨hV0l,hV0r⟩
    rcases abs_le.mp hVm with ⟨hVml,hVmr⟩
    linarith
  have hfactor : 0≤1-C/c := by
    have h := (div_lt_one hc).mpr hCc
    linarith
  calc
    _ ≤ (∑ k ∈ Finset.range m, N k)*(1-C/c) :=
      mul_le_mul_of_nonneg_right hsumN hfactor
    _ ≤ 4/3 := by nlinarith

theorem impossible_224 (N L U V : ℕ → ℝ)
    (hN : ∀ k<224, 2≤N k) (hmargin : ∀ k<224, (12/7)*L k≤N k)
    (hcap : ∀ k<224, N k+(U k-U (k+1))+(V (k+1)-V k)≤(85459/50000)*L k)
    (hU0 : |U 0|≤1/3) (hUm : |U 224|≤1/3)
    (hV0 : |V 0|≤1/3) (hVm : |V 224|≤1/3) : False := by
  have h := block_bound N L U V 224 (by norm_num : (0:ℝ)≤85459/50000)
    (by norm_num : (0:ℝ)<12/7) (by norm_num : (85459/50000:ℝ)<12/7)
    hN hmargin hcap hU0 hUm hV0 hVm
  norm_num at h

end Erdos513.MixedTelescoping
