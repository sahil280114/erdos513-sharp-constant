/- Actual double-knot Fourier tests and the finite global obstruction.
Sections 5/7, Howe--Huffman--Kohlmeyer--Kruer, Hexagon2611.00583v1.
Prepared with AI assistance. -/
import Erdos513.MixedTest
import Erdos513.MixedTelescoping
import Erdos513.PlateauTailEnergy

namespace Erdos513.MixedBlockExclusion

open Complex MixedFourier MixedTransport MixedTest PlateauFourier
noncomputable section

theorem local_pairing_cap {f : ℂ → ℂ} (hf : Differentiable ℂ f) (a : Knots f) (k : ℕ)
    {C : ℝ} (hcap : Mt51a.maxModulus f (a.radius (k+1))≤
      C*Mt51a.maxTerm f (a.radius (k+1))) :
    knotNumerator a k+((lowerBoundary a (k+1)).re-(lowerBoundary a (k+2)).re)+
      ((upperBoundary a (k+1)).re-(upperBoundary a k).re)≤C*Mt51a.l1 (knotTest a k) := by
  have h := re_pairing_le (continuous_boundary hf.continuous _ _)
    (boundary_cap hf.continuous (a.radius_pos (k+1)) (a.lower_active (k+1)) hcap)
    (frequencies (a.gap k) (a.gap (k+1)) (a.gap (k+2)))
    (weights (a.decay k (a.gap k)) (a.decay (k+1) (a.gap (k+2)))
      (a.phase (k+1)) (a.phase k) (a.phase (k+2)))
  rw [actual_pairing hf a k] at h
  simpa only [Complex.add_re,Complex.sub_re,Complex.ofReal_re,knotTest,test] using h

/-- The complete 224-node contradiction is now attached to actual entire
function boundary profiles. The remaining local premise is precisely the
Section 7 lower comparison for the mean norm of its explicit test. -/
theorem impossible_224_actual {f : ℂ → ℂ} (hf : Differentiable ℂ f)
    (a : Knots f) (b : ℕ)
    (hcap : ∀ k<224, Mt51a.maxModulus f (a.radius (b+k+1))≤
      (85459/50000)*Mt51a.maxTerm f (a.radius (b+k+1)))
    (hmargin : ∀ k<224, (12/7)*Mt51a.l1 (knotTest a (b+k))≤knotNumerator a (b+k)) : False := by
  apply MixedTelescoping.impossible_224
    (fun k => knotNumerator a (b+k)) (fun k => Mt51a.l1 (knotTest a (b+k)))
    (fun k => (lowerBoundary a (b+k+1)).re) (fun k => (upperBoundary a (b+k)).re)
  · intro k hk
    exact numerator_ge_two _ _
  · exact hmargin
  · intro k hk
    simpa only [Nat.add_assoc] using local_pairing_cap hf a (b+k) (hcap k hk)
  · exact abs_re_lowerBoundary_le a _
  · exact abs_re_lowerBoundary_le a _
  · exact abs_re_upperBoundary_le a _
  · exact abs_re_upperBoundary_le a _

theorem four_term_energy {f : ℂ → ℂ} (hf : Differentiable ℂ f)
    (a : Knots f) (k : ℕ) {C : ℝ}
    (hcap : Mt51a.maxModulus f (a.radius (k+1))≤C*Mt51a.maxTerm f (a.radius (k+1))) :
    2+(a.decay k (a.gap k))^2+(a.decay (k+1) (a.gap (k+2)))^2≤C^2 := by
  let F := boundary f (a.radius (k+1)) (a.index (k+1))
  have hF : Continuous F := continuous_boundary hf.continuous _ _
  have hbound := boundary_cap hf.continuous (a.radius_pos (k+1)) (a.lower_active (k+1)) hcap
  have hp (θ : ℝ) : ‖F θ‖^2+‖(0:ℂ)‖^2≤C^2 := by
    simpa using pow_le_pow_left₀ (norm_nonneg _) (hbound θ) 2
  have hB := PlateauTailEnergy.two_bessel hF (continuous_const : Continuous (fun _ : ℝ => (0:ℂ))) hp
    {-(a.gap k:ℤ),0,(a.gap (k+1):ℤ),(a.gap (k+1):ℤ)+(a.gap (k+2):ℤ)} ∅
  have hP := a.gap_pos k
  have hD := a.gap_pos (k+1)
  have hR := a.gap_pos (k+2)
  have hne1 : -(a.gap k:ℤ)≠0 := by omega
  have hne2 : -(a.gap k:ℤ)≠(a.gap (k+1):ℤ) := by omega
  have hne3 : -(a.gap k:ℤ)≠(a.gap (k+1):ℤ)+(a.gap (k+2):ℤ) := by omega
  have hne4 : (0:ℤ)≠(a.gap (k+1):ℤ) := by omega
  have hne5 : (0:ℤ)≠(a.gap (k+1):ℤ)+(a.gap (k+2):ℤ) := by omega
  have hne6 : (a.gap (k+1):ℤ)≠(a.gap (k+1):ℤ)+(a.gap (k+2):ℤ) := by omega
  simp only [Finset.sum_empty,add_zero,Finset.sum_insert,Finset.sum_singleton,
    Finset.mem_insert,Finset.mem_singleton,hne1,hne2,hne3,hne4,hne5,hne6,
    or_self,not_false_eq_true,F,coeff_boundary hf (a.radius_pos (k+1))] at hB
  simp only [←add_assoc] at hB
  change ‖a.h (k+1) (-(a.gap k:ℤ))‖^2+‖a.h (k+1) 0‖^2+
    ‖a.h (k+1) (a.gap (k+1):ℤ)‖^2+
    ‖a.h (k+1) ((a.gap (k+1):ℤ)+(a.gap (k+2):ℤ))‖^2≤C^2 at hB
  rw [a.left_anchor k,a.h_zero (k+1)] at hB
  change ‖(a.decay k (a.gap k):ℂ)*star (a.phase k)‖^2+‖(1:ℂ)‖^2+
    ‖a.phase (k+1)‖^2+
    ‖a.h (k+1) ((a.gap (k+1):ℤ)+(a.gap (k+2):ℤ))‖^2≤C^2 at hB
  have hr := a.right_anchor (k+1)
  simp only [Nat.add_assoc] at hr
  rw [hr] at hB
  simp only [norm_mul,norm_star,a.norm_phase,Complex.norm_real,Real.norm_eq_abs,
    abs_of_pos (a.decay_pos k _),abs_of_pos (a.decay_pos (k+1) _),norm_one,
    mul_one,one_pow] at hB
  linarith

theorem parameters_in_unit_ball {f : ℂ → ℂ} (hf : Differentiable ℂ f)
    (a : Knots f) (k : ℕ)
    (hcap : Mt51a.maxModulus f (a.radius (k+1))≤
      (85459/50000)*Mt51a.maxTerm f (a.radius (k+1))) :
    0<a.decay k (a.gap k) ∧ 0<a.decay (k+1) (a.gap (k+2)) ∧
      (a.decay k (a.gap k))^2+(a.decay (k+1) (a.gap (k+2)))^2≤1 := by
  refine ⟨a.decay_pos k _,a.decay_pos (k+1) _,?_⟩
  have h := four_term_energy hf a k hcap
  norm_num at h
  linarith

end
end Erdos513.MixedBlockExclusion
