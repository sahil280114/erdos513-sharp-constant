/-
The Section 6 residue vectors formed from an actual entire function.
The cap, continuity and Taylor coefficient identities are proved directly.
Source: Howe--Huffman--Kohlmeyer--Kruer, Hexagon2611.00583v1.
Prepared with AI assistance.
-/
import Erdos513.PlateauResidueProjection
import Erdos513.AnalyticTransport

namespace Erdos513.PlateauEntireProjection

open Complex PlateauFourier PlateauResidueProjection
open scoped Real
noncomputable section

def boundary (f : ℂ → ℂ) (r : ℝ) (γ : ℂ) (θ : ℝ) : ℂ :=
  f (circleMap 0 r θ)/γ

theorem continuous_boundary {f : ℂ → ℂ} (hf : Continuous f) (r : ℝ) (γ : ℂ) :
    Continuous (boundary f r γ) :=
  (hf.comp (continuous_circleMap 0 r)).div_const γ

theorem norm_boundary_le {f : ℂ → ℂ} (hf : Continuous f) {r : ℝ} (hr : 0 ≤ r)
    {γ : ℂ} (hγ : γ ≠ 0) {C : ℝ} (hcap : Mt51a.maxModulus f r ≤ C*‖γ‖) (θ : ℝ) :
    ‖boundary f r γ θ‖ ≤ C := by
  rw [boundary,norm_div,div_le_iff₀ (norm_pos_iff.mpr hγ)]
  exact (Mt51a.norm_le_maxModulus hf hr θ).trans hcap

theorem coeff_boundary {f : ℂ → ℂ} (hf : Differentiable ℂ f) {r : ℝ} (hr : 0<r)
    (γ : ℂ) (k : ℤ) : coeff (boundary f r γ) k=Mt51a.cc f r k/γ := by
  have he : boundary f r γ=(fun θ => γ⁻¹*f (circleMap 0 r θ)) := by
    funext θ
    simp [boundary,div_eq_mul_inv,mul_comm]
  rw [he,coeff,fourierCoeffOn.const_mul]
  rw [← Analytic.cc_eq_fourierCoeffOn hf hr]
  ring

def residue (f : ℂ → ℂ) (r : ℝ) (γ : ℂ) (d : ℕ) (n : ℤ) : ℝ → ℂ :=
  projected (boundary f r γ) d n

theorem continuous_residue {f : ℂ → ℂ} (hf : Continuous f)
    (r : ℝ) (γ : ℂ) (d : ℕ) (n : ℤ) : Continuous (residue f r γ d n) :=
  continuous_projected (continuous_boundary hf r γ) d n

theorem coeff_residue {f : ℂ → ℂ} (hf : Differentiable ℂ f) {r : ℝ} (hr : 0<r)
    (γ : ℂ) {d : ℕ} [NeZero d] (n k : ℤ) :
    coeff (residue f r γ d n) k=Mt51a.cc f r (n+(d:ℤ)*k)/γ := by
  rw [residue,coeff_projected (continuous_boundary hf.continuous r γ),coeff_boundary hf hr]

theorem coeff_residue_vanishes {f : ℂ → ℂ} (hf : Differentiable ℂ f)
    {r : ℝ} (hr : 0<r) (γ : ℂ) {d : ℕ} [NeZero d] (n k : ℤ)
    (hk : n+(d:ℤ)*k<0) : coeff (residue f r γ d n) k=0 := by
  rw [coeff_residue hf hr,Mt51a.cc,if_neg (by omega),zero_div]

/-- Two genuinely distinct residue components retain the Euclidean cap. -/
theorem residue_two_cap {f : ℂ → ℂ} (hf : Continuous f) {r : ℝ} (hr : 0 ≤ r)
    {γ : ℂ} (hγ : γ ≠ 0) {C : ℝ} (hcap : Mt51a.maxModulus f r ≤ C*‖γ‖)
    {d : ℕ} [NeZero d] (n m : ℤ) (hne : (n:ZMod d) ≠ (m:ZMod d)) (θ : ℝ) :
    ‖residue f r γ d n θ‖^2+‖residue f r γ d m θ‖^2 ≤ C^2 :=
  projected_two_cap (norm_boundary_le hf hr hγ hcap) n m hne θ

theorem adjacent_residues_distinct {d E : ℕ} [NeZero d]
    (hE : 0<E) (hEd : E<d) (n : ℤ) : (n:ZMod d) ≠ (n+(E:ℤ):ZMod d) := by
  intro he
  have hz : (E:ZMod d)=0 := by
    apply add_left_cancel (a:=(n:ZMod d))
    simpa using he.symm
  have hdiv := (ZMod.natCast_eq_zero_iff E d).mp hz
  exact (Nat.le_of_dvd hE hdiv).not_gt hEd

theorem plateau_residue_cap {f : ℂ → ℂ} (hf : Continuous f) {r : ℝ} (hr : 0 ≤ r)
    {γ : ℂ} (hγ : γ ≠ 0) {C : ℝ} (hcap : Mt51a.maxModulus f r ≤ C*‖γ‖)
    {d E : ℕ} [NeZero d] (hE : 0<E) (hEd : E<d) (n : ℤ) (θ : ℝ) :
    ‖residue f r γ d n θ‖^2+‖residue f r γ d (n+E) θ‖^2 ≤ C^2 := by
  apply residue_two_cap hf hr hγ hcap n (n+E) _ θ
  simpa using adjacent_residues_distinct hE hEd n

end
end Erdos513.PlateauEntireProjection
