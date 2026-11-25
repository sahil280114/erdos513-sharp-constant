/-
Directed angular quadrature and coefficient/root rounding allowances.
Every error is passed through the proved Euclidean Lipschitz estimate.
Prepared with AI assistance; source application: Section8, Hexagon2611.00583v1.
-/
import Erdos513.SurrogateNormsAngularQuadrature
import Mathlib.Analysis.Real.Pi.Bounds

namespace Erdos513.SurrogateNorms

open Set
open scoped BigOperators Topology

noncomputable section

variable {ι : Type*} [Fintype ι]

theorem surrogate_eq_zero_iff {A : ι → ι → ℝ} (hA : admissible A) {eta : ℝ}
    (he0 : 0 ≤ eta) (he1 : eta ≤ 1/4) (x : ι → ℝ) : surrogate A eta x=0 ↔ x=0 := by
  constructor
  · intro h
    have hl := surrogate_lower hA he0 x
    rw [h] at hl
    have hs : Real.sqrt (energy x)=0 := by
      have hp : 0<1-eta/2 := by linarith
      nlinarith [Real.sqrt_nonneg (energy x)]
    exact (energy_eq_zero_iff x).mp ((Real.sqrt_eq_zero (energy_nonneg x)).mp hs)
  · rintro rfl
    exact surrogate_zero A eta

/-- The exact graph formula, now in the shared interface used by the
quadrature theorem. Every field comes from the proved graph norm properties. -/
def graphMagnitudeNorm {A : ι → ι → ℝ} (hA : admissible A) {eta : ℝ}
    (he0 : 0 ≤ eta) (he1 : eta ≤ 1/4) : MagnitudeNorm ι where
  value := surrogate A eta
  zero := surrogate_zero A eta
  nonneg := fun x _ => surrogate_nonneg hA he0 he1 x
  zero_iff := fun x _ => surrogate_eq_zero_iff hA he0 he1 x
  mul := fun r hr x => surrogate_mul hr x
  convex := convexOn_surrogate hA he0 he1
  monotone := monotoneOn_surrogate hA he0 he1
  upper := fun x _ => surrogate_le hA he0 x
  continuous := continuous_surrogate hA he0 he1

theorem euclidean_le_sum_norm (z : ι → ℂ) : euclidean z ≤ ∑ i, ‖z i‖ := by
  apply Real.sqrt_le_iff.mpr
  exact ⟨Finset.sum_nonneg (fun i _ => norm_nonneg _),
    Finset.sum_sq_le_sq_sum_of_nonneg (fun i _ => norm_nonneg (z i))⟩

theorem complex_le_approx (F : MagnitudeNorm ι) (z w : ι → ℂ) {e : ℝ}
    (he : euclidean (z-w) ≤ e) : F.complex z ≤ F.complex w+e := by
  have h := (le_abs_self _).trans ((F.abs_complex_sub_le_euclidean z w).trans he)
  linarith

theorem complex_le_approx_l1 (F : MagnitudeNorm ι) (z w : ι → ℂ) {e : ℝ}
    (he : (∑ i, ‖z i-w i‖) ≤ e) : F.complex z ≤ F.complex w+e :=
  complex_le_approx F z w ((euclidean_le_sum_norm (z-w)).trans he)

variable {α : Type*} [Fintype α]

/-- Actual coefficient/root perturbation, with unrestricted complex inputs.
The root-error multiplier uses the rationally evaluable real/imaginary l1 norm. -/
theorem polynomial_rounding_error (c c' phase phase' : ι → α → ℂ)
    (ec er : ι → α → ℝ)
    (hphase : ∀ i a, ‖phase i a‖=1)
    (hc : ∀ i a, ‖c i a-c' i a‖ ≤ ec i a)
    (hr : ∀ i a, ‖phase i a-phase' i a‖ ≤ er i a) :
    (∑ i, ‖(∑ a, c i a*phase i a)-(∑ a, c' i a*phase' i a)‖) ≤
      ∑ i, ∑ a, (ec i a+(|(c' i a).re|+|(c' i a).im|)*er i a) := by
  apply Finset.sum_le_sum
  intro i _
  calc
    _ = ‖∑ a, (c i a*phase i a-c' i a*phase' i a)‖ := by rw [Finset.sum_sub_distrib]
    _ ≤ ∑ a, ‖c i a*phase i a-c' i a*phase' i a‖ := norm_sum_le _ _
    _ ≤ _ := by
      apply Finset.sum_le_sum
      intro a _
      have he : c i a*phase i a-c' i a*phase' i a=
          (c i a-c' i a)*phase i a+c' i a*(phase i a-phase' i a) := by ring
      rw [he]
      have he0 : 0 ≤ er i a := (norm_nonneg _).trans (hr i a)
      calc
        _ ≤ ‖(c i a-c' i a)*phase i a‖+‖c' i a*(phase i a-phase' i a)‖ := norm_add_le _ _
        _ = ‖c i a-c' i a‖+‖c' i a‖*‖phase i a-phase' i a‖ := by
          rw [norm_mul,norm_mul,hphase i a,mul_one]
        _ ≤ ec i a+(|(c' i a).re|+|(c' i a).im|)*er i a :=
          add_le_add (hc i a) (mul_le_mul (Complex.norm_le_abs_re_add_abs_im _) (hr i a)
            (norm_nonneg _) (by positivity))

end
end Erdos513.SurrogateNorms

namespace Erdos513.SurrogateGrid

open Set MeasureTheory Complex SurrogateNorms
open scoped BigOperators Topology Real

noncomputable section

variable {N : ℕ} [NeZero N]
variable {α ι : Type*} [Fintype α] [Fintype ι]

theorem gridStep_le_rational : gridStep N ≤ (44/7:ℝ)/(N:ℝ) := by
  unfold gridStep
  apply div_le_div_of_nonneg_right _ (Nat.cast_nonneg _)
  nlinarith [Real.pi_lt_d6]

/-- Reusable soundness theorem for a directed angular certificate. U bounds
each rounded sample norm, e bounds its actual Euclidean error, and D² bounds
the exact shifted fourth frequency moment. -/
theorem directed_angular_quadrature_bound (F : MagnitudeNorm ι)
    (c : ι → α → ℂ) (frequency : ι → α → ℤ) (shift : ι → ℤ)
    (hfreq : ∀ i, Function.Injective (fun a => (frequency i a:ZMod N)))
    (rounded : ZMod N → ι → ℂ) (U e : ZMod N → ℝ)
    (hU : ∀ k, F.complex (rounded k) ≤ U k)
    (he : ∀ k, euclidean (polynomial c frequency (gridStep N*(k.val:ℝ))-rounded k) ≤ e k)
    {D : ℝ} (hD : 0 ≤ D)
    (henergy : (∑ i, ∑ a, ‖c i a‖^2*((frequency i a:ℝ)-(shift i:ℝ))^4) ≤ D^2) :
    (2*π)⁻¹*(∫ θ : ℝ in 0..2*π, F.complex (polynomial c frequency θ)) ≤
      (∑ k : ZMod N, (U k+e k))/(N:ℝ)+((44/7:ℝ)/(N:ℝ))^2*D/12 := by
  have h := angular_quadrature_shifted_bound (N:=N) F c frequency shift hfreq
  apply h.trans
  apply add_le_add
  · apply div_le_div_of_nonneg_right _ (Nat.cast_nonneg _)
    apply Finset.sum_le_sum
    intro k _
    exact (complex_le_approx F _ _ (he k)).trans (add_le_add (hU k) le_rfl)
  · apply div_le_div_of_nonneg_right _ (by norm_num)
    apply mul_le_mul
    · exact (sq_le_sq₀ gridStep_pos.le (by positivity)).mpr gridStep_le_rational
    · exact Real.sqrt_le_iff.mpr ⟨hD,henergy⟩
    · exact Real.sqrt_nonneg _
    · positivity

end
end Erdos513.SurrogateGrid
