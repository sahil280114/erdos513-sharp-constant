/-
Convexity and Euclidean coefficient Lipschitz estimate for the actual angular
mean of every Section8 surrogate. Parseval is proved for the finite polynomial,
so parameter interpolation may work directly in coefficient space.
Prepared with AI assistance.
-/
import Erdos513.SurrogateNormsBoxInterpolation
import Erdos513.PlateauFourier

namespace Erdos513.SurrogateCoefficientMean

open Set MeasureTheory Complex SurrogateNorms
open scoped BigOperators Topology Real

noncomputable section

variable {ι : Type*} [Fintype ι] {M : ℕ}

abbrev Coefficients (ι : Type*) [Fintype ι] (M : ℕ) := EuclideanSpace ℂ (ι × Fin M)

def evaluate (p : Coefficients ι M) (θ : ℝ) (i : ι) : ℂ :=
  PlateauFourier.polynomial (fun n => p (i,n)) θ

def value (F : MagnitudeNorm ι) (p : Coefficients ι M) : ℝ :=
  (2*π)⁻¹*∫ θ in (0:ℝ)..2*π, F.complex (evaluate p θ)

theorem continuous_evaluate (p : Coefficients ι M) : Continuous (evaluate p) := by
  exact continuous_pi fun i => PlateauFourier.continuous_polynomial _

theorem continuous_euclidean : Continuous (euclidean : (ι → ℂ) → ℝ) := by
  unfold euclidean
  fun_prop

theorem evaluate_add (p q : Coefficients ι M) (θ : ℝ) :
    evaluate (p+q) θ=evaluate p θ+evaluate q θ := by
  funext i
  simp [evaluate,PlateauFourier.polynomial,add_mul,Finset.sum_add_distrib]

theorem evaluate_sub (p q : Coefficients ι M) (θ : ℝ) :
    evaluate (p-q) θ=evaluate p θ-evaluate q θ := by
  funext i
  simp [evaluate,PlateauFourier.polynomial,sub_mul,Finset.sum_sub_distrib]

theorem evaluate_smul (r : ℝ) (p : Coefficients ι M) (θ : ℝ) :
    evaluate (r • p) θ=r • evaluate p θ := by
  funext i
  simp [evaluate,PlateauFourier.polynomial,Complex.real_smul,mul_assoc,Finset.mul_sum]

@[simp] theorem evaluate_zero (θ : ℝ) : evaluate (0 : Coefficients ι M) θ=0 := by
  funext i
  simp [evaluate,PlateauFourier.polynomial]

/-- Actual Parseval identity for the total vector squared norm. -/
theorem integral_evaluate_energy (p : Coefficients ι M) :
    (∫ θ in (0:ℝ)..2*π, euclidean (evaluate p θ)^2)=(2*π)*‖p‖^2 := by
  have hi (i : ι) : (∫ θ in (0:ℝ)..2*π, ‖evaluate p θ i‖^2)=
      (2*π)*∑ n, ‖p (i,n)‖^2 := by
    have hp := PlateauFourier.meanSq_polynomial (fun n => p (i,n))
    dsimp [PlateauFourier.meanSq] at hp
    have h := congrArg (fun r : ℝ => (2*π)*r) hp
    rw [← mul_assoc,mul_inv_cancel₀ (by positivity : (2*π:ℝ)≠0),one_mul] at h
    exact h
  have he (θ : ℝ) : euclidean (evaluate p θ)^2=∑ i, ‖evaluate p θ i‖^2 := by
    exact Real.sq_sqrt (Finset.sum_nonneg fun i _ => sq_nonneg _)
  simp_rw [he]
  rw [intervalIntegral.integral_finsetSum]
  · simp_rw [hi]
    rw [EuclideanSpace.norm_sq_eq,Fintype.sum_prod_type,Finset.mul_sum]
  · intro i _
    exact (((continuous_apply i).comp (continuous_evaluate p)).norm.pow 2).intervalIntegrable _ _

/-- Cauchy--Schwarz in the exact normalized circle measure, proved here by
integrating a nonnegative square and using the finite Parseval identity. -/
theorem mean_euclidean_le_norm (p : Coefficients ι M) :
    (2*π)⁻¹*(∫ θ in (0:ℝ)..2*π, euclidean (evaluate p θ)) ≤ ‖p‖ := by
  by_cases hz : p=0
  · subst p
    simp [euclidean]
  · have hn : 0<‖p‖ := norm_pos_iff.mpr hz
    let g : ℝ → ℝ := fun θ => euclidean (evaluate p θ)
    have hc : Continuous g := continuous_euclidean.comp (continuous_evaluate p)
    have hp : 0 ≤ ∫ θ in (0:ℝ)..2*π, (g θ-‖p‖)^2 :=
      intervalIntegral.integral_nonneg_of_forall (by positivity) (fun θ => sq_nonneg _)
    have he : (fun θ => (g θ-‖p‖)^2)=(fun θ => g θ^2-2*‖p‖*g θ+‖p‖^2) := by
      funext θ
      ring
    rw [he,intervalIntegral.integral_add
      (f:=fun θ => g θ^2-2*‖p‖*g θ) (g:=fun _ => ‖p‖^2)
      (((hc.pow 2).sub (continuous_const.mul hc)).intervalIntegrable _ _)
      (continuous_const.intervalIntegrable _ _),
      intervalIntegral.integral_sub (f:=fun θ => g θ^2) (g:=fun θ => 2*‖p‖*g θ)
        ((hc.pow 2).intervalIntegrable _ _) ((continuous_const.mul hc).intervalIntegrable _ _),
      intervalIntegral.integral_const_mul,intervalIntegral.integral_const] at hp
    change 0 ≤ (∫ θ in (0:ℝ)..2*π, euclidean (evaluate p θ)^2)-
      2*‖p‖*(∫ θ in (0:ℝ)..2*π, euclidean (evaluate p θ))+(2*π-0)*‖p‖^2 at hp
    rw [integral_evaluate_energy] at hp
    have hI : (∫ θ in (0:ℝ)..2*π, euclidean (evaluate p θ)) ≤ (2*π)*‖p‖ := by
      nlinarith
    have h := mul_le_mul_of_nonneg_left hI (inv_nonneg.mpr (by positivity : (0:ℝ) ≤ 2*π))
    rw [← mul_assoc,inv_mul_cancel₀ (by positivity : (2*π:ℝ)≠0),one_mul] at h
    exact h

theorem value_convex (F : MagnitudeNorm ι) : ConvexOn ℝ Set.univ (value (M:=M) F) := by
  refine ⟨convex_univ,?_⟩
  intro p _ q _ a b ha hb hab
  have hp := (F.continuous_complex.comp (continuous_evaluate p)).intervalIntegrable (μ:=volume) (0:ℝ) (2*π)
  have hq := (F.continuous_complex.comp (continuous_evaluate q)).intervalIntegrable (μ:=volume) (0:ℝ) (2*π)
  simp only [Function.comp_def] at hp hq
  have hm : (∫ θ in (0:ℝ)..2*π, F.complex (evaluate (a • p+b • q) θ)) ≤
      (∫ θ in (0:ℝ)..2*π, a*F.complex (evaluate p θ)+b*F.complex (evaluate q θ)) := by
    apply intervalIntegral.integral_mono_on (by positivity)
      ((F.continuous_complex.comp (continuous_evaluate _)).intervalIntegrable _ _) (hp.const_mul a |>.add (hq.const_mul b))
    intro θ _
    dsimp only [Function.comp_def]
    rw [evaluate_add,evaluate_smul,evaluate_smul]
    exact F.convexOn_complex.2 (mem_univ _) (mem_univ _) ha hb hab
  rw [intervalIntegral.integral_add (hp.const_mul a) (hq.const_mul b),
    intervalIntegral.integral_const_mul,intervalIntegral.integral_const_mul] at hm
  have h := mul_le_mul_of_nonneg_left hm (inv_nonneg.mpr (by positivity : (0:ℝ) ≤ 2*π))
  dsimp [value]
  nlinarith only [h]

/-- Exact coefficient Euclidean1-Lipschitz inequality for the actual circle
mean, not a regularity assumption on an undefined functional. -/
theorem value_sub_le_norm (F : MagnitudeNorm ι) (p q : Coefficients ι M) :
    value F p-value F q ≤ ‖p-q‖ := by
  have hp := (F.continuous_complex.comp (continuous_evaluate p)).intervalIntegrable (μ:=volume) (0:ℝ) (2*π)
  have hq := (F.continuous_complex.comp (continuous_evaluate q)).intervalIntegrable (μ:=volume) (0:ℝ) (2*π)
  simp only [Function.comp_def] at hp hq
  have hm : (∫ θ in (0:ℝ)..2*π, F.complex (evaluate p θ)-F.complex (evaluate q θ)) ≤
      (∫ θ in (0:ℝ)..2*π, euclidean (evaluate (p-q) θ)) := by
    apply intervalIntegral.integral_mono_on (by positivity) (hp.sub hq)
      ((continuous_euclidean.comp (continuous_evaluate _)).intervalIntegrable _ _)
    intro θ _
    dsimp only [Function.comp_def]
    rw [evaluate_sub]
    exact (le_abs_self _).trans (F.abs_complex_sub_le_euclidean _ _)
  have h := mul_le_mul_of_nonneg_left hm (inv_nonneg.mpr (by positivity : (0:ℝ) ≤ 2*π))
  rw [intervalIntegral.integral_sub hp hq,mul_sub] at h
  exact h.trans (mean_euclidean_le_norm (p-q))

theorem value_abs_sub_le_norm (F : MagnitudeNorm ι) (p q : Coefficients ι M) :
    |value F p-value F q| ≤ ‖p-q‖ := by
  have h0 := value_sub_le_norm F p q
  have h1 := value_sub_le_norm F q p
  rw [norm_sub_rev] at h1
  exact abs_le.mpr ⟨by linarith,h0⟩

theorem value_lipschitz (F : MagnitudeNorm ι) : LipschitzWith 1 (value (M:=M) F) := by
  rw [lipschitzWith_iff_dist_le_mul]
  intro p q
  simpa only [NNReal.coe_one,one_mul,dist_eq_norm,Real.norm_eq_abs] using value_abs_sub_le_norm F p q

theorem continuous_value (F : MagnitudeNorm ι) : Continuous (value (M:=M) F) :=
  (value_lipschitz F).continuous

end
end Erdos513.SurrogateCoefficientMean
