/- A one-sided regular-polygon estimate for a periodic Lipschitz function.
The slightly larger pi/N allowance still fits Section 7's certified margin.
Prepared with AI assistance; original argument: Howe--Huffman--Kohlmeyer--Kruer. -/
import Erdos513.MixedArithmeticQuadrature

namespace Erdos513.MixedPolygonQuadrature
open MeasureTheory MixedArithmeticMean SurrogateGrid
open scoped Real BigOperators
noncomputable section
variable {N : ℕ} [NeZero N]

def gridMean (f : ℝ → ℝ) (t : ℝ) : ℝ :=
  (∑ k : ZMod N,f (gridStep N*((k.val:ℝ)+t)))/(N:ℝ)

theorem continuous_gridMean {f : ℝ → ℝ} (hf : Continuous f) :
    Continuous (gridMean (N:=N) f) :=
  (continuous_finsetSum _ (fun k _ => hf.comp (by fun_prop))).div_const _

theorem grid_lower {f : ℝ → ℝ} (hlip : ∀ x y,f x≤f y+|x-y|)
    {t : ℝ} (ht : 0≤t) : gridMean (N:=N) f 0≤gridMean (N:=N) f t+gridStep N*t := by
  have h := Finset.sum_le_sum (s:=Finset.univ) (fun (k : ZMod N) _ =>
    hlip (gridStep N*((k.val:ℝ)+0)) (gridStep N*((k.val:ℝ)+t)))
  have he (k : ZMod N) : |gridStep N*((k.val:ℝ)+0)-gridStep N*((k.val:ℝ)+t)|=gridStep N*t := by
    rw [show gridStep N*((k.val:ℝ)+0)-gridStep N*((k.val:ℝ)+t)=-(gridStep N*t) by ring,
      abs_neg,abs_of_nonneg (mul_nonneg gridStep_pos.le ht)]
  simp only [he,Finset.sum_add_distrib,Finset.sum_const,Finset.card_univ,ZMod.card,nsmul_eq_mul] at h
  have hN : (0:ℝ)<N := Nat.cast_pos.mpr (Nat.pos_of_ne_zero (NeZero.ne N))
  unfold gridMean
  apply (div_le_iff₀ hN).mpr
  rw [add_mul,div_mul_cancel₀ _ hN.ne']
  simpa only [mul_comm (N:ℝ)] using h

theorem grid_upper {f : ℝ → ℝ} (hf : Continuous f)
    (hlip : ∀ x y,f x≤f y+|x-y|) :
    gridMean (N:=N) f 0≤average f+π/(N:ℝ) := by
  have hc := continuous_gridMean (N:=N) hf
  have h := intervalIntegral.integral_mono_on (μ:=volume) (by norm_num : (0:ℝ)≤1)
    (continuous_const.intervalIntegrable 0 1)
    ((hc.add (continuous_const.mul continuous_id)).intervalIntegrable 0 1)
    (fun t ht => grid_lower (N:=N) hlip ht.1)
  change (∫ _t in (0:ℝ)..1,gridMean (N:=N) f 0)≤
    ∫ t in (0:ℝ)..1,gridMean (N:=N) f t+gridStep N*t at h
  rw [intervalIntegral.integral_add (f:=gridMean (N:=N) f) (g:=fun t => gridStep N*t) (hc.intervalIntegrable _ _)
    ((continuous_const.mul continuous_id).intervalIntegrable _ _)] at h
  simp only [intervalIntegral.integral_const,sub_zero,one_smul,
    intervalIntegral.integral_const_mul,integral_id] at h
  have he := integral_shifted_grid_mean (N:=N) hf
  change (∫ t in (0:ℝ)..1,gridMean (N:=N) f t)=average f at he
  rw [he] at h
  have hi : (∫ t in (0:ℝ)..1,gridStep N*t)=gridStep N/2 := by
    rw [intervalIntegral.integral_const_mul (f:=fun t : ℝ => t),integral_id]
    ring
  change gridMean (N:=N) f 0≤average f+(∫ t in (0:ℝ)..1,gridStep N*t) at h
  rw [hi] at h
  convert h using 1
  unfold gridStep
  ring

theorem average_shift {f : ℝ → ℝ} (hp : Function.Periodic f (2*π)) (ω : ℝ) :
    average (fun θ => f (θ+ω))=average f := by
  unfold MixedArithmeticMean.average
  rw [intervalIntegral.integral_comp_add_right]
  congr 1
  simpa [add_comm] using hp.intervalIntegral_add_eq ω 0

/-- A rotated polygon is within pi/N above the continuous mean. -/
theorem rotated_grid_upper {f : ℝ → ℝ} (hf : Continuous f)
    (hp : Function.Periodic f (2*π)) (hlip : ∀ x y,f x≤f y+|x-y|) (ω : ℝ) :
    (∑ k : ZMod N,f (ω+gridStep N*(k.val:ℝ)))/(N:ℝ)≤average f+π/(N:ℝ) := by
  have h := grid_upper (N:=N) (f:=fun t => f (t+ω)) (hf.comp (continuous_id.add continuous_const))
    (fun x y => by simpa only [add_sub_add_right_eq_sub] using hlip (x+ω) (y+ω))
  rw [average_shift hp ω] at h
  simpa only [gridMean,add_zero,add_comm _ ω] using h

end
end Erdos513.MixedPolygonQuadrature
