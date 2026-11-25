/- The actual two-circle mean and its convexity in the three real parameters.
Section 7, Howe--Huffman--Kohlmeyer--Kruer, Hexagon 2611.00583v1.
Prepared with AI assistance. -/
import Erdos513.MixedArithmeticPolynomial
import Erdos513.ArithmeticPairInterpolationCore
import Mathlib.MeasureTheory.Integral.Bochner.Set

namespace Erdos513.MixedArithmeticMean
open Complex MeasureTheory Set MixedArithmeticPolynomial
open scoped Real BigOperators
noncomputable section
set_option maxHeartbeats 800000
set_option Elab.async false

def average (f : ℝ → ℝ) : ℝ := (2*π)⁻¹*∫ t in (0:ℝ)..2*π,f t

theorem average_mono {f g : ℝ → ℝ} (hf : Continuous f) (hg : Continuous g)
    (h : ∀ t,f t≤g t) : average f≤average g := by
  exact mul_le_mul_of_nonneg_left
    (intervalIntegral.integral_mono_on (by positivity) (hf.intervalIntegrable _ _)
      (hg.intervalIntegrable _ _) (fun t _ => h t)) (by positivity)

theorem average_add {f g : ℝ → ℝ} (hf : Continuous f) (hg : Continuous g) :
    average (fun t => f t+g t)=average f+average g := by
  rw [average,intervalIntegral.integral_add (hf.intervalIntegrable _ _) (hg.intervalIntegrable _ _)]
  exact mul_add _ _ _

theorem average_mul (a : ℝ) (f : ℝ → ℝ) : average (fun t => a*f t)=a*average f := by
  simp only [average,intervalIntegral.integral_const_mul]
  ring

theorem average_linear (a b : ℝ) {f g : ℝ → ℝ} (hf : Continuous f) (hg : Continuous g) :
    average (fun t => a*f t+b*g t)=a*average f+b*average g := by
  rw [average_add (f:=fun t => a*f t) (g:=fun t => b*g t)
    (continuous_const.mul hf) (continuous_const.mul hg),average_mul,average_mul]

theorem average_const (a : ℝ) : average (fun _ => a)=a := by
  simp only [average,intervalIntegral.integral_const,sub_zero,smul_eq_mul]
  field_simp

theorem continuous_average {X : Type*} [TopologicalSpace X] [FirstCountableTopology X]
    [LocallyCompactSpace X] (f : X → ℝ → ℝ) (hf : Continuous f.uncurry) :
    Continuous (fun x => average (f x)) := by
  have h : Continuous (fun x => ∫ t in Icc (0:ℝ) (2*π),f x t) :=
    continuous_parametric_integral_of_continuous hf isCompact_Icc
  have he (x : X) : (∫ t in Icc (0:ℝ) (2*π),f x t)=∫ t in (0:ℝ)..2*π,f x t := by
    rw [integral_Icc_eq_integral_Ioc,intervalIntegral.integral_of_le (by positivity)]
  simp_rw [he] at h
  exact continuous_const.mul h

def gamma (p : Fin 3 → ℝ) : ℂ := (p 1:ℂ)+(p 2:ℂ)*I
def evaluate (p : Fin 3 → ℝ) (θ φ : ℝ) : ℂ :=
  polynomial (p 0) (gamma p) (Fejer.character 1 θ) (Fejer.character 1 φ)
def fiber (p : Fin 3 → ℝ) (θ : ℝ) : ℝ := average (fun φ => ‖evaluate p θ φ‖)
def value (p : Fin 3 → ℝ) : ℝ := average (fiber p)
def numerator (p : Fin 3 → ℝ) : ℝ := 2+((p 0)^2+(p 1)^2+(p 2)^2)/3
def margin (p : Fin 3 → ℝ) : ℝ := numerator p-(12/7)*value p

theorem continuous_evaluate : Continuous (fun v : (Fin 3 → ℝ) × ℝ × ℝ => evaluate v.1 v.2.1 v.2.2) := by
  have hx (i : Fin 3) : Continuous (fun v : (Fin 3 → ℝ) × ℝ × ℝ => (v.1 i:ℂ)) :=
    Complex.continuous_ofReal.comp ((continuous_apply i).comp continuous_fst)
  have hz : Continuous (fun v : (Fin 3 → ℝ) × ℝ × ℝ => Fejer.character 1 v.2.1) :=
    (Fejer.continuous_character 1).comp (continuous_fst.comp continuous_snd)
  have hw : Continuous (fun v : (Fin 3 → ℝ) × ℝ × ℝ => Fejer.character 1 v.2.2) :=
    (Fejer.continuous_character 1).comp (continuous_snd.comp continuous_snd)
  have hg : Continuous (fun v : (Fin 3 → ℝ) × ℝ × ℝ => gamma v.1) :=
    (hx 1).add ((hx 2).mul continuous_const)
  have hc : Continuous (fun v : (Fin 3 → ℝ) × ℝ × ℝ => MixedSeparatedFiber.central (Fejer.character 1 v.2.1)) :=
    (((hz.star.div_const 3).add continuous_const).add hz).add ((hz.pow 2).div_const 3)
  exact (hc.add (((hx 0).mul (hw.star.sub hw)).div_const 3)).add
    ((((hg.mul (hz.pow 3)).mul hw.star).sub ((hg.star.mul hz.star).mul hw)).div_const 3)

theorem continuous_fiber : Continuous (fun v : (Fin 3 → ℝ) × ℝ => fiber v.1 v.2) := by
  change Continuous (fun v : (Fin 3 → ℝ) × ℝ => average (fun φ => ‖evaluate v.1 v.2 φ‖))
  apply continuous_average (X := (Fin 3 → ℝ) × ℝ) (fun (v : (Fin 3 → ℝ) × ℝ) φ => ‖evaluate v.1 v.2 φ‖)
  change Continuous (fun v : ((Fin 3 → ℝ) × ℝ) × ℝ => ‖evaluate v.1.1 v.1.2 v.2‖)
  exact continuous_evaluate.norm.comp (f:=fun v : ((Fin 3 → ℝ) × ℝ) × ℝ => (v.1.1,v.1.2,v.2))
    ((continuous_fst.comp continuous_fst).prodMk
      ((continuous_snd.comp continuous_fst).prodMk continuous_snd))

theorem continuous_value : Continuous value := by
  exact continuous_average fiber continuous_fiber

theorem evaluate_affine (p q : Fin 3 → ℝ) (a b θ φ : ℝ) (hab : a+b=1) :
    evaluate (a • p+b • q) θ φ=a • evaluate p θ φ+b • evaluate q θ φ := by
  have hc : (a:ℂ)+b=1 := by exact_mod_cast hab
  simp only [evaluate,polynomial,gamma,Pi.add_apply,Pi.smul_apply,smul_eq_mul,
    Complex.ofReal_add,Complex.ofReal_mul,Complex.real_smul,map_add,map_mul,
    Complex.star_def,Complex.conj_ofReal]
  linear_combination -(MixedSeparatedFiber.central (Fejer.character 1 θ))*hc

theorem fiber_affine_le (p q : Fin 3 → ℝ) {a b : ℝ} (ha : 0≤a) (hb : 0≤b)
    (hab : a+b=1) (θ : ℝ) : fiber (a • p+b • q) θ≤a*fiber p θ+b*fiber q θ := by
  have hp : Continuous (fun φ => ‖evaluate p θ φ‖) :=
    continuous_evaluate.norm.comp (f:=fun φ : ℝ => (p,θ,φ)) (continuous_const.prodMk (continuous_const.prodMk continuous_id))
  have hq : Continuous (fun φ => ‖evaluate q θ φ‖) :=
    continuous_evaluate.norm.comp (f:=fun φ : ℝ => (q,θ,φ)) (continuous_const.prodMk (continuous_const.prodMk continuous_id))
  have hr : Continuous (fun φ => ‖evaluate (a • p+b • q) θ φ‖) :=
    continuous_evaluate.norm.comp (f:=fun φ : ℝ => (a • p+b • q,θ,φ)) (continuous_const.prodMk (continuous_const.prodMk continuous_id))
  have hm (φ : ℝ) : ‖evaluate (a • p+b • q) θ φ‖≤a*‖evaluate p θ φ‖+b*‖evaluate q θ φ‖ := by
    rw [evaluate_affine p q a b θ φ hab]
    exact (norm_add_le _ _).trans (by simp [norm_smul,abs_of_nonneg ha,abs_of_nonneg hb])
  have h := average_mono hr ((continuous_const.mul hp).add (continuous_const.mul hq)) hm
  change average _ ≤ average (fun t => a*_ + b*_) at h
  rw [average_linear a b hp hq] at h
  exact h

theorem value_convex : ConvexOn ℝ Set.univ value := by
  refine ⟨convex_univ,?_⟩
  intro p _ q _ a b ha hb hab
  have hp : Continuous (fiber p) := continuous_fiber.comp (f:=fun θ : ℝ => (p,θ)) (continuous_const.prodMk continuous_id)
  have hq : Continuous (fiber q) := continuous_fiber.comp (f:=fun θ : ℝ => (q,θ)) (continuous_const.prodMk continuous_id)
  have hr : Continuous (fiber (a • p+b • q)) := continuous_fiber.comp
    (f:=fun θ : ℝ => (a • p+b • q,θ)) (continuous_const.prodMk continuous_id)
  have h := average_mono hr ((continuous_const.mul hp).add (continuous_const.mul hq))
    (fiber_affine_le p q ha hb hab)
  change average _ ≤ average (fun t => a*_ + b*_) at h
  rw [average_linear a b hp hq] at h
  exact h

end
end Erdos513.MixedArithmeticMean
