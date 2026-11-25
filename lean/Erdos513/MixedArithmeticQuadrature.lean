/- The actual 128-by-64 torus quadrature in Section 7.
Howe--Huffman--Kohlmeyer--Kruer, Hexagon 2611.00583v1.
Prepared with AI assistance. -/
import Erdos513.MixedArithmeticMean
import Erdos513.MixedScalarQuadrature

namespace Erdos513.MixedArithmeticQuadrature
open Complex MeasureTheory MixedArithmeticPolynomial MixedArithmeticMean MixedSeparatedFiber
open scoped Real BigOperators
noncomputable section
set_option maxHeartbeats 800000

def wFreq : Fin 3 → ℤ := ![-1,0,1]
def wCoeff (x : ℝ) (γ z : ℂ) : Fin 3 → ℂ :=
  ![((x:ℂ)+γ*z^3)/3,central z,(-(x:ℂ)-star γ*star z)/3]
def zFreq : Fin 5 → ℤ := ![-1,0,1,2,3]
def zCoeff (x : ℝ) (γ w : ℂ) : Fin 5 → ℂ :=
  ![(1-star γ*w)/3,1+(x:ℂ)*(star w-w)/3,1,1/3,γ*star w/3]

theorem w_identity (x : ℝ) (γ z : ℂ) (φ : ℝ) :
    MixedFourier.polynomial wFreq (wCoeff x γ z) φ=
      polynomial x γ z (Fejer.character 1 φ) := by
  simp only [MixedFourier.polynomial,wFreq,wCoeff,Fin.sum_univ_succ]
  norm_num only [Matrix.cons_val_zero,Matrix.cons_val_succ,Matrix.head_cons,
    Fin.sum_univ_zero,add_zero,Fin.reduceFinMk]
  rw [←MixedFourier.star_character,Fejer.character_zero]
  unfold polynomial
  ring

theorem z_identity (x : ℝ) (γ w : ℂ) (θ : ℝ) :
    MixedFourier.polynomial zFreq (zCoeff x γ w) θ=
      polynomial x γ (Fejer.character 1 θ) w := by
  simp only [MixedFourier.polynomial,zFreq,zCoeff,Fin.sum_univ_succ]
  norm_num only [Matrix.cons_val_zero,Matrix.cons_val_succ,Matrix.head_cons,
    Fin.sum_univ_zero,add_zero,Fin.reduceFinMk]
  rw [←MixedFourier.star_character,Fejer.character_zero]
  rw [show (2:ℤ)=2*1 by norm_num,character_double,
    show (3:ℤ)=3*1 by norm_num,character_three]
  unfold polynomial central
  ring

theorem w_energy (x : ℝ) (γ z : ℂ) (hx : 0≤x) (hz : ‖z‖=1) :
    (∑ a,‖wCoeff x γ z a‖*(wFreq a:ℝ)^2)≤2*(x+‖γ‖)/3 := by
  have h0 := norm_add_le (x:ℂ) (γ*z^3)
  have h1 := norm_sub_le (-(x:ℂ)) (star γ*star z)
  simp only [norm_mul,norm_pow,norm_star,hz,one_pow,mul_one,
    Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg hx,norm_neg] at h0 h1
  norm_num [wCoeff,wFreq,Fin.sum_univ_succ,norm_div]
  simp only [←Complex.star_def]
  linarith

theorem z_energy (x : ℝ) (γ w : ℂ) (hw : ‖w‖=1) :
    (∑ a,‖zCoeff x γ w a‖*(zFreq a:ℝ)^2)≤(8+10*‖γ‖)/3 := by
  have h0 := norm_sub_le (1:ℂ) (star γ*w)
  simp only [norm_one,norm_mul,norm_star,hw,mul_one] at h0
  norm_num [zCoeff,zFreq,Fin.sum_univ_succ,norm_div,norm_mul,norm_star,hw]
  simp only [←Complex.star_def]
  linarith

theorem w_injective : Function.Injective (fun a => (wFreq a:ZMod 64)) := by
  decide +kernel

theorem z_injective : Function.Injective (fun a => (zFreq a:ZMod 128)) := by
  decide +kernel

def grid (N : ℕ) (k : ZMod N) : ℝ := SurrogateGrid.gridStep N*(k.val:ℝ)
def sampleMean (p : Fin 3 → ℝ) : ℝ :=
  (∑ j : ZMod 128,∑ k : ZMod 64,‖evaluate p (grid 128 j) (grid 64 k)‖)/(128*64)
def error (p : Fin 3 → ℝ) : ℝ :=
  (10/3)*(((8+10*‖gamma p‖)/3)/128^2+(2*(p 0+‖gamma p‖)/3)/64^2)

theorem w_quadrature (p : Fin 3 → ℝ) (hx : 0≤p 0) (θ : ℝ) :
    fiber p θ≤(∑ k : ZMod 64,‖evaluate p θ (grid 64 k)‖)/64+
      (10/3)*(2*(p 0+‖gamma p‖)/3)/64^2 := by
  have h := MixedScalarQuadrature.quadrature_bound (wCoeff (p 0) (gamma p) (Fejer.character 1 θ))
    wFreq w_injective (w_energy (p 0) (gamma p) (Fejer.character 1 θ) hx (Fejer.norm_character _ _))
  simp only [Mt51a.l1] at h
  simp_rw [w_identity] at h
  exact h

theorem z_quadrature (p : Fin 3 → ℝ) (φ : ℝ) :
    average (fun θ => ‖evaluate p θ φ‖)≤
      (∑ j : ZMod 128,‖evaluate p (grid 128 j) φ‖)/128+
        (10/3)*((8+10*‖gamma p‖)/3)/128^2 := by
  have h := MixedScalarQuadrature.quadrature_bound (zCoeff (p 0) (gamma p) (Fejer.character 1 φ))
    zFreq z_injective (z_energy (p 0) (gamma p) (Fejer.character 1 φ) (Fejer.norm_character _ _))
  simp only [Mt51a.l1] at h
  simp_rw [z_identity] at h
  exact h

theorem continuous_sample (p : Fin 3 → ℝ) (φ : ℝ) :
    Continuous (fun θ => ‖evaluate p θ φ‖) :=
  continuous_evaluate.norm.comp (f:=fun θ : ℝ => (p,θ,φ))
    (continuous_const.prodMk (continuous_id.prodMk continuous_const))

theorem average_sum {ι : Type*} [Fintype ι] (f : ι → ℝ → ℝ)
    (hf : ∀ i,Continuous (f i)) :
    average (fun θ => ∑ i,f i θ)=∑ i,average (f i) := by
  simp only [MixedArithmeticMean.average]
  rw [intervalIntegral.integral_finsetSum (fun i _ => (hf i).intervalIntegrable _ _),Finset.mul_sum]

theorem average_div (f : ℝ → ℝ) (c : ℝ) :
    average (fun θ => f θ/c)=average f/c := by
  simp only [MixedArithmeticMean.average,intervalIntegral.integral_div,mul_div_assoc]

/-- The finite mesh bounds the actual nested circle integral, with the two
source derivative allowances and no numerical assumptions. -/
theorem mean_le_mesh (p : Fin 3 → ℝ) (hx : 0≤p 0) :
    value p≤sampleMean p+error p := by
  let Ez : ℝ := (10/3)*((8+10*‖gamma p‖)/3)/128^2
  let Ew : ℝ := (10/3)*(2*(p 0+‖gamma p‖)/3)/64^2
  have hc : Continuous (fun θ => ∑ k : ZMod 64,‖evaluate p θ (grid 64 k)‖) :=
    continuous_finsetSum _ (fun k _ => continuous_sample p (grid 64 k))
  have hf : Continuous (fiber p) := continuous_fiber.comp
    (f:=fun θ : ℝ => (p,θ)) (continuous_const.prodMk continuous_id)
  have h := average_mono hf ((hc.div_const 64).add continuous_const) (w_quadrature p hx)
  change value p≤average (fun θ => (∑ k : ZMod 64,‖evaluate p θ (grid 64 k)‖)/64+Ew) at h
  rw [average_add (f:=fun θ => (∑ k : ZMod 64,‖evaluate p θ (grid 64 k)‖)/64)
    (g:=fun _ => Ew) (hc.div_const 64) continuous_const,average_const,average_div,
    average_sum _ (fun k => continuous_sample p (grid 64 k))] at h
  have hh := Finset.sum_le_sum (s:=Finset.univ)
    (fun k _ => z_quadrature p (grid 64 k))
  have hm := h.trans (add_le_add
    (div_le_div_of_nonneg_right hh (by norm_num : (0:ℝ)≤64)) le_rfl)
  convert hm using 1
  simp only [Finset.sum_add_distrib,Finset.sum_const,
    Finset.card_univ,ZMod.card,nsmul_eq_mul]
  rw [←Finset.sum_div,Finset.sum_comm]
  unfold sampleMean error
  dsimp [Ew,Ez]
  ring

end
end Erdos513.MixedArithmeticQuadrature
