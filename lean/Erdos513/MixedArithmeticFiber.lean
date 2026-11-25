/- Actual coprime arithmetic fibers and their integral comparison.
Howe--Huffman--Kohlmeyer--Kruer, Hexagon 2611.00583v1.
Prepared with AI assistance. -/
import Erdos513.MixedArithmeticLipschitz
import Erdos513.MixedSeparatedIntegral
import Mathlib.Algebra.Group.Units.Equiv

namespace Erdos513.MixedArithmeticFiber
open Complex MeasureTheory MixedArithmeticPolynomial MixedArithmeticMean MixedArithmeticQuadrature
open MixedCyclicSynthesis MixedSeparatedFiber MixedSeparatedIntegral MixedPolygonQuadrature
open scoped Real BigOperators
noncomputable section
set_option maxHeartbeats 800000

def curve (p : Fin 3 → ℝ) (P D : ℕ) (α β θ : ℝ) : ℂ :=
  evaluate p ((D:ℝ)*θ+α) ((P:ℝ)*θ+β)

theorem character_affine (n : ℕ) (α θ : ℝ) :
    Fejer.character 1 ((n:ℝ)*θ+α)=Fejer.character 1 α*Fejer.character (n:ℤ) θ := by
  unfold Fejer.character
  rw [←Complex.exp_add]
  congr 1
  push_cast
  ring

theorem continuous_curve (p : Fin 3 → ℝ) (P D : ℕ) (α β : ℝ) : Continuous (curve p P D α β) :=
  continuous_evaluate.comp (f:=fun θ : ℝ => (p,(D:ℝ)*θ+α,(P:ℝ)*θ+β))
    (continuous_const.prodMk (((continuous_const.mul continuous_id).add continuous_const).prodMk
      ((continuous_const.mul continuous_id).add continuous_const)))

theorem periodic_curve (p : Fin 3 → ℝ) (P D : ℕ) (α β : ℝ) :
    Function.Periodic (curve p P D α β) (2*π) := by
  intro θ
  simp only [curve,evaluate,character_affine,Fejer.periodic_character _ θ]

theorem average_mul_nat {f : ℝ → ℝ} (hf : Continuous f) (hp : Function.Periodic f (2*π))
    (d : ℕ) (hd : 0<d) : average (fun θ => f ((d:ℝ)*θ))=average f := by
  unfold MixedArithmeticMean.average
  congr 1
  have hd0 : (d:ℝ)≠0 := by exact_mod_cast hd.ne'
  rw [intervalIntegral.integral_comp_mul_left f hd0,mul_zero]
  have h := hp.intervalIntegral_add_zsmul_eq (d:ℤ) 0 (fun a b => hf.intervalIntegrable a b)
  rw [zero_add,zero_add] at h
  have he : (d:ℝ)*(2*π)=(d:ℤ) • (2*π) := by simp
  rw [he,h,smul_eq_mul,zsmul_eq_mul]
  push_cast
  field_simp

theorem fiber_average (p : Fin 3 → ℝ) (d : ℕ) (hd : 0<d) (α : ℝ) :
    average (fun θ => fiber p ((d:ℝ)*θ+α))=value p := by
  have hc : Continuous (fiber p) := continuous_fiber.comp (f:=fun θ : ℝ => (p,θ))
    (continuous_const.prodMk continuous_id)
  have hp : Function.Periodic (fiber p) (2*π) := by
    intro θ
    simp only [fiber,evaluate,Fejer.periodic_character _ θ]
  have hp' : Function.Periodic (fun θ => fiber p (θ+α)) (2*π) := by
    intro θ
    simpa [add_assoc,add_comm,add_left_comm] using hp (θ+α)
  rw [average_mul_nat (f:=fun θ => fiber p (θ+α)) (hc.comp (continuous_id.add continuous_const)) hp' d hd,
    average_shift hp α]
  rfl

variable {D : ℕ} [NeZero D]

theorem curve_shift (p : Fin 3 → ℝ) (P : ℕ) (α β θ : ℝ) (j : ZMod D) :
    curve p P D α β (θ+fiberShift j)=
      polynomial (p 0) (gamma p) (Fejer.character 1 ((D:ℝ)*θ+α))
        (Fejer.character 1 ((P:ℝ)*θ+β)*ZMod.stdAddChar ((P:ZMod D)*j)) := by
  simp only [curve,evaluate,character_affine,character_shift,Int.cast_natCast,
    ZMod.natCast_self,zero_mul,AddChar.map_zero_eq_one,mul_one,mul_assoc]

theorem character_rotated_grid (ω : ℝ) (j : ZMod D) :
    Fejer.character 1 (ω+SurrogateGrid.gridStep D*(j.val:ℝ))=
      Fejer.character 1 ω*ZMod.stdAddChar j := by
  rw [SurrogateGrid.character_angle_add]
  have h := SurrogateGrid.character_on_grid (N:=D) (1:ℤ) j
  simpa only [Int.cast_one,one_mul] using congrArg (fun z : ℂ => Fejer.character 1 ω*z) h.symm

theorem fiber_upper (p : Fin 3 → ℝ) (P : ℕ) (hcop : Nat.Coprime P D)
    (hx : 0≤p 0) (hball : (p 0)^2+‖gamma p‖^2≤1) (α β θ : ℝ) :
    meanAbs (fun j : ZMod D => curve p P D α β (θ+fiberShift j))≤
      fiber p ((D:ℝ)*θ+α)+π/(D:ℝ) := by
  let F : ZMod D → ℝ := fun j => ‖polynomial (p 0) (gamma p)
    (Fejer.character 1 ((D:ℝ)*θ+α))
    (Fejer.character 1 ((P:ℝ)*θ+β)*ZMod.stdAddChar j)‖
  have he : (∑ j : ZMod D,F ((P:ZMod D)*j))=∑ j : ZMod D,F j := by
    simpa only [Units.mulLeft_apply,ZMod.coe_unitOfCoprime] using
      Equiv.sum_comp (Units.mulLeft (ZMod.unitOfCoprime P hcop)) F
  have h := MixedArithmeticLipschitz.polygon_upper (N:=D) p hx hball ((D:ℝ)*θ+α) ((P:ℝ)*θ+β)
  simp only [evaluate,character_rotated_grid] at h
  unfold meanAbs
  simp_rw [curve_shift]
  change (D:ℝ)⁻¹*(∑ j : ZMod D,F ((P:ZMod D)*j))≤_
  rw [he]
  simpa only [div_eq_mul_inv,mul_comm _ (D:ℝ)⁻¹,F] using h

theorem coprime_integral_upper (p : Fin 3 → ℝ) (P : ℕ) (hcop : Nat.Coprime P D)
    (hx : 0≤p 0) (hball : (p 0)^2+‖gamma p‖^2≤1) (α β : ℝ) :
    Mt51a.l1 (curve p P D α β)≤value p+π/(D:ℝ) := by
  have hc := continuous_curve p P D α β
  have hf : Continuous (fun θ => fiber p ((D:ℝ)*θ+α)) := continuous_fiber.comp
    (f:=fun θ : ℝ => (p,(D:ℝ)*θ+α))
    (continuous_const.prodMk ((continuous_const.mul continuous_id).add continuous_const))
  have h := average_mono (continuous_fiberMean (D:=D) hc) (hf.add continuous_const)
    (fiber_upper p P hcop hx hball α β)
  change average (fun θ => meanAbs (fun j : ZMod D => curve p P D α β (θ+fiberShift j)))≤
    average (fun θ => fiber p ((D:ℝ)*θ+α)+π/(D:ℝ)) at h
  rw [average_add (f:=fun θ => fiber p ((D:ℝ)*θ+α)) (g:=fun _ => π/(D:ℝ)) hf continuous_const,
    average_const,fiber_average p D (Nat.pos_of_ne_zero (NeZero.ne D)) α] at h
  change (2*π)⁻¹*(∫ θ in (0:ℝ)..2*π,
    meanAbs (fun j : ZMod D => curve p P D α β (θ+fiberShift j)))≤_ at h
  rw [fiberMean_integral hc (periodic_curve p P D α β)] at h
  exact h

end
end Erdos513.MixedArithmeticFiber
