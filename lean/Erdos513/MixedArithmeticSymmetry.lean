/- Conjugation symmetry of the actual arithmetic mixed mean.
Howe--Huffman--Kohlmeyer--Kruer, Hexagon 2611.00583v1.
Prepared with AI assistance. -/
import Erdos513.MixedArithmeticMean

namespace Erdos513.MixedArithmeticSymmetry
open Complex MeasureTheory MixedArithmeticPolynomial MixedArithmeticMean
open scoped Real
noncomputable section

def reflect (p : Fin 3 → ℝ) : Fin 3 → ℝ := ![p 0,p 1,-p 2]

theorem average_neg {f : ℝ → ℝ} (hp : Function.Periodic f (2*π)) :
    average (fun θ => f (-θ))=average f := by
  unfold MixedArithmeticMean.average
  congr 1
  rw [intervalIntegral.integral_comp_neg]
  simpa using hp.intervalIntegral_add_eq (-(2*π)) 0

theorem gamma_reflect (p : Fin 3 → ℝ) : gamma (reflect p)=star (gamma p) := by
  apply Complex.ext <;> simp [gamma,reflect]

theorem character_neg (θ : ℝ) : Fejer.character 1 (-θ)=star (Fejer.character 1 θ) := by
  simp only [Fejer.character,Complex.star_def,←Complex.exp_conj]
  congr 1
  simp

theorem evaluate_reflect (p : Fin 3 → ℝ) (θ φ : ℝ) :
    evaluate (reflect p) θ φ=star (evaluate p (-θ) (-φ)) := by
  have h := polynomial_conjugate (p 0) (gamma p) (Fejer.character 1 (-θ)) (Fejer.character 1 (-φ))
  simp only [evaluate,gamma_reflect]
  simpa only [reflect,Matrix.cons_val_zero,character_neg,star_star] using h

theorem fiber_reflect (p : Fin 3 → ℝ) (θ : ℝ) : fiber (reflect p) θ=fiber p (-θ) := by
  unfold fiber
  simp_rw [evaluate_reflect,norm_star]
  apply average_neg (f:=fun φ => ‖evaluate p (-θ) φ‖)
  intro φ
  simp only [evaluate,Fejer.periodic_character _ φ]

theorem value_reflect (p : Fin 3 → ℝ) : value (reflect p)=value p := by
  change average (fun θ => fiber (reflect p) θ)=average (fiber p)
  simp_rw [fiber_reflect]
  apply average_neg (f:=fiber p)
  intro θ
  simp only [fiber,evaluate,Fejer.periodic_character _ θ]

theorem margin_reflect (p : Fin 3 → ℝ) : margin (reflect p)=margin p := by
  unfold margin
  rw [value_reflect]
  simp [numerator,reflect]

end
end Erdos513.MixedArithmeticSymmetry
