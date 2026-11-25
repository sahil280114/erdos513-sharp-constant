/- Reduction by the common frequency divisor and the actual eight-term mean.
Howe--Huffman--Kohlmeyer--Kruer, Hexagon 2611.00583v1.
Prepared with AI assistance. -/
import Erdos513.MixedArithmeticFiber

namespace Erdos513.MixedArithmeticIntegral
open Complex MixedArithmeticPolynomial MixedArithmeticMean MixedArithmeticFiber
open scoped Real
noncomputable section

theorem curve_scaled (p : Fin 3 → ℝ) (P D g : ℕ) (α β θ : ℝ) :
    curve p (P*g) (D*g) α β θ=curve p P D α β ((g:ℝ)*θ) := by
  unfold curve
  push_cast
  congr 1 <;> ring

theorem gcd_integral_upper (p : Fin 3 → ℝ) (P D : ℕ) (hD : 0<D)
    (hx : 0≤p 0) (hball : (p 0)^2+‖gamma p‖^2≤1) (α β : ℝ) :
    Mt51a.l1 (curve p P D α β)≤value p+π/((D/Nat.gcd D P:ℕ):ℝ) := by
  let g := Nat.gcd P D
  have hg : 0<g := Nat.gcd_pos_of_pos_right P hD
  have hgd : g≤D := Nat.le_of_dvd hD (Nat.gcd_dvd_right P D)
  have hd : 0<D/g := Nat.div_pos hgd hg
  have hp : P/g*g=P := Nat.div_mul_cancel (Nat.gcd_dvd_left P D)
  have hq : D/g*g=D := Nat.div_mul_cancel (Nat.gcd_dvd_right P D)
  have hcop : Nat.Coprime (P/g) (D/g) := Nat.coprime_div_gcd_div_gcd hg
  letI : NeZero (D/g) := ⟨hd.ne'⟩
  have he : Mt51a.l1 (curve p P D α β)=Mt51a.l1 (curve p (P/g) (D/g) α β) := by
    have hf : curve p P D α β=(fun θ => curve p (P/g) (D/g) α β ((g:ℝ)*θ)) := by
      funext θ
      rw [←curve_scaled,hp,hq]
    rw [hf]
    exact Mt51a.l1_comp_mul (periodic_curve _ _ _ _ _) (continuous_curve _ _ _ _ _) g hg
  rw [he]
  simpa only [g,Nat.gcd_comm P D] using coprime_integral_upper (D:=D/g) p (P/g) hcop hx hball α β

def testParameter (x y : ℝ) (A B C : ℂ) : Fin 3 → ℝ :=
  ![x,(phase y A B C).re,(phase y A B C).im]

theorem gamma_testParameter (x y : ℝ) (A B C : ℂ) :
    gamma (testParameter x y A B C)=phase y A B C := by
  apply Complex.ext <;> simp [gamma,testParameter]

theorem testParameter_ball (x y : ℝ) (A B C : ℂ) (hy : 0≤y)
    (hb : x^2+y^2≤1) (hA : ‖A‖=1) (hB : ‖B‖=1) (hC : ‖C‖=1) :
    ((testParameter x y A B C) 0)^2+‖gamma (testParameter x y A B C)‖^2≤1 := by
  rw [gamma_testParameter,norm_phase y A B C hy hA hB hC]
  exact hb

theorem test_eq_curve (P D R : ℕ) (h : P+R=2*D) (x y : ℝ) (A B C : ℂ)
    (hA : ‖A‖=1) (hB : ‖B‖=1) (α β : ℝ)
    (hα : Fejer.character 1 α=A) (hβ : Fejer.character 1 β=B) :
    MixedTest.test P D R x y A B C=curve (testParameter x y A B C) P D α β := by
  funext θ
  rw [test_identity P D R h x y A B C hA hB θ]
  unfold curve evaluate
  rw [gamma_testParameter]
  simp only [character_affine,hα,hβ,testParameter,Matrix.cons_val_zero]

/-- The original mixed polynomial is bounded by the true two-circle mean,
with an explicit error depending only on the actual relative residue order. -/
theorem test_integral_upper (P D R : ℕ) (hD : 0<D) (h : P+R=2*D)
    (x y : ℝ) (A B C : ℂ) (hx : 0≤x) (hy : 0≤y) (hb : x^2+y^2≤1)
    (hA : ‖A‖=1) (hB : ‖B‖=1) (hC : ‖C‖=1) :
    Mt51a.l1 (MixedTest.test P D R x y A B C)≤
      value (testParameter x y A B C)+π/((D/Nat.gcd D P:ℕ):ℝ) := by
  obtain ⟨α,hα⟩ := PlateauGauges.exists_character_angle hA
  obtain ⟨β,hβ⟩ := PlateauGauges.exists_character_angle hB
  rw [test_eq_curve P D R h x y A B C hA hB α β hα hβ]
  exact gcd_integral_upper _ P D hD hx (testParameter_ball x y A B C hy hb hA hB hC) α β

end
end Erdos513.MixedArithmeticIntegral
