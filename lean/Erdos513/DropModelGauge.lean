/- Gauge invariance of the Section 8 surrogate circle mean and of transported
test rows: an angular rotation together with one unit constant per residue
component, and complex conjugation. These fix the phases of independent
anchors (paper Section 8, first paragraph; Section 10, `ξ=e^{iπt}`).
Original mathematics: Will Howe, Grant Huffman, Jensen Kohlmeyer, Liam Kruer,
Hexagon 2611.00583v1. Reused Lean foundations: Tejasvi Singh Tomar (Apache-2.0).
Prepared with AI assistance. -/
import Erdos513.SurrogateNormsTransport

namespace Erdos513.DropModelGauge
open Complex MeasureTheory SurrogateNorms SurrogateCoefficientMean SurrogateTransport
open scoped BigOperators Real
noncomputable section

variable {ι : Type*} [Fintype ι] {M : ℕ}

/-! ### Invariance of the circle mean -/

theorem character_add_angle (k : ℤ) (x y : ℝ) :
    Fejer.character k (x+y)=Fejer.character k x*Fejer.character k y := by
  unfold Fejer.character
  rw [← Complex.exp_add]
  congr 1
  push_cast
  ring

theorem conj_character_neg (k : ℤ) (x : ℝ) :
    (starRingEnd ℂ) (Fejer.character k (-x))=Fejer.character k x := by
  unfold Fejer.character
  rw [← Complex.exp_conj]
  congr 1
  simp only [map_mul,map_intCast,map_neg,Complex.conj_ofReal,Complex.conj_I,Complex.ofReal_neg]
  ring

theorem periodic_complex_evaluate (F : MagnitudeNorm ι) (p : Coefficients ι M) :
    Function.Periodic (fun θ => F.complex (evaluate p θ)) (2*π) := by
  intro θ
  change F.complex (evaluate p (θ+2*π))=F.complex (evaluate p θ)
  congr 1
  funext i
  simp only [evaluate,PlateauFourier.polynomial,Fejer.periodic_character _ θ]

/-- Rotation by `θ₀` and a constant `c i` on each component. -/
def twist (c : ι → ℂ) (θ₀ : ℝ) (p : Coefficients ι M) : Coefficients ι M :=
  WithLp.toLp 2 (fun v : ι × Fin M => c v.1*Fejer.character (v.2.val:ℤ) θ₀*p v)

theorem evaluate_twist (c : ι → ℂ) (θ₀ : ℝ) (p : Coefficients ι M) (θ : ℝ) :
    evaluate (twist c θ₀ p) θ=fun i => c i*evaluate p (θ+θ₀) i := by
  funext i
  change (∑ n : Fin M, (c i*Fejer.character (n.val:ℤ) θ₀*p (i,n))*Fejer.character (n:ℤ) θ)=
    c i*∑ n : Fin M, p (i,n)*Fejer.character (n:ℤ) (θ+θ₀)
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro n _
  rw [character_add_angle]
  ring

/-- The circle mean is invariant under a rotation and unit component factors. -/
theorem value_twist (F : MagnitudeNorm ι) (c : ι → ℂ) (hc : ∀ i, ‖c i‖=1) (θ₀ : ℝ)
    (p : Coefficients ι M) : value F (twist c θ₀ p)=value F p := by
  have hper := periodic_complex_evaluate F p
  have h1 : (∫ θ in (0:ℝ)..2*π, F.complex (evaluate (twist c θ₀ p) θ))=
      ∫ θ in (0:ℝ)..2*π, F.complex (evaluate p (θ+θ₀)) := by
    apply intervalIntegral.integral_congr
    intro θ _
    dsimp only
    rw [evaluate_twist]
    exact F.complex_phase _ c hc
  have h2 : (∫ θ in (0:ℝ)..2*π, F.complex (evaluate p (θ+θ₀)))=
      ∫ θ in (0:ℝ)+θ₀..2*π+θ₀, F.complex (evaluate p θ) :=
    intervalIntegral.integral_comp_add_right (fun x => F.complex (evaluate p x)) θ₀
  have h3 : (∫ θ in (0:ℝ)+θ₀..2*π+θ₀, F.complex (evaluate p θ))=
      ∫ θ in (0:ℝ)..2*π, F.complex (evaluate p θ) := by
    have h := hper.intervalIntegral_add_eq θ₀ 0
    rw [zero_add] at h
    rw [zero_add,add_comm (2*π) θ₀]
    exact h
  unfold value
  rw [h1,h2,h3]

/-- Coefficientwise complex conjugation. -/
def conjugate (p : Coefficients ι M) : Coefficients ι M :=
  WithLp.toLp 2 (fun v : ι × Fin M => (starRingEnd ℂ) (p v))

theorem evaluate_conjugate (p : Coefficients ι M) (θ : ℝ) :
    evaluate (conjugate p) θ=fun i => (starRingEnd ℂ) (evaluate p (-θ) i) := by
  funext i
  change (∑ n : Fin M, (starRingEnd ℂ) (p (i,n))*Fejer.character (n:ℤ) θ)=
    (starRingEnd ℂ) (∑ n : Fin M, p (i,n)*Fejer.character (n:ℤ) (-θ))
  rw [map_sum]
  apply Finset.sum_congr rfl
  intro n _
  rw [map_mul,conj_character_neg]

/-- The circle mean is invariant under conjugation of all coefficients. -/
theorem value_conjugate (F : MagnitudeNorm ι) (p : Coefficients ι M) :
    value F (conjugate p)=value F p := by
  have hper := periodic_complex_evaluate F p
  have h1 : (∫ θ in (0:ℝ)..2*π, F.complex (evaluate (conjugate p) θ))=
      ∫ θ in (0:ℝ)..2*π, F.complex (evaluate p (-θ)) := by
    apply intervalIntegral.integral_congr
    intro θ _
    dsimp only
    rw [evaluate_conjugate]
    simp only [MagnitudeNorm.complex,Complex.norm_conj]
  have h2 : (∫ θ in (0:ℝ)..2*π, F.complex (evaluate p (-θ)))=
      ∫ θ in -(2*π)..-(0:ℝ), F.complex (evaluate p θ) :=
    intervalIntegral.integral_comp_neg (fun x => F.complex (evaluate p x))
  have h3 : (∫ θ in -(2*π)..-(0:ℝ), F.complex (evaluate p θ))=
      ∫ θ in (0:ℝ)..2*π, F.complex (evaluate p θ) := by
    have h := hper.intervalIntegral_add_eq (-(2*π)) 0
    rw [zero_add,neg_add_cancel] at h
    rw [neg_zero]
    exact h
  unfold value
  rw [h1,h2,h3]

/-! ### Transported test rows -/

variable {κ α : Type*} [Fintype κ] [DecidableEq κ]

theorem cancelColumn_mul_left (g : κ → ℝ) (pivot : κ) (raw : κ → ℂ) (u : ℂ) (k : κ) :
    cancelColumn g pivot (fun j => u*raw j) k=u*cancelColumn g pivot raw k := by
  by_cases hk : k=pivot
  · simp only [cancelColumn,hk,ite_true,mul_neg,Finset.mul_sum,mul_ite,mul_zero,mul_assoc]
  · simp only [cancelColumn,hk,ite_false]

theorem cancelColumn_conj (g : κ → ℝ) (pivot : κ) (raw : κ → ℂ) (k : κ) :
    cancelColumn g pivot (fun j => (starRingEnd ℂ) (raw j)) k=
      (starRingEnd ℂ) (cancelColumn g pivot raw k) := by
  by_cases hk : k=pivot
  · simp only [cancelColumn,hk,ite_true,map_neg,map_sum]
    congr 1
    apply Finset.sum_congr rfl
    intro j _
    by_cases hj : j=pivot
    · simp only [hj,ite_true,map_zero]
    · simp only [hj,ite_false,map_mul,Complex.conj_ofReal]
  · simp only [cancelColumn,hk,ite_false]

/-- Multiplying the anchor phases by `u` and the unknown columns of the raw
row by `u` multiplies the whole test row by `u`; known raw entries are kept. -/
theorem testRows_twist (g : α → κ → ℝ) (pivot : α → κ) (known : α → Bool)
    (phase u : α → ℂ) (raw : κ → α → ℂ) (k : κ) (a : α) :
    testRows g pivot known (fun a => u a*phase a)
      (fun j a => if known a then raw j a else u a*raw j a) k a=
        u a*testRows g pivot known phase raw k a := by
  cases hk : known a
  · simp only [testRows,testColumn,hk,Bool.false_eq_true,ite_false]
    exact cancelColumn_mul_left (g a) (pivot a) (fun j => raw j a) (u a) k
  · simp only [testRows,testColumn,hk,ite_true]
    ring

omit [DecidableEq κ] in
theorem numerator_twist [Fintype α] (g : α → κ → ℝ) (known : α → Bool) (u : α → ℂ)
    (raw : κ → α → ℂ) :
    numerator g known (fun j a => if known a then raw j a else u a*raw j a)=
      numerator g known raw := by
  unfold numerator
  apply Finset.sum_congr rfl
  intro a _
  by_cases hk : known a=true
  · simp only [hk,ite_true]
  · simp only [hk,Bool.false_eq_true,ite_false]

theorem testRows_conj (g : α → κ → ℝ) (pivot : α → κ) (known : α → Bool)
    (phase : α → ℂ) (raw : κ → α → ℂ) (k : κ) (a : α) :
    testRows g pivot known (fun a => (starRingEnd ℂ) (phase a))
      (fun j a => (starRingEnd ℂ) (raw j a)) k a=
        (starRingEnd ℂ) (testRows g pivot known phase raw k a) := by
  cases hk : known a
  · simp only [testRows,testColumn,hk,Bool.false_eq_true,ite_false]
    exact cancelColumn_conj (g a) (pivot a) (fun j => raw j a) k
  · simp only [testRows,testColumn,hk,ite_true,map_mul]

omit [DecidableEq κ] in
theorem numerator_conj [Fintype α] (g : α → κ → ℝ) (known : α → Bool) (raw : κ → α → ℂ) :
    numerator g known (fun j a => (starRingEnd ℂ) (raw j a))=numerator g known raw := by
  simp only [numerator,Complex.conj_re]

end
end Erdos513.DropModelGauge
