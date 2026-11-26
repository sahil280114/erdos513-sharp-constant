/- One-coordinate interpolation defects of a tensor-interpolated raw entry
times a transport monomial, the anchor phase, or a constant: the mixed
allowance w²MB₂/8+wDB₁/4 of Section 8.
Original mathematics: Howe--Huffman--Kohlmeyer--Kruer, Hexagon 2611.00583v1.
Reused Lean foundations: Tejasvi Singh Tomar (Apache-2.0).
Prepared with AI assistance. -/
import Erdos513.SurrogateBoxTensor
import Erdos513.SurrogateNormsProductInterpolation
import Erdos513.SurrogateMonomialRows

namespace Erdos513.SurrogateBoxLine
open Set SurrogateParameter SurrogateTensorRemainder SurrogateBoxTensor
open scoped BigOperators Real
noncomputable section

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- The one-coordinate interpolation defect bounded in
`SurrogateTensorRemainder.norm_remainder_le`. -/
def defect (e : (Fin 3 → ℝ) → E) (s : Fin 3 → ℝ) (i : Fin 3) : E :=
  (1-s i) • e (Function.update s i 0)+s i • e (Function.update s i 1)-e s

theorem defect_zero (s : Fin 3 → ℝ) (i : Fin 3) : defect (fun _ => (0:E)) s i=0 := by
  simp [defect]

theorem defect_interp (F : (Fin 3 → Bool) → E) {s : Fin 3 → ℝ} (hs : unitBox s)
    (i : Fin 3) : defect (interp F) s i=0 := by
  unfold defect
  rw [(interp_separatelyAffine F) s hs i,sub_self]

theorem defect_sum {κ : Type*} [Fintype κ] (e : κ → (Fin 3 → ℝ) → E) (s : Fin 3 → ℝ)
    (i : Fin 3) : defect (fun s => ∑ j,e j s) s i=∑ j,defect (e j) s i := by
  simp only [defect,Finset.smul_sum,Finset.sum_sub_distrib,Finset.sum_add_distrib]

theorem defect_neg (e : (Fin 3 → ℝ) → E) (s : Fin 3 → ℝ) (i : Fin 3) :
    defect (fun s => -e s) s i=-defect e s i := by
  simp only [defect,smul_neg]
  abel

theorem defect_neg_sum {κ : Type*} [Fintype κ] (e : κ → (Fin 3 → ℝ) → E)
    (s : Fin 3 → ℝ) (i : Fin 3) :
    defect (fun s => -(∑ j,e j s)) s i=-(∑ j,defect (e j) s i) := by
  rw [←defect_sum]
  exact defect_neg (fun s => ∑ j,e j s) s i

/-- A real-valued defect is the norm of its complexification. -/
theorem abs_defect_eq (f : (Fin 3 → ℝ) → ℝ) (g : (Fin 3 → ℝ) → ℂ)
    (h : ∀ s,g s=((f s:ℝ):ℂ)) (s : Fin 3 → ℝ) (i : Fin 3) :
    |defect f s i|=‖defect g s i‖ := by
  have hc : defect g s i=((defect f s i:ℝ):ℂ) := by
    simp only [defect,h,Complex.real_smul,smul_eq_mul]
    push_cast
    ring
  rw [hc,Complex.norm_real,Real.norm_eq_abs]

/-- The general mixed bound: a tensor-interpolated raw entry times a factor
which, along coordinate `i`, is a twice differentiable function of the
physical coordinate. -/
theorem product_defect_le (R : (Fin 3 → Bool) → ℂ) (G : (Fin 3 → ℝ) → ℂ) {s : Fin 3 → ℝ}
    (hs : unitBox s) (i : Fin 3) {a b : ℝ} (hab : a≤b) (g g' g'' : ℝ → ℂ)
    (hG : ∀ x,G (Function.update s i x)=g (rescale a b x))
    (hg : ∀ y ∈ Icc a b,HasDerivAt g (g' y) y)
    (hg' : ∀ y ∈ Icc a b,HasDerivAt g' (g'' y) y)
    (hc : ContinuousOn g'' (Icc a b)) {M D B1 B2 : ℝ}
    (hM : ∀ v,‖R v‖≤M)
    (hD : ∀ v,‖R (Function.update v i true)-R (Function.update v i false)‖≤D)
    (hB1 : ∀ y ∈ Icc a b,‖g' y‖≤B1) (hB2 : ∀ y ∈ Icc a b,‖g'' y‖≤B2) :
    ‖defect (fun s => interp R s*G s) s i‖≤(b-a)^2*M*B2/8+(b-a)*D*B1/4 := by
  have h0 := norm_interp_le R (unitBox_update hs i (by norm_num : (0:ℝ) ∈ Icc (0:ℝ) 1)) hM
  have h1 := norm_interp_le R (unitBox_update hs i (by norm_num : (1:ℝ) ∈ Icc (0:ℝ) 1)) hM
  have hd := norm_interp_edge_le R i hs hD
  have h := raw_product_interval_interpolation_le (interp R (Function.update s i 0))
    (interp R (Function.update s i 1)) g g' g'' hab hg hg' hc (hs i) h0 h1 hd hB1 hB2
  have hl : interp R s=rawLine (interp R (Function.update s i 0))
      (interp R (Function.update s i 1)) (s i) := by
    rw [rawLine_affine]
    exact ((interp_separatelyAffine R) s hs i).symm
  have hGs : G s=g (rescale a b (s i)) := by
    have h2 := hG (s i)
    rwa [Function.update_eq_self] at h2
  have hG0 : G (Function.update s i 0)=g a := by
    rw [hG 0]
    simp [rescale]
  have hG1 : G (Function.update s i 1)=g b := by
    rw [hG 1]
    simp [rescale]
  simp only [defect]
  rw [hG0,hG1,hGs,hl]
  exact h

/-- A factor not depending on coordinate `i` gives no defect. -/
theorem product_defect_const (R : (Fin 3 → Bool) → ℂ) (G : (Fin 3 → ℝ) → ℂ)
    {s : Fin 3 → ℝ} (hs : unitBox s) (i : Fin 3)
    (hG : ∀ x,G (Function.update s i x)=G s) :
    defect (fun s => interp R s*G s) s i=0 := by
  have hl := (interp_separatelyAffine R) s hs i
  simp only [defect]
  rw [hG 0,hG 1,←hl]
  simp only [Complex.real_smul]
  ring

/-- Monomial factor `y^p*c` of the moving coordinate `y∈[a,b]`, `0≤a`. -/
theorem monomial_defect_le (R : (Fin 3 → Bool) → ℂ) (G : (Fin 3 → ℝ) → ℂ) {s : Fin 3 → ℝ}
    (hs : unitBox s) (i : Fin 3) {a b : ℝ} (ha : 0≤a) (hab : a≤b) (p : ℕ) {c C : ℝ}
    (hc0 : 0≤c) (hcC : c≤C)
    (hG : ∀ x,G (Function.update s i x)=(((rescale a b x)^p*c:ℝ):ℂ)) {M D B1 B2 : ℝ}
    (hM : ∀ v,‖R v‖≤M)
    (hD : ∀ v,‖R (Function.update v i true)-R (Function.update v i false)‖≤D)
    (hB1 : (p:ℝ)*b^(p-1)*C≤B1) (hB2 : (p:ℝ)*((p-1:ℕ):ℝ)*b^(p-1-1)*C≤B2) :
    ‖defect (fun s => interp R s*G s) s i‖≤(b-a)^2*M*B2/8+(b-a)*D*B1/4 := by
  have hb0 : 0≤b := ha.trans hab
  refine product_defect_le R G hs i hab (fun y => ((y^p*c:ℝ):ℂ))
    (fun y => (((p:ℝ)*y^(p-1)*c:ℝ):ℂ))
    (fun y => (((p:ℝ)*(((p-1:ℕ):ℝ)*y^(p-1-1))*c:ℝ):ℂ)) hG ?_ ?_ ?_ hM hD ?_ ?_
  · intro y _
    exact ((hasDerivAt_pow p y).mul_const c).ofReal_comp
  · intro y _
    exact (((hasDerivAt_pow (p-1) y).const_mul (p:ℝ)).mul_const c).ofReal_comp
  · exact Continuous.continuousOn (by fun_prop)
  · intro y hy
    have hy0 : 0≤y := ha.trans hy.1
    have h1 : y^(p-1)≤b^(p-1) := pow_le_pow_left₀ hy0 hy.2 _
    have h2 : y^(p-1)*c≤b^(p-1)*C := mul_le_mul h1 hcC hc0 (pow_nonneg hb0 _)
    change ‖(((p:ℝ)*y^(p-1)*c:ℝ):ℂ)‖≤B1
    rw [Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg (by positivity)]
    calc (p:ℝ)*y^(p-1)*c=(p:ℝ)*(y^(p-1)*c) := by ring
      _≤(p:ℝ)*(b^(p-1)*C) := mul_le_mul_of_nonneg_left h2 (Nat.cast_nonneg p)
      _=(p:ℝ)*b^(p-1)*C := by ring
      _≤B1 := hB1
  · intro y hy
    have hy0 : 0≤y := ha.trans hy.1
    have h1 : y^(p-1-1)≤b^(p-1-1) := pow_le_pow_left₀ hy0 hy.2 _
    have h2 : y^(p-1-1)*c≤b^(p-1-1)*C := mul_le_mul h1 hcC hc0 (pow_nonneg hb0 _)
    change ‖(((p:ℝ)*(((p-1:ℕ):ℝ)*y^(p-1-1))*c:ℝ):ℂ)‖≤B2
    rw [Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg (by positivity)]
    calc (p:ℝ)*(((p-1:ℕ):ℝ)*y^(p-1-1))*c=(p:ℝ)*((p-1:ℕ):ℝ)*(y^(p-1-1)*c) := by ring
      _≤(p:ℝ)*((p-1:ℕ):ℝ)*(b^(p-1-1)*C) := mul_le_mul_of_nonneg_left h2 (by positivity)
      _=(p:ℝ)*((p-1:ℕ):ℝ)*b^(p-1-1)*C := by ring
      _≤B2 := hB2

theorem hasDerivAt_phase (y : ℝ) :
    HasDerivAt SurrogateMonomialRows.phase
      (SurrogateMonomialRows.phase y*(((π*1:ℝ):ℂ)*Complex.I)) y :=
  ((((hasDerivAt_id' y).const_mul π).ofReal_comp).mul_const Complex.I).cexp

theorem norm_phase (y : ℝ) : ‖SurrogateMonomialRows.phase y‖=1 :=
  Complex.norm_exp_ofReal_mul_I _

theorem norm_phaseRate : ‖(((π*1:ℝ):ℂ)*Complex.I)‖=π := by
  rw [mul_one,norm_mul,Complex.norm_real,Complex.norm_I,mul_one,Real.norm_eq_abs,
    abs_of_pos Real.pi_pos]

/-- The anchor phase `exp(iπt)` in the moving coordinate, with `22/7` for π. -/
theorem phase_defect_le (R : (Fin 3 → Bool) → ℂ) (G : (Fin 3 → ℝ) → ℂ) {s : Fin 3 → ℝ}
    (hs : unitBox s) (i : Fin 3) {a b : ℝ} (hab : a≤b)
    (hG : ∀ x,G (Function.update s i x)=SurrogateMonomialRows.phase (rescale a b x))
    {M D : ℝ} (hM : ∀ v,‖R v‖≤M)
    (hD : ∀ v,‖R (Function.update v i true)-R (Function.update v i false)‖≤D) :
    ‖defect (fun s => interp R s*G s) s i‖≤(b-a)^2*M*(22/7)^2/8+(b-a)*D*(22/7)/4 := by
  have hpi : π≤22/7 := (lt_trans Real.pi_lt_d4 (by norm_num)).le
  refine product_defect_le R G hs i hab SurrogateMonomialRows.phase
    (fun y => SurrogateMonomialRows.phase y*(((π*1:ℝ):ℂ)*Complex.I))
    (fun y => SurrogateMonomialRows.phase y*(((π*1:ℝ):ℂ)*Complex.I)*
      (((π*1:ℝ):ℂ)*Complex.I))
    hG (fun y _ => hasDerivAt_phase y) (fun y _ => (hasDerivAt_phase y).mul_const _)
    (fun y _ => (((hasDerivAt_phase y).mul_const _).mul_const _).continuousAt.continuousWithinAt)
    hM hD ?_ ?_
  · intro y _
    change ‖SurrogateMonomialRows.phase y*(((π*1:ℝ):ℂ)*Complex.I)‖≤22/7
    rw [norm_mul,norm_phase,norm_phaseRate,one_mul]
    exact hpi
  · intro y _
    change ‖SurrogateMonomialRows.phase y*(((π*1:ℝ):ℂ)*Complex.I)*
      (((π*1:ℝ):ℂ)*Complex.I)‖≤(22/7)^2
    rw [norm_mul,norm_mul,norm_phase,norm_phaseRate,one_mul]
    calc π*π≤(22/7)*(22/7) := mul_le_mul hpi hpi Real.pi_pos.le (by norm_num)
      _=(22/7)^2 := by norm_num

end
end Erdos513.SurrogateBoxLine
