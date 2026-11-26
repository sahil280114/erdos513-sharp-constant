/- Tensor corner interpolation on the unit box: weights, separate affineness,
corner values, and the endpoint-magnitude and edge-difference bounds needed
for vertex-dependent raw rows.
Original mathematics: Howe--Huffman--Kohlmeyer--Kruer, Hexagon 2611.00583v1,
Section 8. Reused Lean foundations: Tejasvi Singh Tomar (Apache-2.0).
Prepared with AI assistance. -/
import Erdos513.SurrogateTensorRemainder

namespace Erdos513.SurrogateBoxTensor
open SurrogateParameter SurrogateTensorRemainder
open scoped BigOperators
noncomputable section

variable {δ : Type*} [Fintype δ] [DecidableEq δ]

/-- Tensor weight of the Boolean corner `v` at the point `s`. -/
def weight (v : δ → Bool) (s : δ → ℝ) : ℝ := ∏ i, if v i then s i else 1-s i

theorem weight_nonneg (v : δ → Bool) {s : δ → ℝ} (hs : unitBox s) : 0≤weight v s := by
  apply Finset.prod_nonneg
  intro i _
  split_ifs
  · exact (hs i).1
  · exact sub_nonneg.mpr (hs i).2

theorem sum_weight (s : δ → ℝ) : ∑ v : δ → Bool,weight v s=1 := by
  have h : ∀ i,(∑ b : Bool,if b then s i else 1-s i)=1 := by
    intro i
    rw [Fintype.sum_bool]
    simp
  unfold weight
  rw [←Fintype.prod_sum (fun i (b : Bool) => if b then s i else 1-s i)]
  simp only [h,Finset.prod_const_one]

theorem weight_update (v : δ → Bool) (s : δ → ℝ) (i : δ) (x : ℝ) :
    weight v (Function.update s i x)=
      (if v i then x else 1-x)*∏ j ∈ Finset.univ.erase i,(if v j then s j else 1-s j) := by
  unfold weight
  rw [←Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ i)]
  simp only [Function.update_self]
  congr 1
  refine Finset.prod_congr rfl fun j hj => ?_
  rw [Function.update_of_ne (Finset.ne_of_mem_erase hj)]

theorem weight_line (v : δ → Bool) (s : δ → ℝ) (i : δ) (x : ℝ) :
    weight v (Function.update s i x)=
      (1-x)*weight v (Function.update s i 0)+x*weight v (Function.update s i 1) := by
  rw [weight_update v s i x,weight_update v s i 0,weight_update v s i 1]
  split_ifs <;> ring

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- The tensor interpolant of eight (in general `2^δ`) corner values. -/
def interp (F : (δ → Bool) → E) (s : δ → ℝ) : E := ∑ v,weight v s • F v

theorem interp_line (F : (δ → Bool) → E) (s : δ → ℝ) (i : δ) (x : ℝ) :
    interp F (Function.update s i x)=
      (1-x) • interp F (Function.update s i 0)+x • interp F (Function.update s i 1) := by
  unfold interp
  rw [Finset.smul_sum,Finset.smul_sum,←Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun v _ => ?_
  rw [weight_line v s i x,add_smul,mul_smul,mul_smul]

theorem interp_separatelyAffine (F : (δ → Bool) → E) : SeparatelyAffine (interp F) := by
  intro s _ i
  have h := interp_line F s i (s i)
  rw [Function.update_eq_self] at h
  exact h.symm

theorem interp_sub (F G : (δ → Bool) → E) (s : δ → ℝ) :
    interp (fun v => F v-G v) s=interp F s-interp G s := by
  simp only [interp,smul_sub,Finset.sum_sub_distrib]

/-- The real point of a Boolean corner. -/
def boolPoint (v : δ → Bool) : δ → ℝ := fun i => if v i then 1 else 0

theorem weight_boolPoint (u v : δ → Bool) :
    weight u (boolPoint v)=if u=v then 1 else 0 := by
  unfold weight boolPoint
  by_cases h : u=v
  · rw [if_pos h]
    subst h
    apply Finset.prod_eq_one
    intro i _
    cases u i <;> simp
  · rw [if_neg h]
    obtain ⟨i,hi⟩ := Function.ne_iff.mp h
    apply Finset.prod_eq_zero (Finset.mem_univ i)
    cases hu : u i <;> cases hv : v i <;> simp_all

theorem interp_boolPoint (F : (δ → Bool) → E) (v : δ → Bool) :
    interp F (boolPoint v)=F v := by
  simp only [interp,weight_boolPoint,ite_smul,one_smul,zero_smul,Finset.sum_ite_eq',
    Finset.mem_univ,if_true]

theorem boolPoint_decide {x : δ → ℝ} (hx : isCorner x) :
    boolPoint (fun i => decide (x i=1))=x := by
  funext i
  rcases hx i with h | h <;> simp [boolPoint,h]

/-- The interpolant of the corner values of `f` agrees with `f` at corners. -/
theorem interp_corner (f : (δ → ℝ) → E) {x : δ → ℝ} (hx : isCorner x) :
    interp (fun v => f (boolPoint v)) x=f x := by
  calc interp (fun v => f (boolPoint v)) x
      =interp (fun v => f (boolPoint v)) (boolPoint (fun i => decide (x i=1))) := by
        rw [boolPoint_decide hx]
    _=f (boolPoint (fun i => decide (x i=1))) := interp_boolPoint _ _
    _=f x := by rw [boolPoint_decide hx]

theorem norm_interp_le (F : (δ → Bool) → E) {s : δ → ℝ} (hs : unitBox s) {M : ℝ}
    (hM : ∀ v,‖F v‖≤M) : ‖interp F s‖≤M := by
  calc ‖interp F s‖≤∑ v,‖weight v s • F v‖ := norm_sum_le _ _
    _=∑ v,weight v s*‖F v‖ := by
      refine Finset.sum_congr rfl fun v _ => ?_
      rw [norm_smul,Real.norm_eq_abs,abs_of_nonneg (weight_nonneg v hs)]
    _≤∑ v,weight v s*M := Finset.sum_le_sum fun v _ =>
      mul_le_mul_of_nonneg_left (hM v) (weight_nonneg v hs)
    _=M := by rw [←Finset.sum_mul,sum_weight,one_mul]

/-- Reversal of the Boolean coordinate `i`. -/
def flip (i : δ) (v : δ → Bool) : δ → Bool := Function.update v i (!v i)

theorem flip_flip (i : δ) (v : δ → Bool) : flip i (flip i v)=v := by
  funext j
  by_cases hj : j=i
  · subst hj
    simp [flip]
  · simp [flip,Function.update_of_ne hj]

def flipEquiv (i : δ) : (δ → Bool) ≃ (δ → Bool) where
  toFun := flip i
  invFun := flip i
  left_inv := flip_flip i
  right_inv := flip_flip i

theorem weight_flip (i : δ) (v : δ → Bool) (s : δ → ℝ) :
    weight (flip i v) (Function.update s i 1)=weight v (Function.update s i 0) := by
  unfold weight
  refine Finset.prod_congr rfl fun j _ => ?_
  by_cases hj : j=i
  · subst hj
    cases h : v j <;> simp [flip,h]
  · simp [flip,Function.update_of_ne hj]

/-- Corner values not depending on coordinate `i` have an interpolant not
depending on it either. -/
theorem interp_flip_indep (G : (δ → Bool) → E) (i : δ) (hG : ∀ v,G (flip i v)=G v)
    (s : δ → ℝ) : interp G (Function.update s i 1)=interp G (Function.update s i 0) := by
  unfold interp
  rw [←Equiv.sum_comp (flipEquiv i) (fun v => weight v (Function.update s i 1) • G v)]
  refine Finset.sum_congr rfl fun v _ => ?_
  change weight (flip i v) (Function.update s i 1) • G (flip i v)=_
  rw [weight_flip,hG]

theorem update_eq_of_apply (v : δ → Bool) (i : δ) {b : Bool} (h : v i=b) :
    Function.update v i b=v := by
  rw [←h]
  exact Function.update_eq_self i v

theorem interp_update_true (F : (δ → Bool) → E) (i : δ) (s : δ → ℝ) :
    interp (fun v => F (Function.update v i true)) (Function.update s i 1)=
      interp F (Function.update s i 1) := by
  unfold interp
  refine Finset.sum_congr rfl fun v _ => ?_
  change weight v (Function.update s i 1) • F (Function.update v i true)=
    weight v (Function.update s i 1) • F v
  cases h : v i
  · have hw : weight v (Function.update s i 1)=0 := by
      rw [weight_update,h]
      simp
    rw [hw,zero_smul,zero_smul]
  · rw [update_eq_of_apply v i h]

theorem interp_update_false (F : (δ → Bool) → E) (i : δ) (s : δ → ℝ) :
    interp (fun v => F (Function.update v i false)) (Function.update s i 0)=
      interp F (Function.update s i 0) := by
  unfold interp
  refine Finset.sum_congr rfl fun v _ => ?_
  change weight v (Function.update s i 0) • F (Function.update v i false)=
    weight v (Function.update s i 0) • F v
  cases h : v i
  · rw [update_eq_of_apply v i h]
  · have hw : weight v (Function.update s i 0)=0 := by
      rw [weight_update,h]
      simp
    rw [hw,zero_smul,zero_smul]

/-- The difference of the two endpoint interpolants in coordinate `i` is the
interpolant of the edge differences. -/
theorem interp_edge (F : (δ → Bool) → E) (i : δ) (s : δ → ℝ) :
    interp F (Function.update s i 1)-interp F (Function.update s i 0)=
      interp (fun v => F (Function.update v i true)-F (Function.update v i false))
        (Function.update s i 1) := by
  have hG : ∀ v,(fun v => F (Function.update v i false)) (flip i v)=
      (fun v => F (Function.update v i false)) v := by
    intro v
    simp [flip]
  calc interp F (Function.update s i 1)-interp F (Function.update s i 0)
      =interp (fun v => F (Function.update v i true)) (Function.update s i 1)-
        interp (fun v => F (Function.update v i false)) (Function.update s i 0) := by
        rw [interp_update_true F i s,interp_update_false F i s]
    _=interp (fun v => F (Function.update v i true)) (Function.update s i 1)-
        interp (fun v => F (Function.update v i false)) (Function.update s i 1) := by
        rw [interp_flip_indep (fun v => F (Function.update v i false)) i hG s]
    _=_ := (interp_sub _ _ _).symm

theorem norm_interp_edge_le (F : (δ → Bool) → E) (i : δ) {s : δ → ℝ} (hs : unitBox s)
    {D : ℝ} (hD : ∀ v,‖F (Function.update v i true)-F (Function.update v i false)‖≤D) :
    ‖interp F (Function.update s i 1)-interp F (Function.update s i 0)‖≤D := by
  rw [interp_edge]
  exact norm_interp_le _ (unitBox_update hs i (by norm_num : (1:ℝ) ∈ Set.Icc (0:ℝ) 1)) hD

end
end Erdos513.SurrogateBoxTensor
