/- The known-coefficient test at the middle knot of a Section 10 configuration:
the four tied coefficients at the middle radius and the resulting dual bound
for the test vector `X+z+ξz², Yz³` (with the actual anchor phases).
Original mathematics: Will Howe, Grant Huffman, Jensen Kohlmeyer, Liam Kruer,
Hexagon 2611.00583v1, Sections 8 and 10. Reused Lean foundations: Tejasvi
Singh Tomar (Apache-2.0). Prepared with AI assistance. -/
import Erdos513.DropPruneCyclic

namespace Erdos513.DropPrune
open Complex SurrogateDModels DropParameters ThreeKnotProfiles LocalKnotsDuality
open SurrogateNorms SurrogateCoefficientMean SurrogateFourierDuality
open scoped BigOperators
noncomputable section

variable {f : ℂ → ℂ}

/-- At the middle knot the first tied coefficient has magnitude `(r₀/r₁)^{gap 0}`. -/
theorem middle_left (K : LocalKnots f) :
    knotCoefficients K (-(K.gap 0:ℤ)) 1=
      (((K.radius 0/K.radius 1)^K.gap 0:ℝ):ℂ)*phase f (K.index 0) := by
  have h := shared_anchor_transport (K.radius_pos 0) (K.radius_pos 1) (isMax_zero_one K)
    (isMax_one_one K) (K.index 1) (-(K.gap 0:ℤ))
  rw [show (K.index 1:ℤ)-(K.index 1:ℤ)-(-(K.gap 0:ℤ))=(K.gap 0:ℤ) by ring,zpow_natCast] at h
  have ht := tied_lower K
  unfold knotCoefficients at ht ⊢
  rw [h,ht]

/-- At the middle knot the last tied coefficient has magnitude `(r₁/r₂)^{gap 2}`. -/
theorem middle_right (K : LocalKnots f) :
    knotCoefficients K ((K.gap 1:ℤ)+(K.gap 2:ℤ)) 1=
      (((K.radius 1/K.radius 2)^K.gap 2:ℝ):ℂ)*phase f (K.index 3) := by
  have h := shared_anchor_transport (K.radius_pos 2) (K.radius_pos 1) (isMax_two_two K)
    (isMax_one_two K) (K.index 1) ((K.gap 1:ℤ)+(K.gap 2:ℤ))
  rw [show (K.index 2:ℤ)-(K.index 1:ℤ)-((K.gap 1:ℤ)+(K.gap 2:ℤ))=-(K.gap 2:ℤ) by
    rw [gap_one_cast K]; ring,zpow_neg,zpow_natCast,←inv_pow,inv_div] at h
  have ht := tied_upper K
  unfold knotCoefficients at ht ⊢
  rw [h,ht]

/-- The known-coefficient test vector `Xφ₀+φ₁z+φ₂z², Yφ₃` at the middle knot;
`φ_i` are the actual phases of the four tied coefficients. In the gauge of the
paper it is `X+z+ξz², Yz³`. -/
def testVector (K : LocalKnots f) (X Y : ℝ) : Coefficients (Fin 2) 3 :=
  WithLp.toLp 2 (fun v : Fin 2 × Fin 3 =>
    ![![(X:ℂ)*phase f (K.index 0),phase f (K.index 1),phase f (K.index 2)],
      ![(Y:ℂ)*phase f (K.index 3),0,0]] v.1 v.2)

theorem testVector_00 (K : LocalKnots f) (X Y : ℝ) :
    testVector K X Y (0,0)=(X:ℂ)*phase f (K.index 0) := rfl
theorem testVector_01 (K : LocalKnots f) (X Y : ℝ) :
    testVector K X Y (0,1)=phase f (K.index 1) := rfl
theorem testVector_02 (K : LocalKnots f) (X Y : ℝ) :
    testVector K X Y (0,2)=phase f (K.index 2) := rfl
theorem testVector_10 (K : LocalKnots f) (X Y : ℝ) :
    testVector K X Y (1,0)=(Y:ℂ)*phase f (K.index 3) := rfl
theorem testVector_11 (K : LocalKnots f) (X Y : ℝ) : testVector K X Y (1,1)=0 := rfl
theorem testVector_12 (K : LocalKnots f) (X Y : ℝ) : testVector K X Y (1,2)=0 := rfl

/-- The exact value of the pairing of the middle profile with the test vector. -/
theorem pairing_value (K : LocalKnots f) (hd : K.gap 0=K.gap 1) (X Y : ℝ) :
    (∑ i,∑ n : Fin 3,star (testVector K X Y (i,n))*
      coefficient f (K.radius 1) (K.index 1) (residues K i+(K.gap 1:ℤ)*(n.val:ℤ)))=
    ((X*(K.radius 0/K.radius 1)^K.gap 1+2+Y*(K.radius 1/K.radius 2)^K.gap 2:ℝ):ℂ) := by
  have v0 : ((0:Fin 3).val:ℤ)=0 := rfl
  have v1 : ((1:Fin 3).val:ℤ)=1 := rfl
  have v2 : ((2:Fin 3).val:ℤ)=2 := rfl
  have f00 : residues K 0+(K.gap 1:ℤ)*((0:Fin 3).val:ℤ)=-(K.gap 0:ℤ) := by
    rw [residues_zero,v0,hd]; ring
  have f01 : residues K 0+(K.gap 1:ℤ)*((1:Fin 3).val:ℤ)=0 := by
    rw [residues_zero,v1]; ring
  have f02 : residues K 0+(K.gap 1:ℤ)*((2:Fin 3).val:ℤ)=(K.gap 1:ℤ) := by
    rw [residues_zero,v2]; ring
  have f10 : residues K 1+(K.gap 1:ℤ)*((0:Fin 3).val:ℤ)=(K.gap 1:ℤ)+(K.gap 2:ℤ) := by
    rw [residues_one,v0]; ring
  have c0 := middle_left K
  have c1 := tied_zero_one K
  have c2 := tied_gap_one K
  have c3 := middle_right K
  unfold knotCoefficients at c0 c1 c2 c3
  rw [Fin.sum_univ_two,Fin.sum_univ_three,Fin.sum_univ_three,f00,f01,f02,f10,c0,c1,c2,c3,
    testVector_00,testVector_01,testVector_02,testVector_10,testVector_11,testVector_12,hd]
  have h0 := star_phase_mul K 0
  have h1 := star_phase_mul K 1
  have h2 := star_phase_mul K 2
  have h3 := star_phase_mul K 3
  generalize (K.radius 0/K.radius 1)^K.gap 1=A
  generalize (K.radius 1/K.radius 2)^K.gap 2=B
  simp only [star_mul',star_zero,zero_mul,add_zero,Complex.star_def,Complex.conj_ofReal]
  push_cast
  linear_combination ((X:ℂ)*(A:ℂ))*h0+h1+h2+((Y:ℂ)*(B:ℂ))*h3

/-- Dual bound at the middle knot for the known-coefficient test vector and any
norm majorizing the cyclic scalar mean of the two residue classes. -/
theorem pairing_le (hf : Differentiable ℂ f) (K : LocalKnots f) (hd : K.gap 0=K.gap 1)
    [NeZero (K.gap 1)] (F : MagnitudeNorm (Fin 2))
    (hcyclic : CyclicCap (D:=K.gap 1) F (residues K)) {C : ℝ} (hcap : K.Capped C)
    (X Y : ℝ) :
    X*(K.radius 0/K.radius 1)^K.gap 1+2+Y*(K.radius 1/K.radius 2)^K.gap 2≤
      C*value F (testVector K X Y) := by
  have h := SurrogateFourierDuality.re_pairing_le F (testVector K X Y) (residues K) hcyclic
    (continuous_profile hf.continuous (K.radius 1) (K.index 1))
    (profile_cap hf.continuous (K.radius_pos 1) (isMax_one_one K) (hcap 1) (K.index 1))
  simp only [coeff_profile hf (K.radius_pos 1)] at h
  rw [pairing_value K hd X Y,Complex.ofReal_re] at h
  exact h

theorem value_le_norm (F : MagnitudeNorm (Fin 2)) (p : Coefficients (Fin 2) 3) :
    value F p≤‖p‖ := by
  have h := value_sub_le_norm F p 0
  have h0 : value F (0:Coefficients (Fin 2) 3)=0 := by simp [value]
  rw [h0,sub_zero,sub_zero] at h
  exact h

theorem norm_testVector_sq (K : LocalKnots f) (X Y : ℝ) :
    ‖testVector K X Y‖^2=X^2+2+Y^2 := by
  rw [EuclideanSpace.norm_sq_eq,Fintype.sum_prod_type,Fin.sum_univ_two,Fin.sum_univ_three,
    Fin.sum_univ_three,testVector_00,testVector_01,testVector_02,testVector_10,
    testVector_11,testVector_12]
  simp only [norm_mul,Complex.norm_real,Real.norm_eq_abs,norm_phase_index,mul_one,norm_zero,
    sq_abs]
  ring

end
end Erdos513.DropPrune
