/- Integer samples of the genuine Section 7 two-circle test.
Howe--Huffman--Kohlmeyer--Kruer, Hexagon 2611.00583v1.
The phase enclosures reuse the previously proved Taylor root table.
Prepared with AI assistance. -/
import Erdos513.MixedArithmeticQuadrature
import Erdos513.SurrogateNormsSCorner

namespace Erdos513.MixedArithmeticSamples
open Complex Certificates.IntervalKernel MixedArithmeticPolynomial MixedArithmeticMean
open MixedArithmeticQuadrature SurrogateSamples SurrogateCoefficientMean
open scoped BigOperators
noncomputable section
set_option maxHeartbeats 800000

def parameter (v : Fin 3 → ℤ) : Fin 3 → ℝ := fun i => (v i:ℝ)/5
def coefficients (v : Fin 3 → ℤ) : Fin 8 → GI :=
  ![⟨5,0⟩,⟨15,0⟩,⟨15,0⟩,⟨5,0⟩,⟨v 0,0⟩,⟨-v 0,0⟩,⟨v 1,v 2⟩,⟨-v 1,v 2⟩]
def indices (r s : ZMod 256) : Fin 8 → ZMod 256 :=
  ![-r,0,r,2*r,-s,s,3*r-s,-r+s]
def root (r : ZMod 256) : GI := ⟨(SurrogateSCorner.rootInts r).1,(SurrogateSCorner.rootInts r).2⟩
def sample (v : Fin 3 → ℤ) (r s : ZMod 256) : GI :=
  ⟨∑ a,((coefficients v a).mul (root (indices r s a))).re,
    ∑ a,((coefficients v a).mul (root (indices r s a))).im⟩
def coefficientSize (v : Fin 3 → ℤ) : ℕ := ∑ a,(coefficients v a).l1
def modulusUpper (z : GI) : ℕ := sqrtUp (z.re^2+z.im^2).toNat
def sampleUpper (v : Fin 3 → ℤ) (r s : ZMod 256) : ℕ := modulusUpper (sample v r s)

theorem integer_norm_le (z : GI) : ‖z.toC‖≤(modulusUpper z:ℝ) := by
  have hz : 0≤z.re^2+z.im^2 := add_nonneg (sq_nonneg _) (sq_nonneg _)
  have h := sqrtUp_spec (z.re^2+z.im^2).toNat
  have hi : z.re^2+z.im^2≤(modulusUpper z:ℤ)^2 := by
    have hh : ((z.re^2+z.im^2).toNat:ℤ)≤
        (sqrtUp (z.re^2+z.im^2).toNat:ℤ)*sqrtUp (z.re^2+z.im^2).toNat := by exact_mod_cast h
    rw [Int.toNat_of_nonneg hz] at hh
    simpa only [modulusUpper,pow_two] using hh
  have hr : (z.re:ℝ)^2+(z.im:ℝ)^2≤(modulusUpper z:ℝ)^2 := by exact_mod_cast hi
  have he : ‖z.toC‖^2=(z.re:ℝ)^2+(z.im:ℝ)^2 := by
    rw [←Complex.normSq_eq_norm_sq]; simp [GI.toC,Complex.normSq_apply,pow_two]
  nlinarith [norm_nonneg z.toC,Nat.cast_nonneg (α:=ℝ) (modulusUpper z)]

theorem root_error (r : ZMod 256) :
    ‖(ZMod.stdAddChar r:ℂ)-(root r).toC/(2:ℂ)^30‖≤(1/(2:ℝ)^27) := by
  have h := (gridRoot_error 30 48 SurrogateSCorner.phase_checked r).trans
    ((Rat.cast_le (K:=ℝ)).mpr (SurrogateSCorner.errors_checked r))
  rw [SurrogateSCorner.roots_checked] at h
  have he : pointValue (SurrogateSCorner.roots r)=(root r).toC/(2:ℂ)^30 := by
    norm_num [SurrogateSCorner.roots,pointValue,root,GI.toC,Complex.ext_iff,
      Complex.div_re,Complex.div_im]
  rw [he] at h
  simpa [SurrogateSCorner.rootError] using h

theorem sample_value (v : Fin 3 → ℤ) (r s : ZMod 256) :
    (sample v r s).toC=∑ a,(coefficients v a).toC*(root (indices r s a)).toC := by
  simp only [←GI.toC_mul]
  apply Complex.ext <;> simp [sample,GI.toC]

theorem norm_le_size (z : GI) : ‖z.toC‖≤(z.l1:ℝ) := by
  rw [GI.l1_cast]
  exact Complex.norm_le_abs_re_add_abs_im _

theorem discrete_error (v : Fin 3 → ℤ) (r s : ZMod 256) :
    ‖(∑ a,(coefficients v a).toC*ZMod.stdAddChar (indices r s a))-
        (sample v r s).toC/(2:ℂ)^30‖≤(coefficientSize v:ℝ)/(2:ℝ)^27 := by
  rw [sample_value,Finset.sum_div,←Finset.sum_sub_distrib]
  have he (a : Fin 8) : (coefficients v a).toC*ZMod.stdAddChar (indices r s a)-
      (coefficients v a).toC*(root (indices r s a)).toC/(2:ℂ)^30=
        (coefficients v a).toC*(ZMod.stdAddChar (indices r s a)-(root (indices r s a)).toC/(2:ℂ)^30) := by ring
  simp_rw [he]
  apply (norm_sum_le _ _).trans
  calc
    _ ≤ ∑ a,((coefficients v a).l1:ℝ)*(1/(2:ℝ)^27) := by
      apply Finset.sum_le_sum
      intro a _
      rw [norm_mul]
      exact mul_le_mul (norm_le_size _) (root_error _) (norm_nonneg _) (Nat.cast_nonneg _)
    _ = _ := by simp only [coefficientSize,Nat.cast_sum,←Finset.sum_mul]; ring

theorem discrete_norm_le (v : Fin 3 → ℤ) (r s : ZMod 256) :
    ‖∑ a,(coefficients v a).toC*ZMod.stdAddChar (indices r s a)‖≤
      (sampleUpper v r s:ℝ)/(2:ℝ)^30+(coefficientSize v:ℝ)/(2:ℝ)^27 := by
  have h := norm_le_norm_add_norm_sub
    ((sample v r s).toC/(2:ℂ)^30) (∑ a,(coefficients v a).toC*ZMod.stdAddChar (indices r s a))
  have hr : ‖(sample v r s).toC/(2:ℂ)^30‖≤(sampleUpper v r s:ℝ)/(2:ℝ)^30 := by
    norm_num only [norm_div,norm_pow,Complex.norm_ofNat]
    exact div_le_div_of_nonneg_right (integer_norm_le _) (by positivity)
  exact h.trans (add_le_add hr (by simpa only [norm_sub_rev] using discrete_error v r s))

theorem discrete_identity (v : Fin 3 → ℤ) (r s : ZMod 256) :
    (∑ a,(coefficients v a).toC*ZMod.stdAddChar (indices r s a))=
      15*polynomial ((v 0:ℝ)/5) (gamma (parameter v)) (ZMod.stdAddChar r) (ZMod.stdAddChar s) := by
  have h2 : ZMod.stdAddChar (2*r)=(ZMod.stdAddChar r)^2 := by
    rw [show 2*r=r+r by ring,AddChar.map_add_eq_mul]; ring
  have h3 : ZMod.stdAddChar (3*r)=(ZMod.stdAddChar r)^3 := by
    rw [show 3*r=r+r+r by ring,AddChar.map_add_eq_mul,AddChar.map_add_eq_mul]; ring
  simp only [coefficients,indices,Fin.sum_univ_succ]
  norm_num only [Matrix.cons_val_zero,Matrix.cons_val_succ,Matrix.head_cons,
    Fin.sum_univ_zero,add_zero,Fin.reduceFinMk]
  rw [sub_eq_add_neg,AddChar.map_add_eq_mul,AddChar.map_add_eq_mul,h2,h3]
  simp only [AddChar.map_neg_eq_conj,AddChar.map_zero_eq_one,←Complex.star_def]
  apply Complex.ext <;> simp [polynomial,MixedSeparatedFiber.central,gamma,parameter,GI.toC,
    Complex.mul_re,Complex.mul_im,Complex.div_re,Complex.div_im,pow_succ] <;> ring

def firstIndex (j : ZMod 128) : ZMod 256 := (2*(j.val:ℤ):ℤ)
def secondIndex (k : ZMod 64) : ZMod 256 := (4*(k.val:ℤ):ℤ)

theorem first_character (j : ZMod 128) :
    ZMod.stdAddChar (firstIndex j)=Fejer.character 1 (grid 128 j) := by
  unfold firstIndex
  rw [ZMod.stdAddChar_coe]
  unfold Fejer.character grid SurrogateGrid.gridStep
  push_cast
  congr 1
  ring

theorem second_character (k : ZMod 64) :
    ZMod.stdAddChar (secondIndex k)=Fejer.character 1 (grid 64 k) := by
  unfold secondIndex
  rw [ZMod.stdAddChar_coe]
  unfold Fejer.character grid SurrogateGrid.gridStep
  push_cast
  congr 1
  ring

theorem sample_norm_le (v : Fin 3 → ℤ) (j : ZMod 128) (k : ZMod 64) :
    ‖evaluate (parameter v) (grid 128 j) (grid 64 k)‖≤
      (sampleUpper v (firstIndex j) (secondIndex k):ℝ)/(15*2^30)+
        (coefficientSize v:ℝ)/(15*2^27) := by
  have h := discrete_norm_le v (firstIndex j) (secondIndex k)
  rw [discrete_identity,first_character,second_character,norm_mul] at h
  norm_num only [Complex.norm_ofNat] at h
  change 15*‖evaluate (parameter v) (grid 128 j) (grid 64 k)‖≤_ at h
  linarith only [h]

def meshSum (v : Fin 3 → ℤ) : ℕ :=
  ∑ j : ZMod 128,∑ k : ZMod 64,sampleUpper v (firstIndex j) (secondIndex k)

def meshBound (v : Fin 3 → ℤ) (S : ℕ) : ℚ :=
  (S:ℚ)/(128*64*15*2^30)+(coefficientSize v:ℚ)/(15*2^27)

theorem mesh_bound (v : Fin 3 → ℤ) {S : ℕ} (hS : meshSum v≤S) :
    sampleMean (parameter v)≤(meshBound v S:ℝ) := by
  have h := Finset.sum_le_sum (s:=Finset.univ) (fun j _ =>
    Finset.sum_le_sum (s:=Finset.univ) (fun k _ => sample_norm_le v j k))
  simp only [Finset.sum_add_distrib,Finset.sum_const,Finset.card_univ,ZMod.card,nsmul_eq_mul,
    ←Finset.sum_div,←Nat.cast_sum] at h
  have hs : (meshSum v:ℝ)≤S := by exact_mod_cast hS
  dsimp [sampleMean,meshBound]
  push_cast
  change _≤(meshSum v:ℝ)/(15*2^30)+128*(64*((coefficientSize v:ℝ)/(15*2^27))) at h
  linarith only [h,hs]

def numeratorQ (v : Fin 3 → ℤ) : ℚ := 2+((v 0:ℚ)^2+(v 1:ℚ)^2+(v 2:ℚ)^2)/75
def errorQ (v : Fin 3 → ℤ) (G : ℚ) : ℚ :=
  (10/3)*(((8+10*G)/3)/128^2+(2*((v 0:ℚ)/5+G)/3)/64^2)

theorem numerator_cast (v : Fin 3 → ℤ) : (numeratorQ v:ℝ)=numerator (parameter v) := by
  simp only [numeratorQ,numerator,parameter]
  push_cast
  ring

theorem gamma_le (v : Fin 3 → ℤ) (G : ℚ)
    (hG : 0≤G) (h : (v 1:ℚ)^2+(v 2:ℚ)^2≤25*G^2) : ‖gamma (parameter v)‖≤(G:ℝ) := by
  have hg : (0:ℝ)≤G := by exact_mod_cast hG
  have hs : (v 1:ℝ)^2+(v 2:ℝ)^2≤25*(G:ℝ)^2 := by exact_mod_cast h
  have he : ‖gamma (parameter v)‖^2=((v 1:ℝ)^2+(v 2:ℝ)^2)/25 := by
    rw [←Complex.normSq_eq_norm_sq]
    simp [gamma,parameter,Complex.normSq_apply,pow_two]
    ring
  nlinarith [norm_nonneg (gamma (parameter v))]

theorem error_le (v : Fin 3 → ℤ) {G : ℚ} (hG : ‖gamma (parameter v)‖≤(G:ℝ)) :
    error (parameter v)≤(errorQ v G:ℝ) := by
  simp only [error,errorQ,parameter]
  push_cast
  linarith only [hG]

/-- A single vertex certificate controls the actual two-circle mean. All
root computations and the sum comparison are checked in the Lean kernel. -/
theorem vertex_margin (v : Fin 3 → ℤ) (S : ℕ) (G m : ℚ)
    (hx : 0≤v 0) (hS : meshSum v≤S) (hG : 0≤G)
    (hgamma : (v 1:ℚ)^2+(v 2:ℚ)^2≤25*G^2)
    (hm : m≤numeratorQ v-(12/7)*(meshBound v S+errorQ v G)) :
    (m:ℝ)≤margin (parameter v) := by
  have hx' : 0≤parameter v 0 := div_nonneg (by exact_mod_cast hx) (by norm_num)
  have h := (mean_le_mesh (parameter v) hx').trans
    (add_le_add (mesh_bound v hS) (error_le v (gamma_le v G hG hgamma)))
  have hh := (Rat.cast_le (K:=ℝ)).mpr hm
  simp only [Rat.cast_sub,Rat.cast_mul,Rat.cast_div,Rat.cast_ofNat,Rat.cast_add,numerator_cast] at hh
  unfold margin
  linarith only [h,hh]

end
end Erdos513.MixedArithmeticSamples
