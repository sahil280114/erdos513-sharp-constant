/- Tensor interpolation with coordinate errors combined before the Euclidean
norm, as required by the vertex-dependent Table D rows.
Original mathematics: Howe--Huffman--Kohlmeyer--Kruer, Hexagon 2611.00583v1.
Prepared with AI assistance. -/
import Erdos513.SurrogateNormsParameterCertificates

namespace Erdos513.SurrogateTensorRemainder
open SurrogateNorms SurrogateCoefficientMean SurrogateParameter
open scoped BigOperators
noncomputable section

variable {δ E : Type*} [Fintype δ] [DecidableEq δ]
  [NormedAddCommGroup E] [NormedSpace ℝ E]

def SeparatelyAffine (I : (δ → ℝ) → E) : Prop :=
  ∀ s,unitBox s → ∀ i,(1-s i) • I (Function.update s i 0)+
    s i • I (Function.update s i 1)=I s

/-- A tensor interpolant has at most the sum of the pure-coordinate errors.
This holds in arbitrary real normed spaces, including each complex coefficient. -/
theorem norm_remainder_le (f I : (δ → ℝ) → E) (err : δ → ℝ)
    (hI : SeparatelyAffine I) (hcorner : ∀ v,isCorner v → I v=f v)
    (hline : ∀ s,unitBox s → ∀ i,
      ‖(1-s i) • f (Function.update s i 0)+s i • f (Function.update s i 1)-f s‖≤err i)
    (s : δ → ℝ) (hs : unitBox s) : ‖I s-f s‖≤∑ i,err i := by
  have hc : ∀ v,isCorner v → (0:ℝ)≤ -‖I v-f v‖ := by
    intro v hv
    rw [hcorner v hv,sub_self,norm_zero,neg_zero]
  have hl : ∀ v,unitBox v → ∀ i,
      (1-v i)*(-‖I (Function.update v i 0)-f (Function.update v i 0)‖)+
        v i*(-‖I (Function.update v i 1)-f (Function.update v i 1)‖)-err i≤ -‖I v-f v‖ := by
    intro v hv i
    have he : I v-f v=
        ((1-v i) • (I (Function.update v i 0)-f (Function.update v i 0))+
          v i • (I (Function.update v i 1)-f (Function.update v i 1)))+
        ((1-v i) • f (Function.update v i 0)+v i • f (Function.update v i 1)-f v) := by
      rw [←hI v hv i]
      module
    have hn := norm_add_le
      ((1-v i) • (I (Function.update v i 0)-f (Function.update v i 0)))
      (v i • (I (Function.update v i 1)-f (Function.update v i 1)))
    rw [norm_smul,norm_smul,Real.norm_eq_abs,Real.norm_eq_abs,
      abs_of_nonneg (sub_nonneg.mpr (hv i).2),abs_of_nonneg (hv i).1] at hn
    have hb := (norm_add_le
      ((1-v i) • (I (Function.update v i 0)-f (Function.update v i 0))+
        v i • (I (Function.update v i 1)-f (Function.update v i 1)))
      ((1-v i) • f (Function.update v i 0)+v i • f (Function.update v i 1)-f v)).trans
      (add_le_add hn (hline v hv i))
    rw [←he] at hb
    linarith
  have h := tensor_lower_bound (fun v => -‖I v-f v‖) err hc hl s hs
  linarith

variable {ι κ : Type*} [Fintype ι] [Fintype κ] {M : ℕ}

/-- Separately affine numerator and coefficient interpolants inherit the
minimum of the corner margins from convexity of the genuine angular mean. -/
theorem interpolant_margin_lower (F : MagnitudeNorm ι)
    (N : (δ → ℝ) → ℝ) (P : κ → (δ → ℝ) → Coefficients ι M)
    (hN : SeparatelyAffine N) (hP : ∀ k,SeparatelyAffine (P k)) {C m : ℝ}
    (hC : 0≤C) (hc : ∀ v,isCorner v → m≤coefficientMargin F C (N v) (fun k => P k v))
    (s : δ → ℝ) (hs : unitBox s) : m≤coefficientMargin F C (N s) (fun k => P k s) := by
  have hl : ∀ v,unitBox v → ∀ i,
      (1-v i)*coefficientMargin F C (N (Function.update v i 0)) (fun k => P k (Function.update v i 0))+
        v i*coefficientMargin F C (N (Function.update v i 1)) (fun k => P k (Function.update v i 1))-0≤
          coefficientMargin F C (N v) (fun k => P k v) := by
    intro v hv i
    have hn := hN v hv i
    simp only [smul_eq_mul] at hn
    have hp (k : κ) := (value_convex F).2 (Set.mem_univ (P k (Function.update v i 0)))
      (Set.mem_univ (P k (Function.update v i 1)))
      (sub_nonneg.mpr (hv i).2) (hv i).1 (by ring : (1-v i)+v i=1)
    simp only [hP _ v hv i,smul_eq_mul] at hp
    have hsum := Finset.sum_le_sum (s:=Finset.univ) (fun k _ => hp k)
    simp only [Finset.sum_add_distrib,←Finset.mul_sum] at hsum
    have hh := mul_le_mul_of_nonneg_left hsum hC
    unfold coefficientMargin
    nlinarith only [hn,hh]
  have h := tensor_lower_bound (fun v => coefficientMargin F C (N v) (fun k => P k v))
    (fun _ => 0) hc hl s hs
  simpa only [Finset.sum_const_zero,sub_zero] using h

end
end Erdos513.SurrogateTensorRemainder
