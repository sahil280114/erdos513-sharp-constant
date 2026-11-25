/-
Exact rational finite Fourier samples and a sound angular-mean verifier.
The only numerical hypotheses are finite rational comparisons and Taylor
degree conditions. These are connected to the actual circle integral.
Prepared with AI assistance.
-/
import Erdos513.SurrogateNormsMeanCertificates
import Erdos513.SurrogateNormsPhaseCertificates

namespace Erdos513.SurrogateSamples

open Complex SurrogateNorms SurrogateGrid SurrogateCoefficientMean
open scoped BigOperators Real

def pointMul (z w : QPoint) : QPoint :=
  (z.1*w.1-z.2*w.2,z.1*w.2+z.2*w.1)
def pointL1 (z : QPoint) : ℚ := |z.1|+|z.2|

theorem pointValue_mul (z w : QPoint) : pointValue (pointMul z w)=pointValue z*pointValue w := by
  apply Complex.ext <;> simp [pointValue,pointMul,mul_re,mul_im]

theorem pointValue_sum {α : Type*} [Fintype α] (z : α → QPoint) :
    pointValue (∑ a, z a)=∑ a, pointValue (z a) := by
  apply Complex.ext <;> simp [pointValue,Prod.fst_sum,Prod.snd_sum]

theorem pointL1_cast (z : QPoint) :
    (pointL1 z:ℝ)=|(pointValue z).re|+|(pointValue z).im| := by
  simp [pointL1,pointValue]

theorem pointValue_norm_le (z : QPoint) : ‖pointValue z‖ ≤ (pointL1 z:ℝ) := by
  rw [pointL1_cast]
  exact Complex.norm_le_abs_re_add_abs_im _

variable {ι : Type*} [Fintype ι] {M J : ℕ} [NeZero J]

def gridTurn (k : ZMod J) : ℚ := 2*(k.val:ℚ)/(J:ℚ)
def gridRoot (E n : ℕ) (k : ZMod J) : QPoint := phasePoint E n (gridTurn k)
def gridRootError (E n : ℕ) (k : ZMod J) : ℚ := phaseError E n (gridTurn k)
def gridPhaseCheck (n J : ℕ) [NeZero J] : Bool :=
  decide (1 ≤ n ∧ ∀ k : ZMod J,
    2*|(piApprox*gridTurn k).num| ≤ ((n+1:ℕ):ℤ)*(piApprox*gridTurn k).den)

theorem stdAddChar_eq_phase (k : ZMod J) :
    (ZMod.stdAddChar k:ℂ)=exp (((π*(gridTurn k:ℝ)):ℝ)*I) := by
  have h := character_on_grid (N:=J) (1:ℤ) k
  simp only [Int.cast_one,one_mul] at h
  rw [h]
  unfold Fejer.character gridStep gridTurn
  push_cast
  congr 1
  ring

theorem gridRoot_error (E n : ℕ) (h : gridPhaseCheck n J=true) (k : ZMod J) :
    ‖(ZMod.stdAddChar k:ℂ)-pointValue (gridRoot E n k)‖ ≤ (gridRootError E n k:ℝ) := by
  simp only [gridPhaseCheck,decide_eq_true_eq] at h
  rw [stdAddChar_eq_phase]
  exact phasePoint_error E n (gridTurn k) h.1 (h.2 k)

def rationalSample (c : ι → Fin M → QPoint) (E n : ℕ) (k : ZMod J) (i : ι) : QPoint :=
  ∑ a, pointMul (c i a) (gridRoot E n ((a:ZMod J)*k))

def rationalSampleError (c : ι → Fin M → QPoint) (E n : ℕ) (k : ZMod J) : ℚ :=
  ∑ i, ∑ a, pointL1 (c i a)*gridRootError E n ((a:ZMod J)*k)

def coefficientVector (c : ι → Fin M → QPoint) : Coefficients ι M :=
  WithLp.toLp 2 (fun p => pointValue (c p.1 p.2))

theorem rationalSample_value (c : ι → Fin M → QPoint) (E n : ℕ) (k : ZMod J) (i : ι) :
    pointValue (rationalSample c E n k i)=
      ∑ a, pointValue (c i a)*pointValue (gridRoot E n ((a:ZMod J)*k)) := by
  simp only [rationalSample,pointValue_sum,pointValue_mul]

theorem evaluate_on_grid (c : ι → Fin M → QPoint) (k : ZMod J) :
    evaluate (coefficientVector c) (gridStep J*(k.val:ℝ))=
      fun i => ∑ a, pointValue (c i a)*(ZMod.stdAddChar ((a:ZMod J)*k):ℂ) := by
  funext i
  unfold evaluate PlateauFourier.polynomial coefficientVector
  apply Finset.sum_congr rfl
  intro a _
  rw [← character_on_grid]
  simp only [Int.cast_natCast]

/-- Full Euclidean error of the exact rational Fourier sample. Coefficient
rounding may be charged separately by coefficient-space Lipschitz continuity. -/
theorem rationalSample_error (c : ι → Fin M → QPoint) (E n : ℕ)
    (hphase : gridPhaseCheck n J=true) (k : ZMod J) :
    euclidean (evaluate (coefficientVector c) (gridStep J*(k.val:ℝ))-
      fun i => pointValue (rationalSample c E n k i)) ≤ (rationalSampleError c E n k:ℝ) := by
  have hp := polynomial_rounding_error (fun i a => pointValue (c i a))
    (fun i a => pointValue (c i a))
    (fun _ a => (ZMod.stdAddChar ((a:ZMod J)*k):ℂ))
    (fun _ a => pointValue (gridRoot E n ((a:ZMod J)*k)))
    (fun _ _ => 0) (fun _ a => (gridRootError E n ((a:ZMod J)*k):ℝ))
    (by intro i a; rw [stdAddChar_eq_phase]; exact norm_exp_ofReal_mul_I _)
    (by intro i a; simp)
    (by intro i a; exact gridRoot_error E n hphase _)
  have hnorm := euclidean_le_sum_norm
    (evaluate (coefficientVector c) (gridStep J*(k.val:ℝ))-
      fun i => pointValue (rationalSample c E n k i))
  simp only [evaluate_on_grid,Pi.sub_apply,rationalSample_value] at hnorm ⊢
  apply hnorm.trans
  convert hp using 1
  simp only [rationalSampleError,Rat.cast_sum,Rat.cast_mul,pointL1_cast,zero_add]

def rationalMoment (c : ι → Fin M → QPoint) (shift : ι → ℤ) : ℚ :=
  ∑ i, ∑ a, pointEnergy (c i a)*((a:ℚ)-(shift i:ℚ))^4

def rationalMeanBound (c : ι → Fin M → QPoint) (E n : ℕ)
    (B : ZMod J → ℚ) (D : ℚ) : ℚ :=
  (∑ k, (B k+rationalSampleError c E n k))/(J:ℚ)+((44/7:ℚ)/(J:ℚ))^2*D/12

/-- A finite rational spectral-energy and sample certificate bounds the
actual angular mean of the polynomial. The numerical upper bound B can be
supplied by graphCheck, apCheck, or extraCheck. -/
theorem rational_mean_bound (F : MagnitudeNorm ι) (c : ι → Fin M → QPoint)
    (E n : ℕ) (hM : M<J) (hphase : gridPhaseCheck n J=true)
    (B : ZMod J → ℚ) (shift : ι → ℤ) (D : ℚ)
    (hB : ∀ k, F.complex (fun i => pointValue (rationalSample c E n k i)) ≤ (B k:ℝ))
    (hD : 0 ≤ D) (hmoment : rationalMoment c shift ≤ D^2) :
    value F (coefficientVector c) ≤ (rationalMeanBound c E n B D:ℝ) := by
  have hm : (∑ i, ∑ a : Fin M, ‖coefficientVector c (i,a)‖^2*((a:ℝ)-(shift i:ℝ))^4) ≤ (D:ℝ)^2 := by
    have hr := (Rat.cast_le (K:=ℝ)).mpr hmoment
    simpa only [rationalMoment,Rat.cast_sum,Rat.cast_mul,Rat.cast_pow,Rat.cast_sub,
      Rat.cast_natCast,Rat.cast_intCast,pointEnergy_cast,coefficientVector] using hr
  have h := directed_value_bound F (coefficientVector c) hM shift
    (fun k i => pointValue (rationalSample c E n k i)) (fun k => (B k:ℝ))
    (fun k => (rationalSampleError c E n k:ℝ)) hB (rationalSample_error c E n hphase)
    (by exact_mod_cast hD) hm
  convert h using 1
  simp only [rationalMeanBound,Rat.cast_add,Rat.cast_sum,Rat.cast_div,Rat.cast_mul,
    Rat.cast_pow,Rat.cast_natCast,Rat.cast_ofNat]

def sampleFromRoots (c : ι → Fin M → QPoint) (roots : ZMod J → QPoint)
    (k : ZMod J) (i : ι) : QPoint := ∑ a, pointMul (c i a) (roots ((a:ZMod J)*k))

def sampleErrorFromRoots (c : ι → Fin M → QPoint) (errors : ZMod J → ℚ)
    (k : ZMod J) : ℚ := ∑ i, ∑ a, pointL1 (c i a)*errors ((a:ZMod J)*k)

def meanBoundFromRoots (c : ι → Fin M → QPoint) (errors B : ZMod J → ℚ) (D : ℚ) : ℚ :=
  (∑ k, (B k+sampleErrorFromRoots c errors k))/(J:ℚ)+((44/7:ℚ)/(J:ℚ))^2*D/12

/-- Precomputed rational roots are permitted only with equality to the proved
Taylor roots. Keeping those roots as shared data avoids repeated Taylor
evaluation when checking large collections of sample bounds. -/
theorem rational_mean_bound_from_roots (F : MagnitudeNorm ι) (c : ι → Fin M → QPoint)
    (E n : ℕ) (hM : M<J) (hphase : gridPhaseCheck n J=true)
    (roots : ZMod J → QPoint) (errors B : ZMod J → ℚ) (shift : ι → ℤ) (D : ℚ)
    (hroots : ∀ k, gridRoot E n k=roots k)
    (herrors : ∀ k, gridRootError E n k ≤ errors k)
    (hB : ∀ k, F.complex (fun i => pointValue (sampleFromRoots c roots k i)) ≤ (B k:ℝ))
    (hD : 0 ≤ D) (hmoment : rationalMoment c shift ≤ D^2) :
    value F (coefficientVector c) ≤ (meanBoundFromRoots c errors B D:ℝ) := by
  have hb : ∀ k, F.complex (fun i => pointValue (rationalSample c E n k i)) ≤ (B k:ℝ) := by
    intro k
    simpa only [rationalSample,sampleFromRoots,hroots] using hB k
  have h := rational_mean_bound F c E n hM hphase B shift D hb hD hmoment
  apply h.trans
  apply (Rat.cast_le (K:=ℝ)).mpr
  unfold rationalMeanBound meanBoundFromRoots
  apply add_le_add _ le_rfl
  apply div_le_div_of_nonneg_right _ (Nat.cast_nonneg _)
  apply Finset.sum_le_sum
  intro k _
  apply add_le_add le_rfl
  unfold rationalSampleError sampleErrorFromRoots
  apply Finset.sum_le_sum
  intro i _
  apply Finset.sum_le_sum
  intro a _
  exact mul_le_mul_of_nonneg_left (herrors _) (by unfold pointL1; positivity)

end Erdos513.SurrogateSamples
