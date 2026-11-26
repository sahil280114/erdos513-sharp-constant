/- Box interpolation for the Table S models: one fixed Gaussian-integer raw
row on a rational parameter box, for a generic three-knot column family, a
generic magnitude norm and a generic rational cap. Corner lower bounds of the
genuine margin of the row give, at every real point of the closed box, the
smallest corner bound minus the second-derivative interpolation allowance
(the vertex-row formula of Section 8 with `D = 0`: coordinate errors are summed
before the Euclidean coefficient bound, which is at most the per-coordinate
form of the displayed interpolation estimate).
Original mathematics: Howe--Huffman--Kohlmeyer--Kruer, Hexagon 2611.00583v1,
Sections 8 and 9. Reused Lean foundations: Tejasvi Singh Tomar (Apache-2.0).
Prepared with AI assistance. -/
import Erdos513.SurrogateBox

namespace Erdos513.SurrogateSBox
open Set SurrogateNorms SurrogateCoefficientMean SurrogateParameter SurrogateTensorRemainder
open SurrogateBoxTensor SurrogateBoxLine SurrogateMonomialRows SurrogateSamples
open Certificates.IntervalKernel
open SurrogateBox (Corner corner upperRoot iabs gnorm2 columnErrorQ numErrorQ point)
open scoped BigOperators

variable {ι : Type*} [Fintype ι] {M : ℕ}

/-- Magnitude bound of a raw entry at scale `2^30`: exact for a real entry, an
upper root at scale `2^50` otherwise. -/
def magQ (z : GI) : ℚ :=
  if z.im=0 then (iabs z.re:ℚ)/2^30 else upperRoot ((gnorm2 z:ℚ)/2^60)

/-- Absolute real part of a raw entry at scale `2^30`. -/
def reQ (z : GI) : ℚ := (iabs z.re:ℚ)/2^30

/-- Interpolation error, summed over the coordinates, of the coefficient of
one column at knot `k` for a fixed raw row. -/
def coefErr (cs : ι × Fin M → Column) (lo hi : Fin 3 → ℚ) (row : Fin 3 → ι × Fin M → GI)
    (k : Fin 3) (col : ι × Fin M) : ℚ :=
  ∑ i,columnErrorQ (cs col) lo hi (fun j => magQ (row j col)) (fun _ _ => 0) i k

/-- Interpolation error, summed over the coordinates, of the numerator part of
one column for a fixed raw row. -/
def numErr (cs : ι × Fin M → Column) (lo hi : Fin 3 → ℚ) (row : Fin 3 → ι × Fin M → GI)
    (col : ι × Fin M) : ℚ :=
  ∑ i,numErrorQ (cs col) lo hi (fun j => reQ (row j col)) (fun _ _ => 0) i

/-- The interpolation allowance of the box `[lo,hi]` for one fixed raw row and
the cap `C`. -/
def allowance (cs : ι × Fin M → Column) (C : ℚ) (lo hi : Fin 3 → ℚ)
    (row : Fin 3 → ι × Fin M → GI) : ℚ :=
  (∑ a : ι,∑ n : Fin M,numErr cs lo hi row (a,n))+
    C*∑ k : Fin 3,upperRoot (∑ a : ι,∑ n : Fin M,(coefErr cs lo hi row k (a,n))^2)

noncomputable section

/-- Complex values of a Gaussian-integer raw row at scale `2^30`. -/
def rawV (row : Fin 3 → ι × Fin M → GI) : Fin 3 → ι × Fin M → ℂ :=
  fun k v => pointValue (SurrogateIntegerQuadrature.point 30 (row k v))

/-- Margin of a complex raw row for a generic column family, norm and cap. -/
def marginC (cs : ι × Fin M → Column) (F : MagnitudeNorm ι) (C : ℝ)
    (raw : Fin 3 → ι × Fin M → ℂ) (p : Fin 3 → ℝ) : ℝ :=
  numerator cs (p 0) (p 1) raw-C*∑ k,value F (coefficients cs (p 0) (p 1) (p 2) raw k)

theorem magQ_nonneg (z : GI) : 0≤magQ z := by
  unfold magQ
  split_ifs
  · rw [SurrogateBox.iabs_eq]
    exact div_nonneg (by exact_mod_cast abs_nonneg z.re) (by positivity)
  · exact SurrogateBox.upperRoot_nonneg _

theorem norm_le_magQ (z : GI) :
    ‖pointValue (SurrogateIntegerQuadrature.point 30 z)‖≤((magQ z:ℚ):ℝ) := by
  have hq : ((z.re:ℚ)/2^30)^2+((z.im:ℚ)/2^30)^2≤(magQ z)^2 := by
    unfold magQ
    split_ifs with h
    · have e : ((iabs z.re:ℤ):ℚ)^2=((z.re:ℤ):ℚ)^2 := by
        rw [SurrogateBox.iabs_eq,Int.cast_abs,sq_abs]
      rw [h,div_pow,div_pow,div_pow,e]
      simp
    · have h3 : ((z.re:ℚ)/2^30)^2+((z.im:ℚ)/2^30)^2=((gnorm2 z:ℤ):ℚ)/2^60 := by
        unfold SurrogateBox.gnorm2
        push_cast
        ring
      rw [h3]
      exact SurrogateBox.upperRoot_spec _
  apply SurrogateBox.norm_le_of_sq _ (Rat.cast_nonneg.mpr (magQ_nonneg z))
  change ((((z.re:ℚ)/2^30:ℚ):ℝ))^2+((((z.im:ℚ)/2^30:ℚ):ℝ))^2≤((magQ z:ℚ):ℝ)^2
  exact SurrogateBox.cast_sq_add_le hq

theorem abs_re_le_reQ (z : GI) :
    |(pointValue (SurrogateIntegerQuadrature.point 30 z)).re|≤((reQ z:ℚ):ℝ) := by
  have hq : |((z.re:ℚ)/2^30)|=reQ z := by
    unfold reQ
    rw [SurrogateBox.iabs_eq,Int.cast_abs,abs_div,abs_of_pos (by positivity : (0:ℚ)<2^30)]
  change |((((z.re:ℚ)/2^30:ℚ):ℝ))|≤((reQ z:ℚ):ℝ)
  exact_mod_cast hq.le

/-- A constant family of corner values interpolates to the constant. -/
theorem interp_const {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] (z : E)
    (s : Fin 3 → ℝ) : interp (fun _ : Corner => z) s=z := by
  change (∑ v : Fin 3 → Bool,weight v s • z)=z
  rw [←Finset.sum_smul,sum_weight,one_smul]

/-- Actual numerator of the fixed row at the point of normalized coordinates `s`. -/
def fN (cs : ι × Fin M → Column) (lo hi : Fin 3 → ℚ) (raw : Fin 3 → ι × Fin M → ℂ)
    (s : Fin 3 → ℝ) : ℝ :=
  numerator cs (point lo hi s 0) (point lo hi s 1) raw

/-- Actual coefficient vector at knot `k` of the fixed row. -/
def fC (cs : ι × Fin M → Column) (lo hi : Fin 3 → ℚ) (raw : Fin 3 → ι × Fin M → ℂ)
    (k : Fin 3) (s : Fin 3 → ℝ) : Coefficients ι M :=
  coefficients cs (point lo hi s 0) (point lo hi s 1) (point lo hi s 2) raw k

/-- Tensor interpolants of the corner numerators and coefficient vectors. -/
def IN (cs : ι × Fin M → Column) (lo hi : Fin 3 → ℚ) (raw : Fin 3 → ι × Fin M → ℂ)
    (s : Fin 3 → ℝ) : ℝ :=
  interp (fun v => fN cs lo hi raw (boolPoint v)) s
def IC (cs : ι × Fin M → Column) (lo hi : Fin 3 → ℚ) (raw : Fin 3 → ι × Fin M → ℂ)
    (k : Fin 3) (s : Fin 3 → ℝ) : Coefficients ι M :=
  WithLp.toLp 2 (fun col => interp (fun v => fC cs lo hi raw k (boolPoint v) col) s)

/-- Numerator part of the allowance. -/
def numTotal (cs : ι × Fin M → Column) (lo hi : Fin 3 → ℚ)
    (row : Fin 3 → ι × Fin M → GI) : ℚ :=
  ∑ i,∑ col,numErrorQ (cs col) lo hi (fun j => reQ (row j col)) (fun _ _ => 0) i
/-- Upper root of the squared coefficient errors at knot `k`. -/
def rootK (cs : ι × Fin M → Column) (lo hi : Fin 3 → ℚ) (row : Fin 3 → ι × Fin M → GI)
    (k : Fin 3) : ℚ :=
  upperRoot (∑ col,(coefErr cs lo hi row k col)^2)

theorem allowance_eq (cs : ι × Fin M → Column) (C : ℚ) (lo hi : Fin 3 → ℚ)
    (row : Fin 3 → ι × Fin M → GI) :
    allowance cs C lo hi row=numTotal cs lo hi row+C*∑ k,rootK cs lo hi row k := by
  have h1 : (∑ a : ι,∑ n : Fin M,numErr cs lo hi row (a,n))=numTotal cs lo hi row := by
    rw [←Fintype.sum_prod_type (f:=fun col => numErr cs lo hi row col)]
    exact Finset.sum_comm
  have h2 : ∀ k,(∑ a : ι,∑ n : Fin M,(coefErr cs lo hi row k (a,n))^2)=
      ∑ col,(coefErr cs lo hi row k col)^2 := fun k =>
    (Fintype.sum_prod_type (f:=fun col => (coefErr cs lo hi row k col)^2)).symm
  unfold allowance rootK
  rw [h1]
  simp only [h2]

theorem IN_affine (cs : ι × Fin M → Column) (lo hi : Fin 3 → ℚ)
    (raw : Fin 3 → ι × Fin M → ℂ) : SeparatelyAffine (IN cs lo hi raw) := by
  intro s hs i
  exact interp_separatelyAffine (fun v => fN cs lo hi raw (boolPoint v)) s hs i

theorem IC_affine (cs : ι × Fin M → Column) (lo hi : Fin 3 → ℚ)
    (raw : Fin 3 → ι × Fin M → ℂ) (k : Fin 3) : SeparatelyAffine (IC cs lo hi raw k) := by
  intro s hs i
  apply PiLp.ext
  intro col
  simp only [IC,PiLp.add_apply,PiLp.smul_apply,PiLp.toLp_apply]
  exact interp_separatelyAffine (fun v => fC cs lo hi raw k (boolPoint v) col) s hs i

theorem corner_margin (cs : ι × Fin M → Column) (F : MagnitudeNorm ι) (C : ℝ)
    (lo hi : Fin 3 → ℚ) (raw : Fin 3 → ι × Fin M → ℂ) (v : Corner) :
    coefficientMargin F C (fN cs lo hi raw (boolPoint v))
      (fun k => fC cs lo hi raw k (boolPoint v))=marginC cs F C raw (corner lo hi v) := by
  simp only [fN,fC,SurrogateBox.point_boolPoint]
  rfl

theorem interp_margin_lower (cs : ι × Fin M → Column) (F : MagnitudeNorm ι) {C : ℝ}
    (hC : 0≤C) (lo hi : Fin 3 → ℚ) (raw : Fin 3 → ι × Fin M → ℂ) (L : ℝ)
    (hL : ∀ v,L≤marginC cs F C raw (corner lo hi v)) {s : Fin 3 → ℝ} (hs : unitBox s) :
    L≤coefficientMargin F C (IN cs lo hi raw s) (fun k => IC cs lo hi raw k s) := by
  refine interpolant_margin_lower F (IN cs lo hi raw) (IC cs lo hi raw)
    (IN_affine cs lo hi raw) (IC_affine cs lo hi raw) hC ?_ s hs
  intro x hx
  have hN : IN cs lo hi raw x=fN cs lo hi raw x := interp_corner (fN cs lo hi raw) hx
  have hCx : ∀ k,IC cs lo hi raw k x=fC cs lo hi raw k x := by
    intro k
    apply PiLp.ext
    intro col
    exact interp_corner (fun s => fC cs lo hi raw k s col) hx
  simp only [hN,hCx]
  rw [←boolPoint_decide hx,corner_margin]
  exact hL _

theorem fN_defect_le (cs : ι × Fin M → Column) (lo hi : Fin 3 → ℚ)
    (hbox : ∀ i,0≤lo i ∧ lo i≤hi i) (row : Fin 3 → ι × Fin M → GI) {s : Fin 3 → ℝ}
    (hs : unitBox s) (i : Fin 3) :
    ‖defect (fN cs lo hi (rawV row)) s i‖≤
      ((∑ col,numErrorQ (cs col) lo hi (fun j => reQ (row j col)) (fun _ _ => 0) i:ℚ):ℝ) := by
  have hf : fN cs lo hi (rawV row)=fun s => ∑ col,(if (cs col).known then
      ∑ k,(interp (fun _ : Corner => rawV row k col) s).re*
        factors (cs col) (point lo hi s 0) (point lo hi s 1) k else 0) := by
    funext s
    simp only [interp_const]
    rfl
  rw [hf,defect_sum,Rat.cast_sum,Real.norm_eq_abs]
  refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun col _ => ?_)
  exact SurrogateBox.numerator_column_defect_le (cs col) (fun k _ => rawV row k col) lo hi hbox
    (fun j => reQ (row j col)) (fun _ _ => 0) (fun j _ => abs_re_le_reQ (row j col))
    (fun _ _ _ => by simp) hs i

theorem fC_defect_le (cs : ι × Fin M → Column) (lo hi : Fin 3 → ℚ)
    (hbox : ∀ i,0≤lo i ∧ lo i≤hi i) (row : Fin 3 → ι × Fin M → GI) (k : Fin 3)
    (col : ι × Fin M) {s : Fin 3 → ℝ} (hs : unitBox s) (i : Fin 3) :
    ‖defect (fun s => fC cs lo hi (rawV row) k s col) s i‖≤
      ((columnErrorQ (cs col) lo hi (fun j => magQ (row j col)) (fun _ _ => 0) i k:ℚ):ℝ) := by
  have hf : (fun s : Fin 3 → ℝ => fC cs lo hi (rawV row) k s col)=
      fun s => column (cs col) (point lo hi s 0) (point lo hi s 1) (point lo hi s 2)
        (fun l => interp (fun _ : Corner => rawV row l col) s) k := by
    funext s
    simp only [interp_const]
    rfl
  rw [hf]
  exact SurrogateBox.column_defect_le (cs col) (fun l _ => rawV row l col) lo hi hbox
    (fun j => magQ (row j col)) (fun _ _ => 0) (fun j _ => norm_le_magQ (row j col))
    (fun _ _ _ => by simp) k hs i

theorem numerator_remainder_le (cs : ι × Fin M → Column) (lo hi : Fin 3 → ℚ)
    (hbox : ∀ i,0≤lo i ∧ lo i≤hi i) (row : Fin 3 → ι × Fin M → GI) {s : Fin 3 → ℝ}
    (hs : unitBox s) :
    |IN cs lo hi (rawV row) s-fN cs lo hi (rawV row) s|≤((numTotal cs lo hi row:ℚ):ℝ) := by
  have h := norm_remainder_le (fN cs lo hi (rawV row)) (IN cs lo hi (rawV row))
    (fun i => ((∑ col,numErrorQ (cs col) lo hi (fun j => reQ (row j col))
      (fun _ _ => 0) i:ℚ):ℝ))
    (IN_affine cs lo hi (rawV row)) (fun x hx => interp_corner (fN cs lo hi (rawV row)) hx)
    (fun x hx i => fN_defect_le cs lo hi hbox row hx i) s hs
  rw [Real.norm_eq_abs] at h
  unfold numTotal
  rw [Rat.cast_sum]
  exact h

theorem coefficient_remainder_le (cs : ι × Fin M → Column) (lo hi : Fin 3 → ℚ)
    (hbox : ∀ i,0≤lo i ∧ lo i≤hi i) (row : Fin 3 → ι × Fin M → GI) (k : Fin 3)
    {s : Fin 3 → ℝ} (hs : unitBox s) :
    ‖fC cs lo hi (rawV row) k s-IC cs lo hi (rawV row) k s‖≤((rootK cs lo hi row k:ℚ):ℝ) := by
  have hcol : ∀ col,‖(fC cs lo hi (rawV row) k s-IC cs lo hi (rawV row) k s) col‖≤
      ((coefErr cs lo hi row k col:ℚ):ℝ) := by
    intro col
    have h := norm_remainder_le (fun s => fC cs lo hi (rawV row) k s col)
      (fun s => IC cs lo hi (rawV row) k s col)
      (fun i => ((columnErrorQ (cs col) lo hi (fun j => magQ (row j col))
        (fun _ _ => 0) i k:ℚ):ℝ))
      (fun s hs i => interp_separatelyAffine
        (fun v => fC cs lo hi (rawV row) k (boolPoint v) col) s hs i)
      (fun x hx => interp_corner (fun s => fC cs lo hi (rawV row) k s col) hx)
      (fun x hx i => fC_defect_le cs lo hi hbox row k col hx i) s hs
    rw [PiLp.sub_apply,norm_sub_rev]
    unfold coefErr
    rw [Rat.cast_sum]
    exact h
  have hsum : (∑ col,‖(fC cs lo hi (rawV row) k s-IC cs lo hi (rawV row) k s) col‖^2)≤
      ((∑ col,(coefErr cs lo hi row k col)^2:ℚ):ℝ) := by
    rw [Rat.cast_sum]
    refine Finset.sum_le_sum fun col _ => ?_
    rw [Rat.cast_pow]
    exact pow_le_pow_left₀ (norm_nonneg _) (hcol col) 2
  have hroot := (Rat.cast_le (K:=ℝ)).mpr
    (SurrogateBox.upperRoot_spec (∑ col,(coefErr cs lo hi row k col)^2))
  rw [Rat.cast_pow] at hroot
  rw [EuclideanSpace.norm_eq]
  exact Real.sqrt_le_iff.mpr
    ⟨Rat.cast_nonneg.mpr (SurrogateBox.upperRoot_nonneg _),hsum.trans hroot⟩

theorem final_arith {C L A S N F VI VF : ℝ} (hC : 0≤C) (hI : L≤N-C*VI) (hN : N-F≤A)
    (hV : VF≤VI+S) : L-(A+C*S)≤F-C*VF := by
  have h := mul_le_mul_of_nonneg_left hV hC
  rw [mul_add] at h
  linarith

/-- The margin of the fixed row at normalized coordinates `s`. -/
theorem unit_margin_lower (cs : ι × Fin M → Column) (F : MagnitudeNorm ι) (C : ℚ)
    (hC : 0≤C) (lo hi : Fin 3 → ℚ) (row : Fin 3 → ι × Fin M → GI) (L : ℚ)
    (hbox : ∀ i,0≤lo i ∧ lo i≤hi i)
    (hL : ∀ v,(L:ℝ)≤marginC cs F (C:ℝ) (rawV row) (corner lo hi v)) {s : Fin 3 → ℝ}
    (hs : unitBox s) :
    (L:ℝ)-(allowance cs C lo hi row:ℝ)≤marginC cs F (C:ℝ) (rawV row) (point lo hi s) := by
  have hC' : (0:ℝ)≤(C:ℝ) := Rat.cast_nonneg.mpr hC
  have hI := interp_margin_lower cs F hC' lo hi (rawV row) (L:ℝ) hL hs
  have hN := (abs_le.mp (numerator_remainder_le cs lo hi hbox row hs)).2
  have hV : ∀ k,value F (fC cs lo hi (rawV row) k s)≤
      value F (IC cs lo hi (rawV row) k s)+((rootK cs lo hi row k:ℚ):ℝ) := by
    intro k
    have h := value_sub_le_norm F (fC cs lo hi (rawV row) k s) (IC cs lo hi (rawV row) k s)
    have h' := coefficient_remainder_le cs lo hi hbox row k hs
    linarith
  have hsum := Finset.sum_le_sum (s:=Finset.univ) (fun k _ => hV k)
  rw [Finset.sum_add_distrib] at hsum
  have hA : ((allowance cs C lo hi row:ℚ):ℝ)=((numTotal cs lo hi row:ℚ):ℝ)+
      (C:ℝ)*∑ k,((rootK cs lo hi row k:ℚ):ℝ) := by
    rw [allowance_eq,Rat.cast_add,Rat.cast_mul,Rat.cast_sum]
  have hM : marginC cs F (C:ℝ) (rawV row) (point lo hi s)=
      fN cs lo hi (rawV row) s-(C:ℝ)*∑ k,value F (fC cs lo hi (rawV row) k s) := rfl
  rw [hM,hA]
  exact final_arith hC' hI hN hsum

/-- **Box interpolation theorem for a fixed raw row.** If `L` is a lower bound
of the margins of the row at the eight corners of the rational box `[lo,hi]`
(with `0≤lo≤hi`), then at every real point of the closed box the margin of the
same row is at least `L` minus the interpolation allowance. -/
theorem box_margin_lower (cs : ι × Fin M → Column) (F : MagnitudeNorm ι) (C : ℚ)
    (hC : 0≤C) (lo hi : Fin 3 → ℚ) (row : Fin 3 → ι × Fin M → GI) (L : ℚ)
    (hbox : ∀ i,0≤lo i ∧ lo i≤hi i)
    (hL : ∀ v,(L:ℝ)≤marginC cs F (C:ℝ) (rawV row) (corner lo hi v))
    (p : Fin 3 → ℝ) (hp : ∀ i,(lo i:ℝ)≤p i ∧ p i≤(hi i:ℝ)) :
    (L:ℝ)-(allowance cs C lo hi row:ℝ)≤marginC cs F (C:ℝ) (rawV row) p := by
  have h1 : ∀ i,(lo i:ℝ)≤(hi i:ℝ) := fun i => by exact_mod_cast (hbox i).2
  have hs : unitBox (fun i => (p i-(lo i:ℝ))/((hi i:ℝ)-(lo i:ℝ))) := by
    intro i
    exact ⟨div_nonneg (sub_nonneg.mpr (hp i).1) (sub_nonneg.mpr (h1 i)),
      div_le_one_of_le₀ (by linarith [(hp i).2]) (sub_nonneg.mpr (h1 i))⟩
  have hps : point lo hi (fun i => (p i-(lo i:ℝ))/((hi i:ℝ)-(lo i:ℝ)))=p := by
    funext i
    have hc : ((hi i:ℝ)-(lo i:ℝ))*((p i-(lo i:ℝ))/((hi i:ℝ)-(lo i:ℝ)))=p i-(lo i:ℝ) :=
      mul_div_cancel_of_imp' (fun h => by linarith [(hp i).1,(hp i).2])
    simp only [point,rescale]
    linarith
  have h := unit_margin_lower cs F C hC lo hi row L hbox hL hs
  rw [hps] at h
  exact h

/-- Strict positivity when the allowance is below the corner bound. -/
theorem box_margin_pos (cs : ι × Fin M → Column) (F : MagnitudeNorm ι) (C : ℚ)
    (hC : 0≤C) (lo hi : Fin 3 → ℚ) (row : Fin 3 → ι × Fin M → GI) (L : ℚ)
    (hbox : ∀ i,0≤lo i ∧ lo i≤hi i) (hA : allowance cs C lo hi row<L)
    (hL : ∀ v,(L:ℝ)≤marginC cs F (C:ℝ) (rawV row) (corner lo hi v))
    (p : Fin 3 → ℝ) (hp : ∀ i,(lo i:ℝ)≤p i ∧ p i≤(hi i:ℝ)) :
    0<marginC cs F (C:ℝ) (rawV row) p :=
  lt_of_lt_of_le (sub_pos.mpr ((Rat.cast_lt (K:=ℝ)).mpr hA))
    (box_margin_lower cs F C hC lo hi row L hbox hL p hp)

end
end Erdos513.SurrogateSBox
