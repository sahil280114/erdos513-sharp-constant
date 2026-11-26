/- The box interpolation theorem for Table D: corner lower bounds of the
genuine margins of eight vertex rows (or of one fixed row) give, at every
point of the closed parameter box, a complex raw row (the tensor interpolant
of the eight rows) whose margin is at least the smallest corner bound minus
the mixed interpolation allowance.
Original mathematics: Howe--Huffman--Kohlmeyer--Kruer, Hexagon 2611.00583v1,
Sections 8 (interpolation) and 10 (Table D). Reused Lean foundations:
Tejasvi Singh Tomar (Apache-2.0). Prepared with AI assistance. -/
import Erdos513.SurrogateBoxColumns
import Erdos513.SurrogateBoxBounds
import Erdos513.DropParameters

namespace Erdos513.SurrogateBox
open Set SurrogateNorms SurrogateCoefficientMean SurrogateParameter SurrogateTensorRemainder
open SurrogateBoxTensor SurrogateBoxLine SurrogateDModels SurrogateMonomialRows SurrogateSamples
open scoped BigOperators
noncomputable section

/-- The real corner of the rational box `[lo,hi]` selected by `v`. -/
def corner (lo hi : Fin 3 → ℚ) (v : Corner) : Fin 3 → ℝ := fun i => ((cornerQ lo hi v i:ℚ):ℝ)

/-- The tensor interpolant of the eight raw rows at normalized coordinates `s`. -/
def rawI (rows : Corner → Raw) (s : Fin 3 → ℝ) : Fin 3 → Index → ℂ :=
  fun k col => interp (rawC rows k col) s

/-- Actual numerator of the interpolated row at the point of `s`. -/
def fN (m : Model) (lo hi : Fin 3 → ℚ) (rows : Corner → Raw) (s : Fin 3 → ℝ) : ℝ :=
  numerator (columns m) (point lo hi s 0) (point lo hi s 1) (rawI rows s)

/-- Actual coefficient vector at knot `k` of the interpolated row. -/
def fC (m : Model) (lo hi : Fin 3 → ℚ) (rows : Corner → Raw) (k : Fin 3) (s : Fin 3 → ℝ) :
    Coefficients (Fin 2) 19 :=
  coefficients (columns m) (point lo hi s 0) (point lo hi s 1) (point lo hi s 2)
    (rawI rows s) k

/-- Tensor interpolants of the corner numerators and coefficient vectors. -/
def IN (m : Model) (lo hi : Fin 3 → ℚ) (rows : Corner → Raw) (s : Fin 3 → ℝ) : ℝ :=
  interp (fun v => fN m lo hi rows (boolPoint v)) s
def IC (m : Model) (lo hi : Fin 3 → ℚ) (rows : Corner → Raw) (k : Fin 3) (s : Fin 3 → ℝ) :
    Coefficients (Fin 2) 19 :=
  WithLp.toLp 2 (fun col => interp (fun v => fC m lo hi rows k (boolPoint v) col) s)

/-- Numerator part of the allowance. -/
def numTotal (m : Model) (lo hi : Fin 3 → ℚ) (rows : Corner → Raw) : ℚ :=
  ∑ i,∑ col,numErrorQ (columns m col) lo hi (fun j => Mre rows j col)
    (fun i j => Dre rows i j col) i
/-- Upper root of the squared coefficient errors at knot `k`. -/
def rootK (m : Model) (lo hi : Fin 3 → ℚ) (rows : Corner → Raw) (k : Fin 3) : ℚ :=
  upperRoot (∑ col,(coefficientErrorQ m lo hi rows k col)^2)

theorem allowance_eq (m : Model) (lo hi : Fin 3 → ℚ) (rows : Corner → Raw) :
    allowance m lo hi rows=numTotal m lo hi rows+(85459/50000)*∑ k,rootK m lo hi rows k := by
  have h1 : ∀ g : Fin 2 → Fin 19 → Fin 3 → ℚ,(∑ a,∑ n,∑ i,g a n i)=∑ i,∑ a,∑ n,g a n i := by
    intro g
    calc (∑ a,∑ n,∑ i,g a n i)=∑ a,∑ i,∑ n,g a n i :=
          Finset.sum_congr rfl fun a _ => Finset.sum_comm
      _=∑ i,∑ a,∑ n,g a n i := Finset.sum_comm
  unfold allowance numTotal rootK numeratorErrorQ
  simp only [Fintype.sum_prod_type]
  rw [h1]

theorem IN_affine (m : Model) (lo hi : Fin 3 → ℚ) (rows : Corner → Raw) :
    SeparatelyAffine (IN m lo hi rows) := by
  intro s hs i
  exact interp_separatelyAffine (fun v => fN m lo hi rows (boolPoint v)) s hs i

theorem IC_affine (m : Model) (lo hi : Fin 3 → ℚ) (rows : Corner → Raw) (k : Fin 3) :
    SeparatelyAffine (IC m lo hi rows k) := by
  intro s hs i
  apply PiLp.ext
  intro col
  simp only [IC,PiLp.add_apply,PiLp.smul_apply,PiLp.toLp_apply]
  exact interp_separatelyAffine (fun v => fC m lo hi rows k (boolPoint v) col) s hs i

theorem point_boolPoint (lo hi : Fin 3 → ℚ) (v : Corner) :
    point lo hi (boolPoint v)=corner lo hi v := by
  funext j
  cases h : v j <;> simp [point,boolPoint,corner,cornerQ,rescale,h]

theorem rawI_boolPoint (rows : Corner → Raw) (v : Corner) :
    rawI rows (boolPoint v)=fun k col => pointValue (rawPoints (rows v) k col) := by
  funext k col
  exact interp_boolPoint (rawC rows k col) v

/-- At a corner the interpolated row is the vertex row and the margin is the
genuine Table D margin of that row. -/
theorem corner_margin (m : Model) (lo hi : Fin 3 → ℚ) (rows : Corner → Raw) (v : Corner) :
    coefficientMargin (sampleNorm m) (85459/50000) (fN m lo hi rows (boolPoint v))
      (fun k => fC m lo hi rows k (boolPoint v))=margin m (rows v) (corner lo hi v) := by
  simp only [fN,fC,point_boolPoint,rawI_boolPoint]
  rfl

theorem interp_margin_lower (m : Model) (lo hi : Fin 3 → ℚ) (rows : Corner → Raw) (L : ℚ)
    (hL : ∀ v,(L:ℝ)≤margin m (rows v) (corner lo hi v)) {s : Fin 3 → ℝ} (hs : unitBox s) :
    (L:ℝ)≤coefficientMargin (sampleNorm m) (85459/50000) (IN m lo hi rows s)
      (fun k => IC m lo hi rows k s) := by
  refine interpolant_margin_lower (sampleNorm m) (IN m lo hi rows) (IC m lo hi rows)
    (IN_affine m lo hi rows) (IC_affine m lo hi rows) (by norm_num) ?_ s hs
  intro x hx
  have hN : IN m lo hi rows x=fN m lo hi rows x := interp_corner (fN m lo hi rows) hx
  have hC : ∀ k,IC m lo hi rows k x=fC m lo hi rows k x := by
    intro k
    apply PiLp.ext
    intro col
    exact interp_corner (fun s => fC m lo hi rows k s col) hx
  simp only [hN,hC]
  rw [←boolPoint_decide hx,corner_margin]
  exact hL _

theorem fN_defect_le (m : Model) (lo hi : Fin 3 → ℚ) (rows : Corner → Raw)
    (hbox : ∀ i,0≤lo i ∧ lo i≤hi i) {s : Fin 3 → ℝ} (hs : unitBox s) (i : Fin 3) :
    ‖defect (fN m lo hi rows) s i‖≤
      ((∑ col,numErrorQ (columns m col) lo hi (fun j => Mre rows j col)
        (fun i j => Dre rows i j col) i:ℚ):ℝ) := by
  have hf : fN m lo hi rows=fun s => ∑ col,(if (columns m col).known then
      ∑ k,(interp (rawC rows k col) s).re*
        factors (columns m col) (point lo hi s 0) (point lo hi s 1) k else 0) := by
    funext s
    rfl
  rw [hf,defect_sum,Rat.cast_sum,Real.norm_eq_abs]
  refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun col _ => ?_)
  exact numerator_column_defect_le (columns m col) (fun k => rawC rows k col) lo hi hbox
    (fun j => Mre rows j col) (fun i j => Dre rows i j col)
    (fun j v => rawC_re_le rows j col v) (fun i j v => rawC_re_edge_le rows i j col v) hs i

theorem fC_defect_le (m : Model) (lo hi : Fin 3 → ℚ) (rows : Corner → Raw)
    (hbox : ∀ i,0≤lo i ∧ lo i≤hi i) (k : Fin 3) (col : Index) {s : Fin 3 → ℝ}
    (hs : unitBox s) (i : Fin 3) :
    ‖defect (fun s => fC m lo hi rows k s col) s i‖≤
      ((columnErrorQ (columns m col) lo hi (fun j => Mq rows j col)
        (fun i j => Dq rows i j col) i k:ℚ):ℝ) :=
  column_defect_le (columns m col) (fun l => rawC rows l col) lo hi hbox
    (fun j => Mq rows j col) (fun i j => Dq rows i j col)
    (fun j v => rawC_norm_le rows j col v) (fun i j v => rawC_edge_le rows i j col v) k hs i

theorem numerator_remainder_le (m : Model) (lo hi : Fin 3 → ℚ) (rows : Corner → Raw)
    (hbox : ∀ i,0≤lo i ∧ lo i≤hi i) {s : Fin 3 → ℝ} (hs : unitBox s) :
    |IN m lo hi rows s-fN m lo hi rows s|≤((numTotal m lo hi rows:ℚ):ℝ) := by
  have h := norm_remainder_le (fN m lo hi rows) (IN m lo hi rows)
    (fun i => ((∑ col,numErrorQ (columns m col) lo hi (fun j => Mre rows j col)
      (fun i j => Dre rows i j col) i:ℚ):ℝ))
    (IN_affine m lo hi rows) (fun x hx => interp_corner (fN m lo hi rows) hx)
    (fun x hx i => fN_defect_le m lo hi rows hbox hx i) s hs
  rw [Real.norm_eq_abs] at h
  unfold numTotal
  rw [Rat.cast_sum]
  exact h

theorem coefficient_remainder_le (m : Model) (lo hi : Fin 3 → ℚ) (rows : Corner → Raw)
    (hbox : ∀ i,0≤lo i ∧ lo i≤hi i) (k : Fin 3) {s : Fin 3 → ℝ} (hs : unitBox s) :
    ‖fC m lo hi rows k s-IC m lo hi rows k s‖≤((rootK m lo hi rows k:ℚ):ℝ) := by
  have hcol : ∀ col,‖(fC m lo hi rows k s-IC m lo hi rows k s) col‖≤
      ((coefficientErrorQ m lo hi rows k col:ℚ):ℝ) := by
    intro col
    have h := norm_remainder_le (fun s => fC m lo hi rows k s col)
      (fun s => IC m lo hi rows k s col)
      (fun i => ((columnErrorQ (columns m col) lo hi (fun j => Mq rows j col)
        (fun i j => Dq rows i j col) i k:ℚ):ℝ))
      (fun s hs i => interp_separatelyAffine
        (fun v => fC m lo hi rows k (boolPoint v) col) s hs i)
      (fun x hx => interp_corner (fun s => fC m lo hi rows k s col) hx)
      (fun x hx i => fC_defect_le m lo hi rows hbox k col hx i) s hs
    rw [PiLp.sub_apply,norm_sub_rev]
    unfold coefficientErrorQ
    rw [Rat.cast_sum]
    exact h
  have hsum : (∑ col,‖(fC m lo hi rows k s-IC m lo hi rows k s) col‖^2)≤
      ((∑ col,(coefficientErrorQ m lo hi rows k col)^2:ℚ):ℝ) := by
    rw [Rat.cast_sum]
    refine Finset.sum_le_sum fun col _ => ?_
    rw [Rat.cast_pow]
    exact pow_le_pow_left₀ (norm_nonneg _) (hcol col) 2
  have hroot := (Rat.cast_le (K:=ℝ)).mpr
    (upperRoot_spec (∑ col,(coefficientErrorQ m lo hi rows k col)^2))
  rw [Rat.cast_pow] at hroot
  rw [EuclideanSpace.norm_eq]
  exact Real.sqrt_le_iff.mpr ⟨Rat.cast_nonneg.mpr (upperRoot_nonneg _),hsum.trans hroot⟩

theorem final_arith {L A S N F VI VF : ℝ} (hI : L≤N-(85459/50000)*VI) (hN : N-F≤A)
    (hV : VF≤VI+S) : L-(A+(85459/50000)*S)≤F-(85459/50000)*VF := by
  linarith

/-- The margin of the interpolated row at normalized coordinates `s`. -/
theorem unit_margin_lower (m : Model) (lo hi : Fin 3 → ℚ) (rows : Corner → Raw) (L : ℚ)
    (hbox : ∀ i,0≤lo i ∧ lo i≤hi i)
    (hL : ∀ v,(L:ℝ)≤margin m (rows v) (corner lo hi v)) {s : Fin 3 → ℝ} (hs : unitBox s) :
    (L:ℝ)-(allowance m lo hi rows:ℝ)≤
      DropParameters.complexMargin m (rawI rows s) (point lo hi s) := by
  have hI := interp_margin_lower m lo hi rows L hL hs
  have hN := (abs_le.mp (numerator_remainder_le m lo hi rows hbox hs)).2
  have hV : ∀ k,value (sampleNorm m) (fC m lo hi rows k s)≤
      value (sampleNorm m) (IC m lo hi rows k s)+((rootK m lo hi rows k:ℚ):ℝ) := by
    intro k
    have h := value_sub_le_norm (sampleNorm m) (fC m lo hi rows k s) (IC m lo hi rows k s)
    have h' := coefficient_remainder_le m lo hi rows hbox k hs
    linarith
  have hsum := Finset.sum_le_sum (s:=Finset.univ) (fun k _ => hV k)
  rw [Finset.sum_add_distrib] at hsum
  have hA : ((allowance m lo hi rows:ℚ):ℝ)=((numTotal m lo hi rows:ℚ):ℝ)+
      (85459/50000)*∑ k,((rootK m lo hi rows k:ℚ):ℝ) := by
    rw [allowance_eq,Rat.cast_add,Rat.cast_mul,Rat.cast_sum]
    norm_num
  have hM : DropParameters.complexMargin m (rawI rows s) (point lo hi s)=
      fN m lo hi rows s-(85459/50000)*∑ k,value (sampleNorm m) (fC m lo hi rows k s) := rfl
  rw [hM,hA]
  exact final_arith hI hN hsum

/-- **Box interpolation theorem for Table D.** If `L` is a lower bound of the
genuine margins of the eight vertex rows at the eight corners of the rational
box `[lo,hi]` (with `0≤lo≤hi`), then at every real point `p` of the closed box
some complex raw row (the tensor interpolant of the eight rows at `p`) has
margin at least `L` minus the mixed interpolation allowance. -/
theorem box_margin_lower (m : Model) (lo hi : Fin 3 → ℚ) (rows : Corner → Raw) (L : ℚ)
    (hbox : ∀ i,0≤lo i ∧ lo i≤hi i)
    (hL : ∀ v,(L:ℝ)≤margin m (rows v) (corner lo hi v))
    (p : Fin 3 → ℝ) (hp : ∀ i,(lo i:ℝ)≤p i ∧ p i≤(hi i:ℝ)) :
    ∃ raw : Fin 3 → Index → ℂ,
      (L:ℝ)-(allowance m lo hi rows:ℝ)≤DropParameters.complexMargin m raw p := by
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
  refine ⟨rawI rows (fun i => (p i-(lo i:ℝ))/((hi i:ℝ)-(lo i:ℝ))),?_⟩
  have h := unit_margin_lower m lo hi rows L hbox hL hs
  rw [hps] at h
  exact h

/-- Soundness of the Boolean box check. -/
theorem boxCheck_sound (m : Model) (lo hi : Fin 3 → ℚ) (rows : Corner → Raw)
    (Lv : Corner → ℚ) (h : boxCheck m lo hi rows Lv=true)
    (hL : ∀ v,(Lv v:ℝ)≤margin m (rows v) (corner lo hi v))
    (p : Fin 3 → ℝ) (hp : ∀ i,(lo i:ℝ)≤p i ∧ p i≤(hi i:ℝ)) :
    ∃ raw : Fin 3 → Index → ℂ,0<DropParameters.complexMargin m raw p := by
  simp only [boxCheck,Bool.and_eq_true,decide_eq_true_eq] at h
  obtain ⟨⟨⟨⟨⟨⟨h0,h1⟩,h2⟩,h3⟩,h4⟩,h5⟩,hA⟩ := h
  have hbox : ∀ i : Fin 3,0≤lo i ∧ lo i≤hi i := by
    intro i
    rcases fin3_cases i with rfl | rfl | rfl
    · exact ⟨h0,h1⟩
    · exact ⟨h2,h3⟩
    · exact ⟨h4,h5⟩
  have hmin : ∀ v,minOver Lv (Lv ![false,false,false]) corners≤Lv v :=
    fun v => minOver_le Lv _ (mem_corners v)
  obtain ⟨raw,hraw⟩ := box_margin_lower m lo hi rows
    (minOver Lv (Lv ![false,false,false]) corners) hbox
    (fun v => ((Rat.cast_le (K:=ℝ)).mpr (hmin v)).trans (hL v)) p hp
  refine ⟨raw,lt_of_lt_of_le ?_ hraw⟩
  exact sub_pos.mpr ((Rat.cast_lt (K:=ℝ)).mpr hA)

end
end Erdos513.SurrogateBox
