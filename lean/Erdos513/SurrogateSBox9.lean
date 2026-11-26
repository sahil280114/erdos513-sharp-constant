/- Box interpolation for the ninth Table S model (coincident classes, order
at least four): one fixed Gaussian-integer raw row on a rational box in the
four parameters `(a,b,u,t)`. Corner lower bounds of the genuine margin give,
at every real point of the closed box, the smallest corner bound minus the
interpolation allowance `allowance9`. The one-coordinate estimate of a single
transport factor `a^(p+p'u)·b^(q+q'u)` enters through the proposition
`FactorDefect`, proved in `SurrogateSBox9Factor.lean`.
Original mathematics: Howe--Huffman--Kohlmeyer--Kruer, Hexagon 2611.00583v1,
Sections 8 and 9. Reused Lean foundations: Tejasvi Singh Tomar (Apache-2.0).
Prepared with AI assistance. -/
import Erdos513.SurrogateSBox9Allowance
import Erdos513.SurrogateBoxLine

namespace Erdos513.SurrogateSBox9
open Set SurrogateNorms SurrogateCoefficientMean SurrogateParameter SurrogateTensorRemainder
open SurrogateBoxTensor SurrogateSamples SurrogateS9Model
open Certificates.IntervalKernel
open SurrogateBox (upperRoot)
open SurrogateSBox (magQ reQ rawV)
open scoped BigOperators
noncomputable section

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

theorem fin4_cases : ∀ i : Fin 4,i=0 ∨ i=1 ∨ i=2 ∨ i=3 := by decide

/-- The physical parameter point of normalized box coordinates. -/
def point4 (lo hi : Fin 4 → ℚ) (s : Fin 4 → ℝ) : Fin 4 → ℝ :=
  fun j => rescale (lo j:ℝ) (hi j:ℝ) (s j)

/-- The real corner of the rational box `[lo,hi]` selected by `v`. -/
def corner4 (lo hi : Fin 4 → ℚ) (v : Fin 4 → Bool) : Fin 4 → ℝ :=
  fun i => ((cornerQ4 lo hi v i:ℚ):ℝ)

theorem point4_update_self (lo hi : Fin 4 → ℚ) (s : Fin 4 → ℝ) (i : Fin 4) (x : ℝ) :
    point4 lo hi (Function.update s i x) i=rescale (lo i:ℝ) (hi i:ℝ) x := by
  simp [point4]

theorem point4_update_of_ne (lo hi : Fin 4 → ℚ) (s : Fin 4 → ℝ) {i j : Fin 4} (h : j≠i)
    (x : ℝ) : point4 lo hi (Function.update s i x) j=point4 lo hi s j := by
  simp [point4,Function.update_of_ne h]

theorem point4_boolPoint (lo hi : Fin 4 → ℚ) (v : Fin 4 → Bool) :
    point4 lo hi (boolPoint v)=corner4 lo hi v := by
  funext j
  cases h : v j <;> simp [point4,boolPoint,corner4,cornerQ4,rescale,h]

/-- The one-coordinate interpolation defect in four coordinates. -/
def defect (e : (Fin 4 → ℝ) → E) (s : Fin 4 → ℝ) (i : Fin 4) : E :=
  (1-s i) • e (Function.update s i 0)+s i • e (Function.update s i 1)-e s

theorem defect_sum {κ : Type*} [Fintype κ] (e : κ → (Fin 4 → ℝ) → E) (s : Fin 4 → ℝ)
    (i : Fin 4) : defect (fun s => ∑ j,e j s) s i=∑ j,defect (e j) s i := by
  simp only [defect,Finset.smul_sum,Finset.sum_sub_distrib,Finset.sum_add_distrib]

theorem defect_neg (e : (Fin 4 → ℝ) → E) (s : Fin 4 → ℝ) (i : Fin 4) :
    defect (fun s => -e s) s i=-defect e s i := by
  simp only [defect,smul_neg]
  abel

theorem defect_indep (e : (Fin 4 → ℝ) → E) (s : Fin 4 → ℝ) (i : Fin 4)
    (h : ∀ x,e (Function.update s i x)=e s) : defect e s i=0 := by
  simp only [defect,h]
  rw [←add_smul]
  simp

theorem defect_const (z : E) (s : Fin 4 → ℝ) (i : Fin 4) : defect (fun _ => z) s i=0 :=
  defect_indep (fun _ => z) s i (fun _ => rfl)

theorem defect_mul_ofReal (z : ℂ) (G : (Fin 4 → ℝ) → ℝ) (s : Fin 4 → ℝ) (i : Fin 4) :
    defect (fun s => z*((G s:ℝ):ℂ)) s i=z*((defect G s i:ℝ):ℂ) := by
  simp only [defect,Complex.real_smul,smul_eq_mul]
  push_cast
  ring

theorem defect_mul_real (c : ℝ) (G : (Fin 4 → ℝ) → ℝ) (s : Fin 4 → ℝ) (i : Fin 4) :
    defect (fun s => c*G s) s i=c*defect G s i := by
  simp only [defect,smul_eq_mul]
  ring

theorem defect_mul_const (z : ℂ) (G : (Fin 4 → ℝ) → ℂ) (s : Fin 4 → ℝ) (i : Fin 4) :
    defect (fun s => G s*z) s i=defect G s i*z := by
  simp only [defect,Complex.real_smul]
  ring

/-- A function which along coordinate `i` is a twice differentiable profile of
the physical coordinate has defect at most `w²B/8`. -/
theorem defect_line [CompleteSpace E] (e : (Fin 4 → ℝ) → E) {s : Fin 4 → ℝ}
    (hs : unitBox s) (i : Fin 4) {α β : ℝ} (hαβ : α≤β) (h h' h'' : ℝ → E)
    (he : ∀ x,e (Function.update s i x)=h (rescale α β x))
    (hh : ∀ y ∈ Icc α β,HasDerivAt h (h' y) y)
    (hh' : ∀ y ∈ Icc α β,HasDerivAt h' (h'' y) y)
    (hc : ContinuousOn h'' (Icc α β)) {B : ℝ} (hB : ∀ y ∈ Icc α β,‖h'' y‖≤B) :
    ‖defect e s i‖≤(β-α)^2*B/8 := by
  have h0 : e (Function.update s i 0)=h α := by
    rw [he 0]
    simp [rescale]
  have h1 : e (Function.update s i 1)=h β := by
    rw [he 1]
    simp [rescale]
  have hsi : e s=h (rescale α β (s i)) := by
    have h2 := he (s i)
    rwa [Function.update_eq_self] at h2
  simp only [defect]
  rw [h0,h1,hsi]
  exact norm_interpolate_interval_le hαβ hh hh' hc (hs i) hB

/-- The transport factor with exponents `e` at the point of `s`. -/
def fac (lo hi : Fin 4 → ℚ) (e : Exps) (s : Fin 4 → ℝ) : ℝ :=
  (point4 lo hi s 0)^((e.p:ℝ)+(e.dp:ℝ)*point4 lo hi s 2)*
    (point4 lo hi s 1)^((e.q:ℝ)+(e.dq:ℝ)*point4 lo hi s 2)

/-- The pure one-coordinate interpolation estimate of every transport factor
whose exponents are nonnegative on the box. -/
def FactorDefect (lo hi : Fin 4 → ℚ) : Prop :=
  ∀ e : Exps,0≤eLo e.p e.dp (lo 2) (hi 2) → 0≤eLo e.q e.dq (lo 2) (hi 2) →
    ∀ s : Fin 4 → ℝ,unitBox s → ∀ i : Fin 4,
      |defect (fac lo hi e) s i|≤(((hi i-lo i)^2*d2Q9 lo hi e i/8:ℚ):ℝ)

theorem boxOK_sound {lo hi : Fin 4 → ℚ} (h : boxOK lo hi=true) :
    (0<lo 0 ∧ lo 0≤hi 0 ∧ hi 0≤1) ∧ (0<lo 1 ∧ lo 1≤hi 1 ∧ hi 1≤1) ∧
      (0≤lo 2 ∧ lo 2≤hi 2 ∧ hi 2≤1) ∧ lo 3≤hi 3 := by
  simp only [boxOK,Bool.and_eq_true,decide_eq_true_eq] at h
  obtain ⟨⟨⟨⟨⟨⟨⟨⟨⟨a,b⟩,c⟩,d⟩,e⟩,f⟩,g⟩,h'⟩,i⟩,j⟩ := h
  exact ⟨⟨a,b,c⟩,⟨d,e,f⟩,⟨g,h',i⟩,j⟩

theorem boxOK_le {lo hi : Fin 4 → ℚ} (h : boxOK lo hi=true) (i : Fin 4) : lo i≤hi i := by
  obtain ⟨⟨_,a,_⟩,⟨_,b,_⟩,⟨_,c,_⟩,d⟩ := boxOK_sound h
  rcases fin4_cases i with rfl | rfl | rfl | rfl
  · exact a
  · exact b
  · exact c
  · exact d

/-- Shape of the exponents of the model: nonnegative constants, slopes
`0,8,-8`, and constant at least `8` when the slope is `-8`. -/
def good (e : Exps) : Bool :=
  decide (0≤e.p ∧ 0≤e.q ∧ (e.dp=0 ∨ e.dp=8 ∨ (e.dp=-8 ∧ 8≤e.p)) ∧
    (e.dq=0 ∨ e.dq=8 ∨ (e.dq=-8 ∧ 8≤e.q)))

theorem exps_good : ∀ (v : Index) (k : Fin 3),good ((columns v).exps k)=true := by
  decide +kernel

theorem eLo_nonneg_aux {c d : ℤ} {u0 u1 : ℚ} (hc : 0≤c)
    (hd : d=0 ∨ d=8 ∨ (d=-8 ∧ 8≤c)) (h0 : 0≤u0) (h1 : u1≤1) : 0≤eLo c d u0 u1 := by
  have hc' : (0:ℚ)≤(c:ℚ) := by exact_mod_cast hc
  unfold eLo
  rcases hd with rfl | rfl | ⟨rfl,h8⟩
  · simpa using hc'
  · have h : (0:ℤ)≤8 := by norm_num
    rw [if_pos h]
    push_cast
    nlinarith
  · have h : ¬(0:ℤ)≤-8 := by norm_num
    have h8' : (8:ℚ)≤(c:ℚ) := by exact_mod_cast h8
    rw [if_neg h]
    push_cast
    nlinarith

theorem exps_nonneg {lo hi : Fin 4 → ℚ} (hbox : boxOK lo hi=true) (v : Index) (j : Fin 3) :
    0≤eLo ((columns v).exps j).p ((columns v).exps j).dp (lo 2) (hi 2) ∧
      0≤eLo ((columns v).exps j).q ((columns v).exps j).dq (lo 2) (hi 2) := by
  obtain ⟨_,_,⟨u0,_,u1⟩,_⟩ := boxOK_sound hbox
  have h := exps_good v j
  simp only [good,decide_eq_true_eq] at h
  obtain ⟨hp,hq,hdp,hdq⟩ := h
  exact ⟨eLo_nonneg_aux hp hdp u0 u1,eLo_nonneg_aux hq hdq u0 u1⟩

theorem entry9_bound {z D : ℝ} {w M b : ℚ} (hz0 : 0≤z) (hz : z≤(M:ℝ)) (hD0 : 0≤D)
    (hD : D≤((w^2*b/8:ℚ):ℝ)) : z*D≤((entry9 w M b:ℚ):ℝ) := by
  unfold entry9
  split_ifs with h
  · have hz' : z=0 := le_antisymm (by rw [h,Rat.cast_zero] at hz; exact hz) hz0
    rw [hz',zero_mul,Rat.cast_zero]
  · have h1 : z*D≤(M:ℝ)*((w^2*b/8:ℚ):ℝ) := mul_le_mul hz hD hD0 (hz0.trans hz)
    have h2 : ((w*w*M*b/8:ℚ):ℝ)=(M:ℝ)*((w^2*b/8:ℚ):ℝ) := by
      push_cast
      ring
    rw [h2]
    exact h1

theorem phase_defect9 (lo hi : Fin 4 → ℚ) (h3 : (lo 3:ℝ)≤(hi 3:ℝ)) {s : Fin 4 → ℝ}
    (hs : unitBox s) :
    ‖defect (fun s => SurrogateMonomialRows.phase (point4 lo hi s 3)) s 3‖≤
      ((hi 3:ℝ)-(lo 3:ℝ))^2*(22/7)^2/8 := by
  have hpi : Real.pi≤22/7 := (lt_trans Real.pi_lt_d4 (by norm_num)).le
  refine defect_line (fun s => SurrogateMonomialRows.phase (point4 lo hi s 3)) hs 3 h3
    SurrogateMonomialRows.phase
    (fun y => SurrogateMonomialRows.phase y*(((Real.pi*1:ℝ):ℂ)*Complex.I))
    (fun y => SurrogateMonomialRows.phase y*(((Real.pi*1:ℝ):ℂ)*Complex.I)*
      (((Real.pi*1:ℝ):ℂ)*Complex.I))
    (fun x => by simp only [point4_update_self])
    (fun y _ => SurrogateBoxLine.hasDerivAt_phase y)
    (fun y _ => (SurrogateBoxLine.hasDerivAt_phase y).mul_const _)
    (fun y _ => (((SurrogateBoxLine.hasDerivAt_phase y).mul_const _).mul_const
      _).continuousAt.continuousWithinAt) ?_
  intro y _
  change ‖SurrogateMonomialRows.phase y*(((Real.pi*1:ℝ):ℂ)*Complex.I)*
    (((Real.pi*1:ℝ):ℂ)*Complex.I)‖≤(22/7)^2
  rw [norm_mul,norm_mul,SurrogateBoxLine.norm_phase,SurrogateBoxLine.norm_phaseRate,one_mul]
  calc Real.pi*Real.pi≤(22/7)*(22/7) := mul_le_mul hpi hpi Real.pi_pos.le (by norm_num)
    _=(22/7)^2 := by norm_num

/-- Defect of the actual coefficient of one column at knot `k`. -/
theorem column_defect9 (c : Column) (lo hi : Fin 4 → ℚ) (hF : FactorDefect lo hi)
    (he : ∀ j,0≤eLo (c.exps j).p (c.exps j).dp (lo 2) (hi 2) ∧
      0≤eLo (c.exps j).q (c.exps j).dq (lo 2) (hi 2))
    (h3 : (lo 3:ℝ)≤(hi 3:ℝ)) (raw : Fin 3 → ℂ) (M : Fin 3 → ℚ)
    (hM : ∀ j,‖raw j‖≤(M j:ℝ)) (k : Fin 3) {s : Fin 4 → ℝ} (hs : unitBox s) (i : Fin 4) :
    ‖defect (fun s => column c (point4 lo hi s 0) (point4 lo hi s 1) (point4 lo hi s 2)
      (point4 lo hi s 3) raw k) s i‖≤((colErr9 c lo hi M i k:ℚ):ℝ) := by
  cases hk : c.known
  · have hnk : ¬c.known=true := by simp [hk]
    by_cases hp : k=c.pivot
    · subst hp
      have hf : (fun s : Fin 4 → ℝ => column c (point4 lo hi s 0) (point4 lo hi s 1)
          (point4 lo hi s 2) (point4 lo hi s 3) raw c.pivot)=
          fun s => -(∑ j,if j=c.pivot then (0:ℂ) else
            raw j*((fac lo hi (c.exps j) s:ℝ):ℂ)) := by
        funext s
        simp [column,SurrogateTransport.testColumn,SurrogateTransport.cancelColumn,hk,fac,
          factors]
      have hE : colErr9 c lo hi M i c.pivot=∑ j,(if j=c.pivot then 0 else
          entry9 (hi i-lo i) (M j) (d2Q9 lo hi (c.exps j) i)) := by
        rw [colErr9,if_neg hnk,if_pos rfl]
      rw [hf,defect_neg,defect_sum,norm_neg,hE,Rat.cast_sum]
      refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun j _ => ?_)
      by_cases hj : j=c.pivot
      · simp only [if_pos hj]
        rw [defect_const,norm_zero,Rat.cast_zero]
      · simp only [if_neg hj]
        rw [defect_mul_ofReal,norm_mul,Complex.norm_real,Real.norm_eq_abs]
        exact entry9_bound (norm_nonneg _) (hM j) (abs_nonneg _)
          (hF (c.exps j) (he j).1 (he j).2 s hs i)
    · have hf : (fun s : Fin 4 → ℝ => column c (point4 lo hi s 0) (point4 lo hi s 1)
          (point4 lo hi s 2) (point4 lo hi s 3) raw k)=fun _ => raw k := by
        funext s
        simp [column,SurrogateTransport.testColumn,SurrogateTransport.cancelColumn,hk,hp]
      rw [hf,defect_const,norm_zero,colErr9,if_neg hnk,if_neg hp,Rat.cast_zero]
  · cases hph : c.phase
    · have hnp : ¬c.phase=true := by simp [hph]
      have hf : (fun s : Fin 4 → ℝ => column c (point4 lo hi s 0) (point4 lo hi s 1)
          (point4 lo hi s 2) (point4 lo hi s 3) raw k)=fun _ => raw k := by
        funext s
        simp [column,SurrogateTransport.testColumn,hk,hph]
      rw [hf,defect_const,norm_zero,colErr9,if_pos hk,if_neg hnp,Rat.cast_zero]
    · have hf : (fun s : Fin 4 → ℝ => column c (point4 lo hi s 0) (point4 lo hi s 1)
          (point4 lo hi s 2) (point4 lo hi s 3) raw k)=
          fun s => SurrogateMonomialRows.phase (point4 lo hi s 3)*raw k := by
        funext s
        simp [column,SurrogateTransport.testColumn,hk,hph]
      rw [hf,colErr9,if_pos hk,if_pos hph]
      by_cases hi3 : i=3
      · subst hi3
        rw [if_pos rfl,defect_mul_const,norm_mul,mul_comm]
        refine entry9_bound (norm_nonneg _) (hM k) (norm_nonneg _) ?_
        have hc : (((hi 3-lo 3)^2*((22/7)^2)/8:ℚ):ℝ)=((hi 3:ℝ)-(lo 3:ℝ))^2*(22/7)^2/8 := by
          push_cast
          ring
        rw [hc]
        exact phase_defect9 lo hi h3 hs
      · rw [if_neg hi3,Rat.cast_zero,defect_indep
          (fun s => SurrogateMonomialRows.phase (point4 lo hi s 3)*raw k) s i (fun x => by
            simp only [point4_update_of_ne lo hi s (Ne.symm hi3)]),norm_zero]

/-- Actual numerator and coefficient vectors of the fixed row at the point of `s`. -/
def fN9 (lo hi : Fin 4 → ℚ) (raw : Fin 3 → Index → ℂ) (s : Fin 4 → ℝ) : ℝ :=
  numerator (point4 lo hi s 0) (point4 lo hi s 1) (point4 lo hi s 2) raw
def fC9 (lo hi : Fin 4 → ℚ) (raw : Fin 3 → Index → ℂ) (k : Fin 3) (s : Fin 4 → ℝ) :
    Coefficients (Fin 2) 19 :=
  coefficients (point4 lo hi s 0) (point4 lo hi s 1) (point4 lo hi s 2) (point4 lo hi s 3)
    raw k
/-- Tensor interpolants of the corner numerators and coefficient vectors. -/
def IN9 (lo hi : Fin 4 → ℚ) (raw : Fin 3 → Index → ℂ) (s : Fin 4 → ℝ) : ℝ :=
  interp (fun v => fN9 lo hi raw (boolPoint v)) s
def IC9 (lo hi : Fin 4 → ℚ) (raw : Fin 3 → Index → ℂ) (k : Fin 3) (s : Fin 4 → ℝ) :
    Coefficients (Fin 2) 19 :=
  WithLp.toLp 2 (fun col => interp (fun v => fC9 lo hi raw k (boolPoint v) col) s)

def numTotal9 (lo hi : Fin 4 → ℚ) (row : Raw) : ℚ :=
  ∑ i,∑ col,numErr9 (columns col) lo hi (fun j => reQ (row j col)) i
def rootK9 (lo hi : Fin 4 → ℚ) (row : Raw) (k : Fin 3) : ℚ :=
  upperRoot (∑ col,(coefErr9 lo hi row k col)^2)

theorem allowance9_eq (lo hi : Fin 4 → ℚ) (row : Raw) :
    allowance9 lo hi row=numTotal9 lo hi row+(171/100)*∑ k,rootK9 lo hi row k := by
  have h1 : (∑ a : Fin 2,∑ n : Fin 19,numErrT lo hi row (a,n))=numTotal9 lo hi row := by
    rw [←Fintype.sum_prod_type (f:=fun col => numErrT lo hi row col)]
    exact Finset.sum_comm
  have h2 : ∀ k,(∑ a : Fin 2,∑ n : Fin 19,(coefErr9 lo hi row k (a,n))^2)=
      ∑ col,(coefErr9 lo hi row k col)^2 := fun k =>
    (Fintype.sum_prod_type (f:=fun col => (coefErr9 lo hi row k col)^2)).symm
  unfold allowance9 rootK9
  rw [h1]
  simp only [h2]

theorem IN9_affine (lo hi : Fin 4 → ℚ) (raw : Fin 3 → Index → ℂ) :
    SeparatelyAffine (IN9 lo hi raw) := by
  intro s hs i
  exact interp_separatelyAffine (fun v => fN9 lo hi raw (boolPoint v)) s hs i

theorem IC9_affine (lo hi : Fin 4 → ℚ) (raw : Fin 3 → Index → ℂ) (k : Fin 3) :
    SeparatelyAffine (IC9 lo hi raw k) := by
  intro s hs i
  apply PiLp.ext
  intro col
  simp only [IC9,PiLp.add_apply,PiLp.smul_apply,PiLp.toLp_apply]
  exact interp_separatelyAffine (fun v => fC9 lo hi raw k (boolPoint v) col) s hs i

theorem corner_margin9 (lo hi : Fin 4 → ℚ) (row : Raw) (v : Fin 4 → Bool) :
    coefficientMargin sampleNorm (171/100) (fN9 lo hi (rawV row) (boolPoint v))
      (fun k => fC9 lo hi (rawV row) k (boolPoint v))=margin9 row (corner4 lo hi v) := by
  simp only [fN9,fC9,point4_boolPoint]
  rfl

theorem interp_margin_lower9 (lo hi : Fin 4 → ℚ) (row : Raw) (L : ℝ)
    (hL : ∀ v,L≤margin9 row (corner4 lo hi v)) {s : Fin 4 → ℝ} (hs : unitBox s) :
    L≤coefficientMargin sampleNorm (171/100) (IN9 lo hi (rawV row) s)
      (fun k => IC9 lo hi (rawV row) k s) := by
  refine interpolant_margin_lower sampleNorm (IN9 lo hi (rawV row)) (IC9 lo hi (rawV row))
    (IN9_affine lo hi (rawV row)) (IC9_affine lo hi (rawV row)) (by norm_num) ?_ s hs
  intro x hx
  have hN : IN9 lo hi (rawV row) x=fN9 lo hi (rawV row) x :=
    interp_corner (fN9 lo hi (rawV row)) hx
  have hCx : ∀ k,IC9 lo hi (rawV row) k x=fC9 lo hi (rawV row) k x := by
    intro k
    apply PiLp.ext
    intro col
    exact interp_corner (fun s => fC9 lo hi (rawV row) k s col) hx
  simp only [hN,hCx]
  rw [←boolPoint_decide hx,corner_margin9]
  exact hL _

theorem fN9_defect (lo hi : Fin 4 → ℚ) (hF : FactorDefect lo hi) (hbox : boxOK lo hi=true)
    (row : Raw) {s : Fin 4 → ℝ} (hs : unitBox s) (i : Fin 4) :
    ‖defect (fN9 lo hi (rawV row)) s i‖≤
      ((∑ col,numErr9 (columns col) lo hi (fun j => reQ (row j col)) i:ℚ):ℝ) := by
  have hf : fN9 lo hi (rawV row)=fun s => ∑ col,(if (columns col).known then
      ∑ k,(rawV row k col).re*fac lo hi ((columns col).exps k) s else 0) := by
    funext s
    rfl
  rw [hf,defect_sum,Rat.cast_sum,Real.norm_eq_abs]
  refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun col _ => ?_)
  by_cases hk : (columns col).known=true
  · simp only [if_pos hk]
    rw [numErr9,if_pos hk,Rat.cast_sum,defect_sum]
    refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun k _ => ?_)
    rw [defect_mul_real,abs_mul]
    exact entry9_bound (abs_nonneg _) (SurrogateSBox.abs_re_le_reQ (row k col)) (abs_nonneg _)
      (hF ((columns col).exps k) (exps_nonneg hbox col k).1 (exps_nonneg hbox col k).2 s hs i)
  · simp only [if_neg hk]
    rw [numErr9,if_neg hk,Rat.cast_zero,defect_const,abs_zero]

theorem fC9_defect (lo hi : Fin 4 → ℚ) (hF : FactorDefect lo hi) (hbox : boxOK lo hi=true)
    (row : Raw) (k : Fin 3) (col : Index) {s : Fin 4 → ℝ} (hs : unitBox s) (i : Fin 4) :
    ‖defect (fun s => fC9 lo hi (rawV row) k s col) s i‖≤
      ((colErr9 (columns col) lo hi (fun j => magQ (row j col)) i k:ℚ):ℝ) :=
  column_defect9 (columns col) lo hi hF (fun j => exps_nonneg hbox col j)
    (by exact_mod_cast boxOK_le hbox 3) (fun l => rawV row l col)
    (fun j => magQ (row j col)) (fun j => SurrogateSBox.norm_le_magQ (row j col)) k hs i

theorem numerator_remainder9 (lo hi : Fin 4 → ℚ) (hF : FactorDefect lo hi)
    (hbox : boxOK lo hi=true) (row : Raw) {s : Fin 4 → ℝ} (hs : unitBox s) :
    |IN9 lo hi (rawV row) s-fN9 lo hi (rawV row) s|≤((numTotal9 lo hi row:ℚ):ℝ) := by
  have h := norm_remainder_le (fN9 lo hi (rawV row)) (IN9 lo hi (rawV row))
    (fun i => ((∑ col,numErr9 (columns col) lo hi (fun j => reQ (row j col)) i:ℚ):ℝ))
    (IN9_affine lo hi (rawV row)) (fun x hx => interp_corner (fN9 lo hi (rawV row)) hx)
    (fun x hx i => fN9_defect lo hi hF hbox row hx i) s hs
  rw [Real.norm_eq_abs] at h
  unfold numTotal9
  rw [Rat.cast_sum]
  exact h

theorem coefficient_remainder9 (lo hi : Fin 4 → ℚ) (hF : FactorDefect lo hi)
    (hbox : boxOK lo hi=true) (row : Raw) (k : Fin 3) {s : Fin 4 → ℝ} (hs : unitBox s) :
    ‖fC9 lo hi (rawV row) k s-IC9 lo hi (rawV row) k s‖≤((rootK9 lo hi row k:ℚ):ℝ) := by
  have hcol : ∀ col,‖(fC9 lo hi (rawV row) k s-IC9 lo hi (rawV row) k s) col‖≤
      ((coefErr9 lo hi row k col:ℚ):ℝ) := by
    intro col
    have h := norm_remainder_le (fun s => fC9 lo hi (rawV row) k s col)
      (fun s => IC9 lo hi (rawV row) k s col)
      (fun i => ((colErr9 (columns col) lo hi (fun j => magQ (row j col)) i k:ℚ):ℝ))
      (fun s hs i => interp_separatelyAffine
        (fun v => fC9 lo hi (rawV row) k (boolPoint v) col) s hs i)
      (fun x hx => interp_corner (fun s => fC9 lo hi (rawV row) k s col) hx)
      (fun x hx i => fC9_defect lo hi hF hbox row k col hx i) s hs
    rw [PiLp.sub_apply,norm_sub_rev]
    unfold coefErr9
    rw [Rat.cast_sum]
    exact h
  have hsum : (∑ col,‖(fC9 lo hi (rawV row) k s-IC9 lo hi (rawV row) k s) col‖^2)≤
      ((∑ col,(coefErr9 lo hi row k col)^2:ℚ):ℝ) := by
    rw [Rat.cast_sum]
    refine Finset.sum_le_sum fun col _ => ?_
    rw [Rat.cast_pow]
    exact pow_le_pow_left₀ (norm_nonneg _) (hcol col) 2
  have hroot := (Rat.cast_le (K:=ℝ)).mpr
    (SurrogateBox.upperRoot_spec (∑ col,(coefErr9 lo hi row k col)^2))
  rw [Rat.cast_pow] at hroot
  rw [EuclideanSpace.norm_eq]
  exact Real.sqrt_le_iff.mpr
    ⟨Rat.cast_nonneg.mpr (SurrogateBox.upperRoot_nonneg _),hsum.trans hroot⟩

/-- The margin of the fixed row at normalized coordinates `s`. -/
theorem unit_margin_lower9 (lo hi : Fin 4 → ℚ) (row : Raw) (L : ℚ)
    (hbox : boxOK lo hi=true) (hF : FactorDefect lo hi)
    (hL : ∀ v,(L:ℝ)≤margin9 row (corner4 lo hi v)) {s : Fin 4 → ℝ} (hs : unitBox s) :
    (L:ℝ)-(allowance9 lo hi row:ℝ)≤margin9 row (point4 lo hi s) := by
  have hI := interp_margin_lower9 lo hi row (L:ℝ) hL hs
  have hN := (abs_le.mp (numerator_remainder9 lo hi hF hbox row hs)).2
  have hV : ∀ k,value sampleNorm (fC9 lo hi (rawV row) k s)≤
      value sampleNorm (IC9 lo hi (rawV row) k s)+((rootK9 lo hi row k:ℚ):ℝ) := by
    intro k
    have h := value_sub_le_norm sampleNorm (fC9 lo hi (rawV row) k s)
      (IC9 lo hi (rawV row) k s)
    have h' := coefficient_remainder9 lo hi hF hbox row k hs
    linarith
  have hsum := Finset.sum_le_sum (s:=Finset.univ) (fun k _ => hV k)
  rw [Finset.sum_add_distrib] at hsum
  have hA : ((allowance9 lo hi row:ℚ):ℝ)=((numTotal9 lo hi row:ℚ):ℝ)+
      (171/100)*∑ k,((rootK9 lo hi row k:ℚ):ℝ) := by
    rw [allowance9_eq,Rat.cast_add,Rat.cast_mul,Rat.cast_sum]
    norm_num
  have hM : margin9 row (point4 lo hi s)=fN9 lo hi (rawV row) s-
      (171/100)*∑ k,value sampleNorm (fC9 lo hi (rawV row) k s) := rfl
  rw [hM,hA]
  exact SurrogateSBox.final_arith (by norm_num) hI hN hsum

/-- **Box interpolation theorem for the ninth model.** If `L` is a lower bound
of the margins of the row at the sixteen corners of the rational box `[lo,hi]`
(with `boxOK`), then at every real point of the closed box the margin of the
same row is at least `L` minus the interpolation allowance. -/
theorem box_margin_lower9 (lo hi : Fin 4 → ℚ) (row : Raw) (L : ℚ) (hbox : boxOK lo hi=true)
    (hF : FactorDefect lo hi) (hL : ∀ v,(L:ℝ)≤margin9 row (corner4 lo hi v))
    (p : Fin 4 → ℝ) (hp : ∀ i,(lo i:ℝ)≤p i ∧ p i≤(hi i:ℝ)) :
    (L:ℝ)-(allowance9 lo hi row:ℝ)≤margin9 row p := by
  have h1 : ∀ i,(lo i:ℝ)≤(hi i:ℝ) := fun i => by exact_mod_cast boxOK_le hbox i
  have hs : unitBox (fun i => (p i-(lo i:ℝ))/((hi i:ℝ)-(lo i:ℝ))) := by
    intro i
    exact ⟨div_nonneg (sub_nonneg.mpr (hp i).1) (sub_nonneg.mpr (h1 i)),
      div_le_one_of_le₀ (by linarith [(hp i).2]) (sub_nonneg.mpr (h1 i))⟩
  have hps : point4 lo hi (fun i => (p i-(lo i:ℝ))/((hi i:ℝ)-(lo i:ℝ)))=p := by
    funext i
    have hc : ((hi i:ℝ)-(lo i:ℝ))*((p i-(lo i:ℝ))/((hi i:ℝ)-(lo i:ℝ)))=p i-(lo i:ℝ) :=
      mul_div_cancel_of_imp' (fun h => by linarith [(hp i).1,(hp i).2])
    simp only [point4,rescale]
    linarith
  have h := unit_margin_lower9 lo hi row L hbox hF hL hs
  rw [hps] at h
  exact h

end
end Erdos513.SurrogateSBox9
