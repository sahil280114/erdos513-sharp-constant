/- Interval transport for the ninth Table S model at a rational corner. Every
exponent is `p+dp·u` with `p ≥ 0` and `dp ∈ {0,8,-8}`, so each transport factor
is a rational multiple of `a^(±8u)` and `b^(±8u)`; rational enclosures of these
four powers give rational enclosures of all factors. The transported pivot
coefficient is computed with the lower endpoints, the enclosure widths enter the
rounding error, and the numerator uses the endpoint chosen by the sign of the
raw real part (paper Section 8, tex 439-440; audit `transport`).
Original mathematics: Will Howe, Grant Huffman, Jensen Kohlmeyer, Liam Kruer,
Hexagon 2611.00583v1. Reused Lean foundations: Tejasvi Singh Tomar (Apache-2.0).
Prepared with AI assistance. -/
import Erdos513.SurrogateS9ModelChecks
import Erdos513.SurrogateS9Powers

namespace Erdos513.SurrogateS9Transport
open Complex SurrogateNorms SurrogateSamples SurrogateCoefficientMean
open SurrogateS9Model SurrogateS9Powers
open SurrogateTransport (testColumn cancelColumn)
open SurrogateMonomialRows (phase pointScale pointValue_scale pointValue_neg pointValue_sub)
open scoped BigOperators

/-- Rational enclosures `[lo,hi]` of `x^(8u)` and `[ilo,ihi]` of `x^(-8u)`. -/
structure Encl where
  lo : ℚ
  hi : ℚ
  ilo : ℚ
  ihi : ℚ

def Encl.check (x u : ℚ) (E : Encl) : Bool :=
  powerCheck x (8*u) E.lo E.hi && powerCheck x (-(8*u)) E.ilo E.ihi

/-- The enclosure of `x^(d·u)` for `d ∈ {0,8,-8}`. -/
def Encl.sel (E : Encl) (d : ℤ) : ℚ × ℚ :=
  if d=0 then (1,1) else if d=8 then (E.lo,E.hi) else (E.ilo,E.ihi)

theorem Encl.sel_zero (E : Encl) : E.sel 0=(1,1) := by
  unfold Encl.sel; rw [if_pos rfl]
theorem Encl.sel_pos (E : Encl) : E.sel 8=(E.lo,E.hi) := by
  unfold Encl.sel; rw [if_neg (by decide),if_pos rfl]
theorem Encl.sel_neg (E : Encl) : E.sel (-8)=(E.ilo,E.ihi) := by
  unfold Encl.sel; rw [if_neg (by decide),if_neg (by decide)]

theorem Encl.sel_sound {x u : ℚ} (hx : 0<x) {E : Encl} (h : E.check x u=true) {d : ℤ}
    (hd : d=0 ∨ d=8 ∨ d=-8) :
    (0:ℝ)≤((E.sel d).1:ℝ) ∧ ((E.sel d).1:ℝ)≤(x:ℝ)^((d:ℝ)*(u:ℝ)) ∧
      (x:ℝ)^((d:ℝ)*(u:ℝ))≤((E.sel d).2:ℝ) := by
  simp only [Encl.check,Bool.and_eq_true] at h
  have h1 := powerCheck_sound hx h.1
  have h2 := powerCheck_sound hx h.2
  have n1 : (0:ℝ)≤(E.lo:ℝ) := by exact_mod_cast powerCheck_nonneg h.1
  have n2 : (0:ℝ)≤(E.ilo:ℝ) := by exact_mod_cast powerCheck_nonneg h.2
  rcases hd with rfl|rfl|rfl
  · rw [Encl.sel_zero]
    simp
  · rw [Encl.sel_pos]
    have he : ((8:ℤ):ℝ)*(u:ℝ)=((8*u:ℚ):ℝ) := by push_cast; ring
    rw [he]
    exact ⟨n1,h1⟩
  · rw [Encl.sel_neg]
    have he : ((-8:ℤ):ℝ)*(u:ℝ)=((-(8*u):ℚ):ℝ) := by push_cast; ring
    rw [he]
    exact ⟨n2,h2⟩

/-- Enclosure of `x^(p+d·u)` for `p ≥ 0`, `d ∈ {0,8,-8}`. -/
def baseEncl (x : ℚ) (E : Encl) (p d : ℤ) : ℚ × ℚ :=
  (x^p.toNat*(E.sel d).1,x^p.toNat*(E.sel d).2)

theorem baseEncl_sound {x u : ℚ} (hx : 0<x) {E : Encl} (h : E.check x u=true) {p d : ℤ}
    (hp : 0≤p) (hd : d=0 ∨ d=8 ∨ d=-8) :
    (0:ℝ)≤((baseEncl x E p d).1:ℝ) ∧
      ((baseEncl x E p d).1:ℝ)≤(x:ℝ)^((p:ℝ)+(d:ℝ)*(u:ℝ)) ∧
      (x:ℝ)^((p:ℝ)+(d:ℝ)*(u:ℝ))≤((baseEncl x E p d).2:ℝ) := by
  have hx' : (0:ℝ)<x := by exact_mod_cast hx
  obtain ⟨h0,h1,h2⟩ := Encl.sel_sound hx h hd
  have hpow : (x:ℝ)^(p:ℝ)=(x:ℝ)^p.toNat := by
    obtain ⟨n,rfl⟩ := Int.eq_ofNat_of_zero_le hp
    rw [Int.toNat_natCast,Int.cast_natCast,Real.rpow_natCast]
  have hn : (0:ℝ)≤(x:ℝ)^p.toNat := by positivity
  simp only [baseEncl,Rat.cast_mul,Rat.cast_pow]
  rw [Real.rpow_add hx',hpow]
  exact ⟨mul_nonneg hn h0,mul_le_mul_of_nonneg_left h1 hn,mul_le_mul_of_nonneg_left h2 hn⟩

/-- Enclosure of the factor `a^(p+dp·u)·b^(q+dq·u)`. -/
def factorEncl (a b : ℚ) (A B : Encl) (e : Exps) : ℚ × ℚ :=
  ((baseEncl a A e.p e.dp).1*(baseEncl b B e.q e.dq).1,
    (baseEncl a A e.p e.dp).2*(baseEncl b B e.q e.dq).2)

theorem factorEncl_sound {a b u : ℚ} (ha : 0<a) (hb : 0<b) {A B : Encl}
    (hA : A.check a u=true) (hB : B.check b u=true) (c : Column) (k : Fin 3)
    (hs : Checks.shapeOk (c.exps k)=true) :
    ((factorEncl a b A B (c.exps k)).1:ℝ)≤factors c a b u k ∧
      factors c a b u k≤((factorEncl a b A B (c.exps k)).2:ℝ) := by
  simp only [Checks.shapeOk,decide_eq_true_eq] at hs
  obtain ⟨hp,hq,hdp,hdq⟩ := hs
  obtain ⟨a0,a1,a2⟩ := baseEncl_sound (u:=u) ha hA hp hdp
  obtain ⟨b0,b1,b2⟩ := baseEncl_sound (u:=u) hb hB hq hdq
  simp only [factorEncl,Rat.cast_mul]
  exact ⟨mul_le_mul a1 b1 b0 (a0.trans a1),
    mul_le_mul a2 b2 (b0.trans b1) (a0.trans (a1.trans a2))⟩

/-- The transported column with rational surrogate factors `g`. -/
def rationalColumn (c : Column) (g : Fin 3 → ℚ) (ph : QPoint) (raw : Fin 3 → QPoint)
    (k : Fin 3) : QPoint :=
  if c.known then pointMul (if c.phase then ph else (1,0)) (raw k)
  else if k=c.pivot then -(∑ l,if l=c.pivot then (0,0) else pointScale (g l) (raw l))
  else raw k

theorem rationalColumn_value (c : Column) (g : Fin 3 → ℚ) (ph : QPoint)
    (raw : Fin 3 → QPoint) (k : Fin 3) :
    pointValue (rationalColumn c g ph raw k)=
      testColumn (fun l => (g l:ℝ)) c.pivot c.known
        (if c.phase then pointValue ph else 1) (fun l => pointValue (raw l)) k := by
  cases hk : c.known
  · simp only [rationalColumn,testColumn,hk,Bool.false_eq_true,ite_false,cancelColumn]
    by_cases hp : k=c.pivot
    · simp only [hp,ite_true,pointValue_neg,pointValue_sum]
      congr 1
      apply Finset.sum_congr rfl
      intro l _
      by_cases hl : l=c.pivot
      · simp [hl,pointValue,Complex.ext_iff]
      · simp only [hl,ite_false,pointValue_scale]
        push_cast
        ring
    · simp only [hp,ite_false]
  · cases hp : c.phase <;>
      simp only [rationalColumn,testColumn,hk,hp,Bool.true_eq,Bool.false_eq_true,
        ite_true,ite_false,pointValue_mul] <;>
      simp [pointValue,Complex.ext_iff,Complex.mul_re,Complex.mul_im]

/-- Changing the factors and the phase of a test column. -/
theorem testColumn_error (g g' : Fin 3 → ℝ) (pivot : Fin 3) (known : Bool) (z z' : ℂ)
    (raw : Fin 3 → ℂ) (k : Fin 3) :
    ‖testColumn g pivot known z raw k-testColumn g' pivot known z' raw k‖≤
      if known then ‖raw k‖*‖z-z'‖
      else if k=pivot then ∑ l,if l=pivot then 0 else ‖raw l‖*|g l-g' l| else 0 := by
  cases known
  · simp only [testColumn,Bool.false_eq_true,ite_false,cancelColumn]
    by_cases hp : k=pivot
    · simp only [hp,ite_true]
      rw [neg_sub_neg,←Finset.sum_sub_distrib]
      refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun l _ => ?_)
      by_cases hl : l=pivot
      · simp [hl]
      · simp only [hl,ite_false]
        rw [←mul_sub,norm_mul,←Complex.ofReal_sub,Complex.norm_real,Real.norm_eq_abs,
          abs_sub_comm]
    · simp [hp]
  · simp only [testColumn,ite_true]
    rw [←sub_mul,norm_mul,mul_comm]

/-- Error of replacing the factors by the lower endpoints `lo` of their
enclosures `[lo,hi]` and the phase by a point within `e`. -/
def transportError (c : Column) (lo hi : Fin 3 → ℚ) (e : ℚ) (raw : Fin 3 → QPoint)
    (k : Fin 3) : ℚ :=
  if c.known then (if c.phase then pointL1 (raw k)*e else 0)
  else if k=c.pivot then ∑ l,if l=c.pivot then 0 else pointL1 (raw l)*(hi l-lo l)
  else 0

def columnError (c : Column) (lo hi : Fin 3 → ℚ) (ph : QPoint) (e : ℚ)
    (raw : Fin 3 → QPoint) (k : Fin 3) (rounded : QPoint) : ℚ :=
  transportError c lo hi e raw k+pointL1 (rationalColumn c lo ph raw k-rounded)

theorem column_transport_error (c : Column) (a b u t : ℝ) (lo hi : Fin 3 → ℚ) (ph : QPoint)
    (e : ℚ) (raw : Fin 3 → QPoint) (k : Fin 3)
    (hg : ∀ l,(lo l:ℝ)≤factors c a b u l ∧ factors c a b u l≤(hi l:ℝ))
    (he : ‖phase t-pointValue ph‖≤(e:ℝ)) :
    ‖column c a b u t (fun l => pointValue (raw l)) k-
      pointValue (rationalColumn c lo ph raw k)‖≤(transportError c lo hi e raw k:ℝ) := by
  have hl1 (z : QPoint) : (0:ℝ)≤(pointL1 z:ℝ) := (norm_nonneg _).trans (pointValue_norm_le z)
  rw [rationalColumn_value]
  refine (testColumn_error (factors c a b u) (fun l => (lo l:ℝ)) c.pivot c.known
    (if c.phase then phase t else 1) (if c.phase then pointValue ph else 1)
    (fun l => pointValue (raw l)) k).trans ?_
  unfold transportError
  cases hk : c.known
  · simp only [Bool.false_eq_true,ite_false]
    by_cases hp : k=c.pivot
    · simp only [hp,ite_true,Rat.cast_sum]
      apply Finset.sum_le_sum
      intro l _
      by_cases hl : l=c.pivot
      · simp [hl]
      · simp only [hl,ite_false,Rat.cast_mul,Rat.cast_sub]
        refine mul_le_mul (pointValue_norm_le (raw l)) ?_ (abs_nonneg _) (hl1 _)
        rw [abs_of_nonneg (sub_nonneg.mpr (hg l).1)]
        linarith [(hg l).2]
    · simp [hp]
  · simp only [ite_true]
    cases hp : c.phase
    · simp
    · simp only [ite_true,Rat.cast_mul]
      exact mul_le_mul (pointValue_norm_le (raw k)) he (norm_nonneg _) (hl1 _)

theorem column_rounding_error (c : Column) (a b u t : ℝ) (lo hi : Fin 3 → ℚ) (ph : QPoint)
    (e : ℚ) (raw : Fin 3 → QPoint) (k : Fin 3) (rounded : QPoint)
    (hg : ∀ l,(lo l:ℝ)≤factors c a b u l ∧ factors c a b u l≤(hi l:ℝ))
    (he : ‖phase t-pointValue ph‖≤(e:ℝ)) :
    ‖column c a b u t (fun l => pointValue (raw l)) k-pointValue rounded‖≤
      (columnError c lo hi ph e raw k rounded:ℝ) := by
  have h1 := column_transport_error c a b u t lo hi ph e raw k hg he
  have h2 : ‖pointValue (rationalColumn c lo ph raw k)-pointValue rounded‖≤
      (pointL1 (rationalColumn c lo ph raw k-rounded):ℝ) := by
    rw [←pointValue_sub]
    exact pointValue_norm_le _
  unfold columnError
  rw [Rat.cast_add]
  exact (norm_sub_le_norm_sub_add_norm_sub _ _ _).trans (add_le_add h1 h2)

/-- Total transport and rounding error of knot `k`, for factor enclosures `enc`. -/
def error (enc : Index → Fin 3 → ℚ × ℚ) (ph : QPoint) (e : ℚ)
    (raw : Fin 3 → Index → QPoint) (rounded : Fin 2 → Fin 19 → QPoint) (k : Fin 3) : ℚ :=
  ∑ v,columnError (columns v) (fun l => (enc v l).1) (fun l => (enc v l).2) ph e
    (fun l => raw l v) k (rounded v.1 v.2)

/-- Enclosures, phase and rounding errors bound the genuine coefficient mean. -/
theorem value_le_rounded (a b u t : ℝ) (enc : Index → Fin 3 → ℚ × ℚ) (ph : QPoint) (e : ℚ)
    (raw : Fin 3 → Index → QPoint) (rounded : Fin 2 → Fin 19 → QPoint) (k : Fin 3)
    (hg : ∀ v l,((enc v l).1:ℝ)≤factors (columns v) a b u l ∧
      factors (columns v) a b u l≤((enc v l).2:ℝ))
    (he : ‖phase t-pointValue ph‖≤(e:ℝ)) :
    value sampleNorm (coefficients a b u t (fun l v => pointValue (raw l v)) k)≤
      value sampleNorm (coefficientVector rounded)+(error enc ph e raw rounded k:ℝ) := by
  have h := value_sub_le_norm sampleNorm
    (coefficients a b u t (fun l v => pointValue (raw l v)) k) (coefficientVector rounded)
  have hn := SurrogateMonomialCorners.coefficient_norm_le_l1
    (coefficients a b u t (fun l v => pointValue (raw l v)) k-coefficientVector rounded)
  have he' : ‖coefficients a b u t (fun l v => pointValue (raw l v)) k-
      coefficientVector rounded‖≤(error enc ph e raw rounded k:ℝ) := by
    apply hn.trans
    simp only [error,Rat.cast_sum]
    apply Finset.sum_le_sum
    intro v _
    exact column_rounding_error (columns v) a b u t _ _ ph e (fun l => raw l v) k
      (rounded v.1 v.2) (hg v) he
  linarith

/-- Rational lower bound of the numerator from the factor enclosures. -/
def numeratorLo (enc : Index → Fin 3 → ℚ × ℚ) (raw : Fin 3 → Index → QPoint) : ℚ :=
  ∑ v,if (columns v).known then
    ∑ k,(if 0≤(raw k v).1 then (raw k v).1*(enc v k).1 else (raw k v).1*(enc v k).2)
  else 0

theorem numeratorLo_le (a b u : ℝ) (enc : Index → Fin 3 → ℚ × ℚ)
    (raw : Fin 3 → Index → QPoint)
    (hg : ∀ v l,((enc v l).1:ℝ)≤factors (columns v) a b u l ∧
      factors (columns v) a b u l≤((enc v l).2:ℝ)) :
    (numeratorLo enc raw:ℝ)≤numerator a b u (fun k v => pointValue (raw k v)) := by
  simp only [numeratorLo,numerator,SurrogateTransport.numerator,Rat.cast_sum]
  apply Finset.sum_le_sum
  intro v _
  by_cases hk : (columns v).known=true
  · simp only [hk,ite_true,Rat.cast_sum]
    apply Finset.sum_le_sum
    intro k _
    have hre : (pointValue (raw k v)).re=((raw k v).1:ℝ) := rfl
    rw [hre]
    by_cases hr : 0≤(raw k v).1
    · simp only [hr,ite_true,Rat.cast_mul]
      exact mul_le_mul_of_nonneg_left (hg v k).1 (by exact_mod_cast hr)
    · simp only [hr,ite_false,Rat.cast_mul]
      exact mul_le_mul_of_nonpos_left (hg v k).2 (by exact_mod_cast (not_le.mp hr).le)
  · simp [hk]

end Erdos513.SurrogateS9Transport
