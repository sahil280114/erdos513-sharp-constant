/- Complete interval/corner/interpolation checker for a Table K comparison box.
Howe--Huffman--Kohlmeyer--Kruer, Hexagon 2611.00583v1.
Prepared with AI assistance. -/
import Erdos513.Certificates.ArithmeticKBounds

namespace Erdos513.Certificates.ArithmeticKChecker
open EndpointInterval ArithmeticKCoefficients ArithmeticPairCoefficients ArithmeticKBounds
open ArithmeticPairInterpolationCore ArithmeticPairTensor RationalBoxCover
open ArithmeticRows ArithmeticSectorSupport ArithmeticWindowIntervals SurrogateParameter
open scoped BigOperators

def castPoint (v : Fin 4 → ℚ) : Fin 4 → ℝ := fun i => (v i:ℝ)
def termBox (E : ℕ) (z : Boxes) (side : Bool) (n : ℕ) (v : Fin 4 → ℚ) : ComplexBox :=
  if side then factorBox E z side n (v 2) (v 0) (v 3)
  else factorBox E z side n (v 0) (v 2) (v 1)
def knownBox (E : ℕ) (z : Boxes) (v : Fin 4 → ℚ) : ComplexBox :=
  (z.base.add (scaled E (v 0) z.x)).add (scaled E (v 2) z.y)
def penaltyCheck (E : ℕ) (z : ComplexBox) (n : ℕ) (q : ℤ) : Bool :=
  if n=1 then decide (-z.re.lo≤q) else if n≤6 then
    ComplexCornerBound.check E z.conj.neg (innerQ ArithmeticPair.window n)
      (leftQ ArithmeticPair.window n) (rightQ ArithmeticPair.window n) q
  else normCheck E z q
def upperSum (q : Bool → Fin 7 → ℤ) : ℤ := ∑ i : Fin 7,(q false i+q true i)
def tailQ : ℚ := 2*ArithmeticPair.radius^15/(1-ArithmeticPair.radius^6)
def epsilon : ℚ := 1/1000000000
def threshold (E : ℕ) (r : Roots) (b : Box 4) : ℚ := capQ+tailQ+errorQ E r b+epsilon
def cornerEvaluate (E : ℕ) (z : Boxes) (r : Roots) (b : Box 4)
    (v : Fin 4 → ℚ) (q : Bool → Fin 7 → ℤ) : Interval :=
  (((knownBox E z v).re.sub ⟨upperSum q,upperSum q⟩).sub (Interval.rational E (threshold E r b)))
def cornerCheck (E : ℕ) (z : Boxes) (r : Roots) (b : Box 4)
    (v : Fin 4 → ℚ) (q : Bool → Fin 7 → ℤ) : Bool :=
  decide (∀ side : Bool,∀ i : Fin 7,penaltyCheck E (termBox E z side (i.val+1) v) (i.val+1) (q side i)=true) &&
    decide (0≤(cornerEvaluate E z r b v q).lo)
def vertex (b : Box 4) (v : Fin 4 → Bool) : Fin 4 → ℚ :=
  fun i => if v i then b.upper i else b.lower i
def check (E : ℕ) (z : Boxes) (r : Roots) (b : Box 4)
    (q : (Fin 4 → Bool) → Bool → Fin 7 → ℤ) : Bool :=
  geometryCheck b && ArithmeticKBounds.check E z r b &&
    decide (∀ v : Fin 4 → Bool,cornerCheck E z r b (vertex b v) (q v)=true)

theorem termBox_encl (E : ℕ) (z : Boxes) (c : Coefficients) (hz : z.Encl E c)
    (side : Bool) (n : ℕ) (hn : 1≤n) (hn7 : n≤7) (v : Fin 4 → ℚ) :
    (termBox E z side n v).Encl E (term c side n (castPoint v)) := by
  cases side
  · exact factorBox_encl E z c hz false n hn hn7 _ _ _
  · exact factorBox_encl E z c hz true n hn hn7 _ _ _

theorem knownBox_encl (E : ℕ) (z : Boxes) (c : Coefficients) (hz : z.Encl E c)
    (v : Fin 4 → ℚ) : (knownBox E z v).re.Encl E (known c (castPoint v)) := by
  exact (ComplexBox.add_encl (ComplexBox.add_encl hz.1 (scaled_encl (v 0) hz.2.1))
    (scaled_encl (v 2) hz.2.2.1)).1

theorem penaltyCheck_sound (E : ℕ) (z : ComplexBox) (u : ℂ) (hz : z.Encl E u)
    (n : ℕ) (hn : 1≤n) (q : ℤ) (hc : penaltyCheck E z n q=true) :
    penalty n u≤(q:ℝ)/(scale E:ℝ) := by
  by_cases h1 : n=1
  · simp only [penaltyCheck,if_pos h1,decide_eq_true_eq] at hc
    have hq : -(z.re.lo:ℝ)≤(q:ℝ) := by exact_mod_cast hc
    have hd := div_le_div_of_nonneg_right hq (scale_real_pos E).le
    have hl := hz.1.1
    simp only [penalty,if_pos h1]
    rw [neg_div] at hd
    linarith
  by_cases h6 : n≤6
  · simp only [penaltyCheck,if_neg h1,if_pos h6] at hc
    have h := ComplexCornerBound.check_sound E z.conj.neg (innerQ ArithmeticPair.window n)
      (leftQ ArithmeticPair.window n) (rightQ ArithmeticPair.window n) q
      (by simpa using support_convex ArithmeticPair.window ArithmeticPair.geometry n (by omega) h6)
      hc (-star u) (ComplexBox.neg_encl (ComplexBox.conj_encl hz))
    simpa only [penalty,if_neg h1,if_pos h6,innerQ_cast,leftQ_val,rightQ_val] using h
  · simp only [penaltyCheck,if_neg h1,if_neg h6] at hc
    simpa [penalty,h1,h6,rootQ] using normCheck_sound hz hc

theorem tailQ_cast : (tailQ:ℝ)=ArithmeticPair.tail := by simp [tailQ,ArithmeticPair.tail]

theorem cornerCheck_sound (E : ℕ) (z : Boxes) (c : Coefficients) (hz : z.Encl E c)
    (r : Roots) (b : Box 4) (v : Fin 4 → ℚ) (q : Bool → Fin 7 → ℤ)
    (hc : cornerCheck E z r b v q=true) :
    ArithmeticPair.cap+(errorQ E r b:ℝ)+(epsilon:ℝ)≤value c (castPoint v) := by
  simp only [cornerCheck,Bool.and_eq_true,decide_eq_true_eq] at hc
  have hp (side : Bool) (i : Fin 7) := penaltyCheck_sound E _ _
    (termBox_encl E z c hz side (i.val+1) (by omega) (by omega) v) _ (by omega) _ (hc.1 side i)
  have hsum := Finset.sum_le_sum (s:=Finset.univ)
    (fun i (_ : i∈(Finset.univ : Finset (Fin 7))) => add_le_add (hp false i) (hp true i))
  have hq : (⟨upperSum q,upperSum q⟩:Interval).Encl E
      (∑ i : Fin 7,((q false i:ℝ)/(scale E:ℝ)+(q true i:ℝ)/(scale E:ℝ))) := by
    simp only [Interval.Encl,upperSum,Int.cast_sum,Int.cast_add,Finset.sum_div,add_div]
    exact ⟨le_rfl,le_rfl⟩
  have he := Interval.sub_encl (Interval.sub_encl (knownBox_encl E z c hz v) hq)
    (Interval.rational_encl E (threshold E r b))
  have hl : (0:ℝ)≤((cornerEvaluate E z r b v q).lo:ℝ)/(scale E:ℝ) :=
    div_nonneg (by exact_mod_cast hc.2) (scale_real_pos E).le
  have hg := hl.trans he.1
  simp only [threshold,Rat.cast_add,capQ_cast,tailQ_cast] at hg
  change ArithmeticPair.cap+(errorQ E r b:ℝ)+(epsilon:ℝ)≤
    known c (castPoint v)-_ -ArithmeticPair.tail
  change (0:ℝ)≤known c (castPoint v)-_ -
    (ArithmeticPair.cap+ArithmeticPair.tail+(errorQ E r b:ℝ)+(epsilon:ℝ)) at hg
  linarith

theorem corner_representation (b : Box 4) (s : Fin 4 → ℝ) (hs : isCorner s) :
    ∃ v : Fin 4 → Bool,point (lower b) (upper b) s=castPoint (vertex b v) := by
  classical
  refine ⟨fun i => decide (s i=1),?_⟩
  funext i
  rcases hs i with h|h <;> simp [point,castPoint,vertex,h,lower,upper]

theorem check_sound (E : ℕ) (z : Boxes) (c : Coefficients) (hz : z.Encl E c)
    (r : Roots) (b : Box 4) (q : (Fin 4 → Bool) → Bool → Fin 7 → ℤ)
    (hc : check E z r b q=true) (x : Fin 4 → ℝ) (hx : b.Contains x) :
    ArithmeticPair.cap<value c x := by
  simp only [check,Bool.and_eq_true,decide_eq_true_eq] at hc
  obtain ⟨⟨hg,hb⟩,hcorners⟩ := hc
  have hg' := geometry_check_sound b hg
  have hb' := ArithmeticKBounds.check_sound E z c hz r b hg'.1 hb
  obtain ⟨s,hs,he⟩ := exists_normalized hg'.2 hx
  have hcorner (v : Fin 4 → ℝ) (hv : isCorner v) :
      ArithmeticPair.cap+(errorQ E r b:ℝ)+(epsilon:ℝ)≤value c (point (lower b) (upper b) v) := by
    obtain ⟨w,hw⟩ := corner_representation b v hv
    rw [hw]
    exact cornerCheck_sound E z c hz r b _ (q w) (hcorners w)
  have h := value_box_lower c (r.bounds E) (lower b) (upper b) s hg'.1 hb' hs
    (ArithmeticPair.cap+(errorQ E r b:ℝ)+(epsilon:ℝ)) hcorner
  rw [he,←errorQ_cast] at h
  have heps : (0:ℝ)<epsilon := by norm_num [epsilon]
  linarith

end Erdos513.Certificates.ArithmeticKChecker
