/- Soundness of the rational magnitude, edge-difference and root bounds used
by the Table D interpolation allowance.
Original mathematics: Howe--Huffman--Kohlmeyer--Kruer, Hexagon 2611.00583v1,
Sections 8 and 10. Reused Lean foundations: Tejasvi Singh Tomar (Apache-2.0).
Prepared with AI assistance. -/
import Erdos513.SurrogateBoxAllowance

namespace Erdos513.SurrogateBox
open SurrogateDModels SurrogateSamples SurrogateIntegerQuadrature Certificates.IntervalKernel
open scoped BigOperators
noncomputable section

theorem corner_eq (v : Corner) : v=![v 0,v 1,v 2] := by
  funext j
  fin_cases j <;> rfl

theorem mem_corners (v : Corner) : v ∈ corners := by
  have h : ∀ a b c : Bool,![a,b,c] ∈ corners := by decide
  rw [corner_eq v]
  exact h _ _ _

theorem mem_lowCorners (i : Fin 3) (v : Corner) : Function.update v i false ∈ lowCorners i := by
  have h : ∀ (i : Fin 3) (a b c : Bool),Function.update ![a,b,c] i false ∈ lowCorners i := by
    decide
  rw [corner_eq v]
  exact h i _ _ _

theorem le_maxOver {α : Type} (f : α → ℤ) {l : List α} {a : α} (h : a ∈ l) :
    f a≤maxOver f l := by
  induction l with
  | nil => simp at h
  | cons b l ih =>
    rw [maxOver]
    rcases List.mem_cons.mp h with rfl | h'
    · exact le_max_left _ _
    · exact (ih h').trans (le_max_right _ _)

theorem minOver_le (f : Corner → ℚ) (base : ℚ) {l : List Corner} {v : Corner} (h : v ∈ l) :
    minOver f base l≤f v := by
  induction l with
  | nil => simp at h
  | cons b l ih =>
    rw [minOver]
    rcases List.mem_cons.mp h with rfl | h'
    · exact min_le_left _ _
    · exact (min_le_right _ _).trans (ih h')

theorem upperRoot_nonneg (x : ℚ) : 0≤upperRoot x := by
  unfold upperRoot
  positivity

theorem root_aux {x : ℚ} {r : ℕ} (h : x.num.toNat*2^100/x.den+1≤r*r) :
    x≤((r:ℚ)/2^50)^2 := by
  have hd : (0:ℚ)<(x.den:ℚ) := by exact_mod_cast x.den_pos
  have h1 : x.num.toNat*2^100<x.den*(x.num.toNat*2^100/x.den+1) :=
    Nat.lt_mul_div_succ _ x.den_pos
  have h2 : x.num.toNat*2^100<x.den*(r*r) := lt_of_lt_of_le h1 (Nat.mul_le_mul_left _ h)
  have h3 : (x.num.toNat:ℚ)*2^100<(x.den:ℚ)*((r:ℚ)*(r:ℚ)) := by exact_mod_cast h2
  have h4 : (x.num:ℚ)≤(x.num.toNat:ℚ) := by exact_mod_cast Int.self_le_toNat x.num
  have h5 : x*(x.den:ℚ)=(x.num:ℚ) := Rat.mul_den_eq_num x
  have h6 : x*2^100*(x.den:ℚ)<(r:ℚ)*(r:ℚ)*(x.den:ℚ) := by nlinarith [h3,h4,h5]
  have h7 : x*2^100<(r:ℚ)*(r:ℚ) := lt_of_mul_lt_mul_right h6 hd.le
  have h8 : ((r:ℚ)/2^50)^2=(r:ℚ)*(r:ℚ)/2^100 := by ring
  rw [h8,le_div_iff₀ (by positivity)]
  exact h7.le

/-- The upper root really is an upper square root. -/
theorem upperRoot_spec (x : ℚ) : x≤(upperRoot x)^2 := by
  unfold upperRoot
  exact root_aux (sqrtUp_spec _)

theorem Mq_nonneg (rows : Corner → Raw) (k : Fin 3) (col : Index) : 0≤Mq rows k col :=
  upperRoot_nonneg _
theorem Dq_nonneg (rows : Corner → Raw) (i k : Fin 3) (col : Index) : 0≤Dq rows i k col :=
  upperRoot_nonneg _

/-- The complex value of a raw entry of the row attached to the corner `v`. -/
def rawC (rows : Corner → Raw) (k : Fin 3) (col : Index) (v : Corner) : ℂ :=
  pointValue (rawPoints (rows v) k col)

theorem rawC_re (rows : Corner → Raw) (k : Fin 3) (col : Index) (v : Corner) :
    (rawC rows k col v).re=((((rows v k col).re:ℚ)/2^30:ℚ):ℝ) := rfl
theorem rawC_im (rows : Corner → Raw) (k : Fin 3) (col : Index) (v : Corner) :
    (rawC rows k col v).im=((((rows v k col).im:ℚ)/2^30:ℚ):ℝ) := rfl

theorem cast_sq_add_le {a b r : ℚ} (h : a^2+b^2≤r^2) : (a:ℝ)^2+(b:ℝ)^2≤(r:ℝ)^2 := by
  exact_mod_cast h

theorem cast_sub_sq_add_le {a a' b b' r : ℚ} (h : (a-a')^2+(b-b')^2≤r^2) :
    ((a:ℝ)-(a':ℝ))^2+((b:ℝ)-(b':ℝ))^2≤(r:ℝ)^2 := by
  exact_mod_cast h

theorem norm_le_of_sq (z : ℂ) {B : ℝ} (hB : 0≤B) (h : z.re^2+z.im^2≤B^2) : ‖z‖≤B := by
  rw [Complex.norm_eq_sqrt_sq_add_sq]
  exact Real.sqrt_le_iff.mpr ⟨hB,h⟩

theorem rawC_norm_le (rows : Corner → Raw) (k : Fin 3) (col : Index) (v : Corner) :
    ‖rawC rows k col v‖≤((Mq rows k col:ℚ):ℝ) := by
  have hm : gnorm2 (rows v k col)≤Msq rows k col :=
    le_maxOver (fun v => gnorm2 (rows v k col)) (mem_corners v)
  have h1 : ((gnorm2 (rows v k col):ℤ):ℚ)≤((Msq rows k col:ℤ):ℚ) := by exact_mod_cast hm
  have h2 : ((Msq rows k col:ℤ):ℚ)/2^60≤(Mq rows k col)^2 := upperRoot_spec _
  have h3 : (((rows v k col).re:ℚ)/2^30)^2+(((rows v k col).im:ℚ)/2^30)^2=
      ((gnorm2 (rows v k col):ℤ):ℚ)/2^60 := by
    unfold gnorm2
    push_cast
    ring
  have hq : (((rows v k col).re:ℚ)/2^30)^2+(((rows v k col).im:ℚ)/2^30)^2≤
      (Mq rows k col)^2 := by
    rw [h3]
    exact (div_le_div_of_nonneg_right h1 (by positivity)).trans h2
  apply norm_le_of_sq _ (Rat.cast_nonneg.mpr (Mq_nonneg rows k col))
  rw [rawC_re,rawC_im]
  exact cast_sq_add_le hq

theorem rawC_edge_le (rows : Corner → Raw) (i k : Fin 3) (col : Index) (v : Corner) :
    ‖rawC rows k col (Function.update v i true)-rawC rows k col (Function.update v i false)‖≤
      ((Dq rows i k col:ℚ):ℝ) := by
  have hm : gdiff2 (rows (Function.update v i false) k col)
      (rows (Function.update (Function.update v i false) i true) k col)≤Dsq rows i k col :=
    le_maxOver (fun u => gdiff2 (rows u k col) (rows (Function.update u i true) k col))
      (mem_lowCorners i v)
  rw [Function.update_idem] at hm
  have h1 : ((gdiff2 (rows (Function.update v i false) k col)
      (rows (Function.update v i true) k col):ℤ):ℚ)≤((Dsq rows i k col:ℤ):ℚ) := by
    exact_mod_cast hm
  have h2 : ((Dsq rows i k col:ℤ):ℚ)/2^60≤(Dq rows i k col)^2 := upperRoot_spec _
  have h3 : (((rows (Function.update v i true) k col).re:ℚ)/2^30-
        ((rows (Function.update v i false) k col).re:ℚ)/2^30)^2+
      (((rows (Function.update v i true) k col).im:ℚ)/2^30-
        ((rows (Function.update v i false) k col).im:ℚ)/2^30)^2=
      ((gdiff2 (rows (Function.update v i false) k col)
        (rows (Function.update v i true) k col):ℤ):ℚ)/2^60 := by
    unfold gdiff2
    push_cast
    ring
  have hq : (((rows (Function.update v i true) k col).re:ℚ)/2^30-
        ((rows (Function.update v i false) k col).re:ℚ)/2^30)^2+
      (((rows (Function.update v i true) k col).im:ℚ)/2^30-
        ((rows (Function.update v i false) k col).im:ℚ)/2^30)^2≤(Dq rows i k col)^2 := by
    rw [h3]
    exact (div_le_div_of_nonneg_right h1 (by positivity)).trans h2
  apply norm_le_of_sq _ (Rat.cast_nonneg.mpr (Dq_nonneg rows i k col))
  rw [Complex.sub_re,Complex.sub_im,rawC_re,rawC_im,rawC_re,rawC_im]
  exact cast_sub_sq_add_le hq

theorem iabs_eq (x : ℤ) : iabs x=|x| := by
  unfold iabs
  split_ifs with h
  · exact (abs_of_nonneg h).symm
  · exact (abs_of_neg (not_le.mp h)).symm

theorem rawC_re_le (rows : Corner → Raw) (k : Fin 3) (col : Index) (v : Corner) :
    |(rawC rows k col v).re|≤((Mre rows k col:ℚ):ℝ) := by
  have hm : iabs (rows v k col).re≤maxOver (fun v => iabs (rows v k col).re) corners :=
    le_maxOver (fun v => iabs (rows v k col).re) (mem_corners v)
  rw [iabs_eq] at hm
  have hq : |((rows v k col).re:ℚ)/2^30|≤Mre rows k col := by
    unfold Mre
    rw [abs_div,abs_of_pos (by positivity : (0:ℚ)<2^30)]
    apply div_le_div_of_nonneg_right _ (by positivity)
    exact_mod_cast hm
  rw [rawC_re]
  exact_mod_cast hq

theorem rawC_re_edge_le (rows : Corner → Raw) (i k : Fin 3) (col : Index) (v : Corner) :
    |(rawC rows k col (Function.update v i true)).re-
      (rawC rows k col (Function.update v i false)).re|≤((Dre rows i k col:ℚ):ℝ) := by
  have hm : iabs ((rows (Function.update (Function.update v i false) i true) k col).re-
      (rows (Function.update v i false) k col).re)≤
      maxOver (fun u => iabs ((rows (Function.update u i true) k col).re-(rows u k col).re))
        (lowCorners i) :=
    le_maxOver (fun u => iabs ((rows (Function.update u i true) k col).re-(rows u k col).re))
      (mem_lowCorners i v)
  rw [Function.update_idem,iabs_eq] at hm
  have hq : |((rows (Function.update v i true) k col).re:ℚ)/2^30-
      ((rows (Function.update v i false) k col).re:ℚ)/2^30|≤Dre rows i k col := by
    unfold Dre
    rw [←sub_div,abs_div,abs_of_pos (by positivity : (0:ℚ)<2^30)]
    apply div_le_div_of_nonneg_right _ (by positivity)
    exact_mod_cast hm
  rw [rawC_re,rawC_re]
  exact_mod_cast hq

end
end Erdos513.SurrogateBox
