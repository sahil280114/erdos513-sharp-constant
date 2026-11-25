/- Four-coordinate interpolation of the actual Table K row margin.
Howe--Huffman--Kohlmeyer--Kruer, Hexagon 2611.00583v1.
Prepared with AI assistance. -/
import Erdos513.ArithmeticPairCoefficients

namespace Erdos513.ArithmeticPairTensor
open Set ArithmeticPairCoefficients ArithmeticPairInterpolationCore SurrogateParameter
open scoped BigOperators
noncomputable section
set_option maxHeartbeats 0

def Contains (lo hi v : Fin 4 → ℝ) : Prop := ∀ i,v i∈Icc (lo i) (hi i)
def point (lo hi s : Fin 4 → ℝ) : Fin 4 → ℝ := fun i => rescale (lo i) (hi i) (s i)

structure Geometry (lo hi : Fin 4 → ℝ) : Prop where
  ordered : ∀ i,lo i≤hi i
  x_nonneg : 0≤lo 0
  y_nonneg : 0≤lo 2
  t_lower : 633/1000≤lo 1
  t_upper : hi 1≤87/125
  s_lower : 633/1000≤lo 3
  s_upper : hi 3≤87/125

structure Bounds where
  middle : Bool → ℕ → ℝ
  far : Bool → ℕ → ℝ
  whole : Bool → ℕ → ℝ

def Bounds.Valid (h : Bounds) (c : Coefficients) (lo hi : Fin 4 → ℝ) : Prop :=
  ∀ side n,1≤n → n≤7 → ∀ v,Contains lo hi v →
    ‖c.B side n+((if side then v 0 else v 2):ℂ)^(n+1)*c.D side n‖≤h.middle side n ∧
    ‖c.D side n‖≤h.far side n ∧
    ‖polynomial (c.A side n) (c.B side n) (c.D side n) n
      (if side then v 2 else v 0) (if side then v 0 else v 2)‖≤h.whole side n

def xError (h : Bounds) (side : Bool) (n : ℕ) (lo hi : Fin 4 → ℝ) : ℝ :=
  let j : Fin 4 := if side then 2 else 0
  (hi j-lo j)^2*((n:ℝ)*(n-1:ℕ)*(hi j)^(n-2))*h.middle side n/8
def yError (h : Bounds) (side : Bool) (n : ℕ) (lo hi : Fin 4 → ℝ) : ℝ :=
  let j : Fin 4 := if side then 0 else 2
  let k : Fin 4 := if side then 2 else 0
  (hi j-lo j)^2*((n:ℝ)*(n+1:ℕ)*(hi k)^n*(hi j)^(n-1))*h.far side n/8
def tError (h : Bounds) (side : Bool) (n : ℕ) (lo hi : Fin 4 → ℝ) : ℝ :=
  let j : Fin 4 := if side then 3 else 1
  (hi j-lo j)^2*((n:ℝ)^2*(4/(1+(lo j)^2))^2+3*n)*h.whole side n/8
def termError (h : Bounds) (side : Bool) (n : ℕ) (lo hi : Fin 4 → ℝ) : Fin 4 → ℝ :=
  if side then ![yError h side n lo hi,0,xError h side n lo hi,tError h side n lo hi]
  else ![xError h side n lo hi,tError h side n lo hi,yError h side n lo hi,0]
def totalError (h : Bounds) (lo hi : Fin 4 → ℝ) (j : Fin 4) : ℝ :=
  ∑ i : Fin 7,(termError h false (i.val+1) lo hi j+termError h true (i.val+1) lo hi j)

theorem point_mem {lo hi s : Fin 4 → ℝ} (hg : Geometry lo hi) (hs : unitBox s) :
    Contains lo hi (point lo hi s) := fun i => rescale_mem (hg.ordered i) (hs i)

@[simp] theorem rescale_zero (a b : ℝ) : rescale a b 0=a := by simp [rescale]
@[simp] theorem rescale_one (a b : ℝ) : rescale a b 1=b := by simp [rescale]

theorem constant_remainder (z : ℂ) (s : ℝ) : ‖(1-s) • z+s • z-z‖≤(0:ℝ) := by
  have h : (1-s) • z+s • z-z=0 := by rw [←add_smul]; simp
  rw [h,norm_zero]

theorem term_remainder_le (c : Coefficients) (h : Bounds) (lo hi s : Fin 4 → ℝ)
    (hg : Geometry lo hi) (hb : h.Valid c lo hi) (hs : unitBox s)
    (side : Bool) (n : ℕ) (hn : 1≤n) (hn7 : n≤7) (j : Fin 4) :
    ‖(1-s j) • term c side n (point lo hi (Function.update s j 0))+
      s j • term c side n (point lo hi (Function.update s j 1))-
      term c side n (point lo hi s)‖≤termError h side n lo hi j := by
  have hv := point_mem hg hs
  have hbounds := hb side n hn hn7 (point lo hi s) hv
  have hx0 : 0≤point lo hi s 0 := hg.x_nonneg.trans (hv 0).1
  have hy0 : 0≤point lo hi s 2 := hg.y_nonneg.trans (hv 2).1
  have hxhi : 0≤hi 0 := hg.x_nonneg.trans (hg.ordered 0)
  have hyhi : 0≤hi 2 := hg.y_nonneg.trans (hg.ordered 2)
  have hf0 : 0≤h.far side n := (norm_nonneg _).trans hbounds.2.1
  cases side <;> fin_cases j
  · have hr := factor_x_remainder (c.A false n) (c.B false n) (c.D false n) (c.E false n) n
      (s:=s 0) (y:=point lo hi s 2) (t:=point lo hi s 1) hg.x_nonneg (hg.ordered 0) (hs 0)
    have hm := hbounds.1
    simp only [Bool.false_eq_true,ite_false] at hm
    have hh := mul_le_mul_of_nonneg_left hm
      (show 0≤(hi 0-lo 0)^2*((n:ℝ)*(n-1:ℕ)*(hi 0)^(n-2)) by positivity)
    have hh' := div_le_div_of_nonneg_right hh (by norm_num : (0:ℝ)≤8)
    exact (by simpa [term,point,termError,xError] using hr.trans hh')
  · have hr := factor_t_remainder (c.A false n) (c.B false n) (c.D false n) (c.E false n) n
      (s:=s 1) (x:=point lo hi s 0) (y:=point lo hi s 2)
      hg.t_lower (hg.ordered 1) hg.t_upper (hs 1)
    have hm := hbounds.2.2
    simp only [Bool.false_eq_true,ite_false] at hm
    have hh := mul_le_mul_of_nonneg_left hm
      (show 0≤(hi 1-lo 1)^2*((n:ℝ)^2*(4/(1+(lo 1)^2))^2+3*n) by positivity)
    have hh' := div_le_div_of_nonneg_right hh (by norm_num : (0:ℝ)≤8)
    simpa [term,point,termError,tError] using hr.trans hh'
  · have hr := factor_y_remainder (c.A false n) (c.B false n) (c.D false n) (c.E false n) n
      (s:=s 2) (x:=point lo hi s 0) (t:=point lo hi s 1) hg.y_nonneg (hg.ordered 2) (hs 2) hx0
    have hh : (hi 2-lo 2)^2*((n:ℝ)*(n+1:ℕ)*(point lo hi s 0)^n*(hi 2)^(n-1))*‖c.D false n‖/8≤
        yError h false n lo hi := by
      dsimp [yError]
      gcongr
      · exact (hv 0).2
      · exact hbounds.2.1
    exact (by simpa [term,point,termError] using hr.trans hh)
  · simpa [term,point,termError] using constant_remainder
      (term c false n (point lo hi s)) (s 3)
  · have hr := factor_y_remainder (c.A true n) (c.B true n) (c.D true n) (c.E true n) n
      (s:=s 0) (x:=point lo hi s 2) (t:=point lo hi s 3) hg.x_nonneg (hg.ordered 0) (hs 0) hy0
    have hh : (hi 0-lo 0)^2*((n:ℝ)*(n+1:ℕ)*(point lo hi s 2)^n*(hi 0)^(n-1))*‖c.D true n‖/8≤
        yError h true n lo hi := by
      dsimp [yError]
      gcongr
      · exact (hv 2).2
      · exact hbounds.2.1
    exact (by simpa [term,point,termError] using hr.trans hh)
  · simpa [term,point,termError] using constant_remainder
      (term c true n (point lo hi s)) (s 1)
  · have hr := factor_x_remainder (c.A true n) (c.B true n) (c.D true n) (c.E true n) n
      (s:=s 2) (y:=point lo hi s 0) (t:=point lo hi s 3) hg.y_nonneg (hg.ordered 2) (hs 2)
    have hm := hbounds.1
    simp only [ite_true] at hm
    have hh := mul_le_mul_of_nonneg_left hm
      (show 0≤(hi 2-lo 2)^2*((n:ℝ)*(n-1:ℕ)*(hi 2)^(n-2)) by positivity)
    have hh' := div_le_div_of_nonneg_right hh (by norm_num : (0:ℝ)≤8)
    simpa [term,point,termError,xError] using hr.trans hh'
  · have hr := factor_t_remainder (c.A true n) (c.B true n) (c.D true n) (c.E true n) n
      (s:=s 3) (x:=point lo hi s 2) (y:=point lo hi s 0)
      hg.s_lower (hg.ordered 3) hg.s_upper (hs 3)
    have hm := hbounds.2.2
    simp only [ite_true] at hm
    have hh := mul_le_mul_of_nonneg_left hm
      (show 0≤(hi 3-lo 3)^2*((n:ℝ)^2*(4/(1+(lo 3)^2))^2+3*n) by positivity)
    have hh' := div_le_div_of_nonneg_right hh (by norm_num : (0:ℝ)≤8)
    simpa [term,point,termError,tError] using hr.trans hh'

theorem known_affine (c : Coefficients) (lo hi s : Fin 4 → ℝ) (j : Fin 4) :
    (1-s j)*known c (point lo hi (Function.update s j 0))+
      s j*known c (point lo hi (Function.update s j 1))=known c (point lo hi s) := by
  fin_cases j <;> simp [known,point,rescale,Complex.mul_re] <;> ring

theorem value_line_lower (c : Coefficients) (h : Bounds) (lo hi s : Fin 4 → ℝ)
    (hg : Geometry lo hi) (hb : h.Valid c lo hi) (hs : unitBox s) (j : Fin 4) :
    (1-s j)*value c (point lo hi (Function.update s j 0))+
      s j*value c (point lo hi (Function.update s j 1))-totalError h lo hi j≤
        value c (point lo hi s) := by
  have ht (side : Bool) (i : Fin 7) := convex_lipschitz_interpolate (penalty (i.val+1))
    (penalty_convex _ (by omega)) (penalty_sub_le _ (by omega)) _ _ _ (hs j)
    (term_remainder_le c h lo hi s hg hb hs side (i.val+1) (by omega) (by omega) j)
  have hsum := Finset.sum_le_sum (s:=Finset.univ)
    (fun i (_ : i∈(Finset.univ : Finset (Fin 7))) => add_le_add (ht false i) (ht true i))
  have hk := known_affine c lo hi s j
  simp only [value,totalError]
  simp only [Finset.sum_add_distrib,←Finset.mul_sum] at hsum ⊢
  nlinarith only [hsum,hk]

theorem value_box_lower (c : Coefficients) (h : Bounds) (lo hi s : Fin 4 → ℝ)
    (hg : Geometry lo hi) (hb : h.Valid c lo hi) (hs : unitBox s) (m : ℝ)
    (hc : ∀ v,isCorner v → m≤value c (point lo hi v)) :
    m-(∑ j,totalError h lo hi j)≤value c (point lo hi s) := by
  exact tensor_lower_bound (fun v => value c (point lo hi v)) (totalError h lo hi) hc
    (fun v hv j => value_line_lower c h lo hi v hg hb hv j) s hs

theorem exists_normalized {lo hi x : Fin 4 → ℝ} (hlt : ∀ i,lo i<hi i)
    (hx : Contains lo hi x) : ∃ s,unitBox s ∧ point lo hi s=x := by
  let s : Fin 4 → ℝ := fun i => (x i-lo i)/(hi i-lo i)
  refine ⟨s,?_,?_⟩
  · intro i
    have hd : 0<hi i-lo i := sub_pos.mpr (hlt i)
    exact ⟨div_nonneg (sub_nonneg.mpr (hx i).1) hd.le,
      (div_le_one hd).mpr (by linarith [(hx i).2])⟩
  · funext i
    dsimp [point,rescale,s]
    have hd : hi i-lo i≠0 := sub_ne_zero.mpr (hlt i).ne'
    field_simp
    ring

end
end Erdos513.ArithmeticPairTensor
