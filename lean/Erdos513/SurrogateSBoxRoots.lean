/- Kernel-computable rational upper bounds obtained from repeated upper square
roots at scale `2^50`: powers `y^e` with a rational exponent (`0<y≤1`, `0≤e`,
the exponent truncated to finitely many binary digits), the logarithm
`-log x` (`0<x≤1`), and the factor `max |p(p-1)|` over an exponent interval.
These are the directed bounds of the fractional monomial factors of the ninth
Table S model (paper Section 8, tex 439-440: "enclose the exponent by dyadic
rationals and bracket the powers by repeated directed square roots").
Original mathematics: Howe--Huffman--Kohlmeyer--Kruer, Hexagon 2611.00583v1.
Reused Lean foundations: Tejasvi Singh Tomar (Apache-2.0).
Prepared with AI assistance. -/
import Erdos513.SurrogateBoxBounds
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Data.Rat.Floor

namespace Erdos513.SurrogateSBoxRoots
open SurrogateBox (upperRoot)

/-- An upper square root clamped to `1`. -/
def rootDown (y : ℚ) : ℚ := min 1 (upperRoot y)

/-- For `0<y≤1` and `0≤e`: an upper bound of `y^e` from at most `d` repeated
upper square roots; the value at `e=0` is exactly `1`. -/
def rootPow : ℕ → ℚ → ℚ → ℚ
  | 0,_,_ => 1
  | d+1,y,e => if e=0 then 1 else
      if 1≤2*e then rootDown y*rootPow d (rootDown y) (2*e-1) else rootPow d (rootDown y) (2*e)

/-- `d` repeated upper square roots. -/
def rootChain : ℕ → ℚ → ℚ
  | 0,y => y
  | d+1,y => rootChain d (upperRoot y)

/-- For `0<x≤1`: an upper bound of `-log x`. -/
def logUp (m : ℕ) (x : ℚ) : ℚ := 2^m*(rootChain m x⁻¹-1)

/-- An upper bound of `|p(p-1)|` for `lo≤p≤hi`. -/
def scalarSecond (lo hi : ℚ) : ℚ :=
  max (max |lo*(lo-1)| |hi*(hi-1)|) (if lo≤1/2 ∧ 1/2≤hi then 1/4 else 0)

theorem rootDown_spec {y : ℚ} (hy0 : 0<y) (hy1 : y≤1) :
    0<rootDown y ∧ rootDown y≤1 ∧ y≤(rootDown y)^2 := by
  have hs := SurrogateBox.upperRoot_spec y
  have hn := SurrogateBox.upperRoot_nonneg y
  have hpos : 0<upperRoot y := by
    rcases hn.lt_or_eq with h | h
    · exact h
    · exfalso
      rw [←h] at hs
      have h0 : (0:ℚ)^2=0 := by norm_num
      rw [h0] at hs
      exact absurd hs (not_le.mpr hy0)
  unfold rootDown
  refine ⟨lt_min one_pos hpos,min_le_left _ _,?_⟩
  rcases le_total 1 (upperRoot y) with h | h
  · rw [min_eq_left h,one_pow]
    exact hy1
  · rw [min_eq_right h]
    exact hs

theorem rootPow_spec : ∀ (d : ℕ) (y e : ℚ),0<y → y≤1 → 0≤e →
    (y:ℝ)^(e:ℝ)≤(rootPow d y e:ℝ) := by
  intro d
  induction d with
  | zero =>
    intro y e hy0 hy1 he
    rw [rootPow,Rat.cast_one]
    exact Real.rpow_le_one (by exact_mod_cast hy0.le) (by exact_mod_cast hy1)
      (by exact_mod_cast he)
  | succ d ih =>
    intro y e hy0 hy1 he
    obtain ⟨r0,r1,r2⟩ := rootDown_spec hy0 hy1
    have hy0' : (0:ℝ)≤(y:ℝ) := by exact_mod_cast hy0.le
    have hr0 : (0:ℝ)<(rootDown y:ℝ) := by exact_mod_cast r0
    have hr2 : (y:ℝ)≤(rootDown y:ℝ)^2 := by exact_mod_cast r2
    have he' : (0:ℝ)≤(e:ℝ) := by exact_mod_cast he
    have hstep : (y:ℝ)^(e:ℝ)≤(rootDown y:ℝ)^(2*(e:ℝ)) := by
      calc (y:ℝ)^(e:ℝ)≤((rootDown y:ℝ)^2)^(e:ℝ) := Real.rpow_le_rpow hy0' hr2 he'
        _=(rootDown y:ℝ)^(2*(e:ℝ)) := by
          rw [←Real.rpow_two,←Real.rpow_mul hr0.le]
    rw [rootPow]
    split_ifs with h0 h1
    · rw [h0,Rat.cast_zero,Real.rpow_zero,Rat.cast_one]
    · have ih' := ih (rootDown y) (2*e-1) r0 r1 (by linarith)
      have hc : ((2*e-1:ℚ):ℝ)=2*(e:ℝ)-1 := by push_cast; ring
      rw [hc] at ih'
      rw [Rat.cast_mul]
      calc (y:ℝ)^(e:ℝ)≤(rootDown y:ℝ)^(2*(e:ℝ)) := hstep
        _=(rootDown y:ℝ)^((1:ℝ)+(2*(e:ℝ)-1)) := by
          congr 1
          ring
        _=(rootDown y:ℝ)*(rootDown y:ℝ)^(2*(e:ℝ)-1) := by
          rw [Real.rpow_add hr0,Real.rpow_one]
        _≤(rootDown y:ℝ)*(rootPow d (rootDown y) (2*e-1):ℝ) :=
          mul_le_mul_of_nonneg_left ih' hr0.le
    · have ih' := ih (rootDown y) (2*e) r0 r1 (by linarith)
      have hc : ((2*e:ℚ):ℝ)=2*(e:ℝ) := by push_cast; ring
      rw [hc] at ih'
      exact hstep.trans ih'

/-- `x^e ≤ x^⌊e⌋·T` when `T` bounds the fractional power. -/
theorem rpow_le_floor_mul {x e T : ℚ} (hx0 : 0<x) (he : 0≤e)
    (hT : (x:ℝ)^((Int.fract e:ℚ):ℝ)≤(T:ℝ)) :
    (x:ℝ)^(e:ℝ)≤((x^(⌊e⌋.toNat)*T:ℚ):ℝ) := by
  have hx : (0:ℝ)<(x:ℝ) := by exact_mod_cast hx0
  have hfl : 0≤⌊e⌋ := Int.floor_nonneg.mpr he
  have h1 : ((⌊e⌋.toNat:ℕ):ℚ)=((⌊e⌋:ℤ):ℚ) := by
    rw [←Int.cast_natCast,Int.toNat_of_nonneg hfl]
  have h2 : e=((⌊e⌋.toNat:ℕ):ℚ)+Int.fract e := by
    rw [h1]
    exact (Int.floor_add_fract e).symm
  have hsplit : (e:ℝ)=((⌊e⌋.toNat:ℕ):ℝ)+((Int.fract e:ℚ):ℝ) := by
    exact_mod_cast congrArg (fun q : ℚ => (q:ℝ)) h2
  rw [hsplit,Real.rpow_add hx,Real.rpow_natCast,Rat.cast_mul,Rat.cast_pow]
  exact mul_le_mul_of_nonneg_left hT (pow_nonneg hx.le _)

theorem rootChain_spec : ∀ (d : ℕ) (y : ℚ),1≤y →
    1≤rootChain d y ∧ (y:ℝ)≤(rootChain d y:ℝ)^(2^d) := by
  intro d
  induction d with
  | zero =>
    intro y hy
    rw [rootChain]
    exact ⟨hy,by simp⟩
  | succ d ih =>
    intro y hy
    have hs := SurrogateBox.upperRoot_spec y
    have hn := SurrogateBox.upperRoot_nonneg y
    have h1 : 1≤upperRoot y := by
      by_contra h
      have hlt : upperRoot y<1 := not_le.mp h
      have h2 : (upperRoot y)^2<1 := by nlinarith [mul_nonneg hn (sub_nonneg.mpr hlt.le)]
      linarith
    obtain ⟨i1,i2⟩ := ih (upperRoot y) h1
    rw [rootChain]
    refine ⟨i1,?_⟩
    have hs' : (y:ℝ)≤(upperRoot y:ℝ)^2 := by exact_mod_cast hs
    have hu0 : (0:ℝ)≤(upperRoot y:ℝ) := by exact_mod_cast hn
    calc (y:ℝ)≤(upperRoot y:ℝ)^2 := hs'
      _≤((rootChain d (upperRoot y):ℝ)^(2^d))^2 := pow_le_pow_left₀ hu0 i2 2
      _=(rootChain d (upperRoot y):ℝ)^(2^(d+1)) := by rw [←pow_mul,pow_succ]

theorem logUp_spec (m : ℕ) {x : ℚ} (hx0 : 0<x) (hx1 : x≤1) :
    -Real.log (x:ℝ)≤(logUp m x:ℝ) := by
  have hy : 1≤x⁻¹ := (one_le_inv₀ hx0).mpr hx1
  obtain ⟨r1,r2⟩ := rootChain_spec m x⁻¹ hy
  have hr : (0:ℝ)<(rootChain m x⁻¹:ℝ) := by exact_mod_cast lt_of_lt_of_le one_pos r1
  have hx : (0:ℝ)<(x:ℝ) := by exact_mod_cast hx0
  have hinv : (0:ℝ)<((x⁻¹:ℚ):ℝ) := by
    rw [Rat.cast_inv]
    exact inv_pos.mpr hx
  have h1 : Real.log ((x⁻¹:ℚ):ℝ)≤Real.log ((rootChain m x⁻¹:ℝ)^(2^m)) :=
    Real.log_le_log hinv r2
  rw [Rat.cast_inv,Real.log_inv,Real.log_pow] at h1
  have h2 := Real.log_le_sub_one_of_pos hr
  have h3 : (0:ℝ)≤((2^m:ℕ):ℝ) := by positivity
  have h4 := mul_le_mul_of_nonneg_left h2 h3
  unfold logUp
  push_cast at h1 h4 ⊢
  linarith

theorem scalarSecond_nonneg (lo hi : ℚ) : 0≤scalarSecond lo hi :=
  (abs_nonneg _).trans ((le_max_left _ _).trans (le_max_left _ _))

theorem scalarSecond_spec {lo hi : ℚ} {p : ℝ} (h0 : (lo:ℝ)≤p) (h1 : p≤(hi:ℝ)) :
    |p*(p-1)|≤(scalarSecond lo hi:ℝ) := by
  have hA : |lo*(lo-1)|≤scalarSecond lo hi := (le_max_left _ _).trans (le_max_left _ _)
  have hB : |hi*(hi-1)|≤scalarSecond lo hi := (le_max_right _ _).trans (le_max_left _ _)
  have hC : lo≤1/2 → 1/2≤hi → 1/4≤scalarSecond lo hi := by
    intro a b
    unfold scalarSecond
    rw [if_pos ⟨a,b⟩]
    exact le_max_right _ _
  have hA' : |(lo:ℝ)*((lo:ℝ)-1)|≤(scalarSecond lo hi:ℝ) := by exact_mod_cast hA
  have hB' : |(hi:ℝ)*((hi:ℝ)-1)|≤(scalarSecond lo hi:ℝ) := by exact_mod_cast hB
  have a1 := le_abs_self ((lo:ℝ)*((lo:ℝ)-1))
  have a2 := neg_abs_le ((lo:ℝ)*((lo:ℝ)-1))
  have b1 := le_abs_self ((hi:ℝ)*((hi:ℝ)-1))
  have b2 := neg_abs_le ((hi:ℝ)*((hi:ℝ)-1))
  rw [abs_le]
  constructor
  · rcases lt_or_ge (hi:ℝ) (1/2) with c | c
    · nlinarith [mul_nonneg (sub_nonneg.mpr h1) (by linarith : (0:ℝ)≤1-(hi:ℝ)-p)]
    · rcases lt_or_ge (1/2) (lo:ℝ) with c' | c'
      · nlinarith [mul_nonneg (sub_nonneg.mpr h0) (by linarith : (0:ℝ)≤p+(lo:ℝ)-1)]
      · have e2 : ((1/2:ℚ):ℝ)=1/2 := by norm_num
        have e4 : ((1/4:ℚ):ℝ)=1/4 := by norm_num
        have c1 : lo≤1/2 := (Rat.cast_le (K:=ℝ)).mp (by rw [e2]; exact c')
        have c2 : 1/2≤hi := (Rat.cast_le (K:=ℝ)).mp (by rw [e2]; exact c)
        have hq : (1/4:ℝ)≤(scalarSecond lo hi:ℝ) := by
          rw [←e4]
          exact (Rat.cast_le (K:=ℝ)).mpr (hC c1 c2)
        nlinarith [sq_nonneg (p-1/2)]
  · rcases le_or_gt (p+(lo:ℝ)-1) 0 with c | c
    · nlinarith [mul_nonneg (sub_nonneg.mpr h0) (by linarith : (0:ℝ)≤-(p+(lo:ℝ)-1))]
    · nlinarith [mul_nonneg (sub_nonneg.mpr h1) (by linarith : (0:ℝ)≤p+(hi:ℝ)-1)]

end Erdos513.SurrogateSBoxRoots
