/- Convex real functions on complex rectangles are bounded by four corners. -/
import Erdos513.Certificates.RationalComplex
import Mathlib.Analysis.Convex.Function

namespace Erdos513.Certificates.ComplexCornerBound
open EndpointInterval ArithmeticSectorSupport

theorem rectangle_le (f : ℂ → ℝ) (hf : ConvexOn ℝ Set.univ f)
    (xl xh yl yh x y q : ℝ) (hx : x∈Set.Icc xl xh) (hy : y∈Set.Icc yl yh)
    (hll : f ⟨xl,yl⟩≤q) (hlh : f ⟨xl,yh⟩≤q)
    (hhl : f ⟨xh,yl⟩≤q) (hhh : f ⟨xh,yh⟩≤q) : f ⟨x,y⟩≤q := by
  have hymem : y∈segment ℝ yl yh := by
    rw [segment_eq_Icc (hy.1.trans hy.2)]
    exact hy
  obtain ⟨a,b,ha,hb,hab,hey⟩ := hymem
  simp only [smul_eq_mul] at hey
  have hv (xx : ℝ) : a • (⟨xx,yl⟩:ℂ)+b • (⟨xx,yh⟩:ℂ)=⟨xx,y⟩ := by
    apply Complex.ext
    · simp only [Complex.add_re,Complex.smul_re,smul_eq_mul]
      change a*xx+b*xx=xx
      nlinarith [congrArg (fun c : ℝ => c*xx) hab]
    · simpa only [Complex.add_im,Complex.smul_im,smul_eq_mul] using hey
  have hl : f ⟨xl,y⟩≤q := by
    rw [← hv xl]
    exact (hf.le_on_segment' (Set.mem_univ _) (Set.mem_univ _) ha hb hab).trans (max_le hll hlh)
  have hh : f ⟨xh,y⟩≤q := by
    rw [← hv xh]
    exact (hf.le_on_segment' (Set.mem_univ _) (Set.mem_univ _) ha hb hab).trans (max_le hhl hhh)
  have hxmem : x∈segment ℝ xl xh := by
    rw [segment_eq_Icc (hx.1.trans hx.2)]
    exact hx
  obtain ⟨a,b,ha,hb,hab,hex⟩ := hxmem
  simp only [smul_eq_mul] at hex
  have hz : a • (⟨xl,y⟩:ℂ)+b • (⟨xh,y⟩:ℂ)=⟨x,y⟩ := by
    apply Complex.ext
    · simpa only [Complex.add_re,Complex.smul_re,smul_eq_mul] using hex
    · simp only [Complex.add_im,Complex.smul_im,smul_eq_mul]
      change a*y+b*y=y
      nlinarith [congrArg (fun c : ℝ => c*y) hab]
  rw [← hz]
  exact (hf.le_on_segment' (Set.mem_univ _) (Set.mem_univ _) ha hb hab).trans (max_le hl hh)

def point (E : ℕ) (x y : ℤ) : RationalComplex :=
  ⟨(x:ℚ)/(scale E:ℚ),(y:ℚ)/(scale E:ℚ)⟩

theorem point_val (E : ℕ) (x y : ℤ) : (point E x y).val=
    (⟨(x:ℝ)/(scale E:ℝ),(y:ℝ)/(scale E:ℝ)⟩:ℂ) := by
  apply Complex.ext <;> simp [point,RationalComplex.val]

def check (E : ℕ) (b : ComplexBox) (ρ : ℚ) (l r : RationalComplex) (q : ℤ) : Bool :=
  RationalComplex.supportCheck ρ l r (point E b.re.lo b.im.lo) ((q:ℚ)/(scale E:ℚ)) &&
  RationalComplex.supportCheck ρ l r (point E b.re.lo b.im.hi) ((q:ℚ)/(scale E:ℚ)) &&
  RationalComplex.supportCheck ρ l r (point E b.re.hi b.im.lo) ((q:ℚ)/(scale E:ℚ)) &&
  RationalComplex.supportCheck ρ l r (point E b.re.hi b.im.hi) ((q:ℚ)/(scale E:ℚ))

theorem check_sound (E : ℕ) (b : ComplexBox) (ρ : ℚ) (l r : RationalComplex) (q : ℤ)
    (hf : ConvexOn ℝ Set.univ (support (ρ:ℝ) l.val r.val))
    (hc : check E b ρ l r q=true) (z : ℂ) (hz : b.Encl E z) :
    support (ρ:ℝ) l.val r.val z≤(q:ℝ)/(scale E:ℝ) := by
  simp only [check,Bool.and_eq_true,and_assoc] at hc
  obtain ⟨hll,hlh,hhl,hhh⟩ := hc
  have hh (x y : ℤ) (h : RationalComplex.supportCheck ρ l r (point E x y)
      ((q:ℚ)/(scale E:ℚ))=true) :
      support (ρ:ℝ) l.val r.val ⟨(x:ℝ)/(scale E:ℝ),(y:ℝ)/(scale E:ℝ)⟩≤
        (q:ℝ)/(scale E:ℝ) := by
    have h' := RationalComplex.supportCheck_sound ρ l r (point E x y) ((q:ℚ)/(scale E:ℚ)) h
    simpa only [point_val,Rat.cast_div,Rat.cast_intCast] using h'
  exact rectangle_le _ hf _ _ _ _ _ _ _ hz.1 hz.2
    (hh _ _ hll) (hh _ _ hlh) (hh _ _ hhl) (hh _ _ hhh)

theorem support_zero_nonneg (l r z : ℂ) : 0≤support 0 l r z := by
  unfold support
  split
  · exact norm_nonneg _
  · dsimp only
    split
    · assumption
    · simp

theorem check_zero_encl (E : ℕ) (b : ComplexBox) (l r : RationalComplex) (q : ℤ)
    (hf : ConvexOn ℝ Set.univ (support 0 l.val r.val))
    (hc : check E b 0 l r q=true) (z : ℂ) (hz : b.Encl E z) :
    (Interval.sqrtEnclosure q).Encl E (support 0 l.val r.val z) := by
  have h := check_sound E b 0 l r q (by simpa using hf) hc z hz
  exact ⟨by simpa [Interval.sqrtEnclosure] using support_zero_nonneg l.val r.val z,
    by simpa [Interval.sqrtEnclosure] using h⟩

end Erdos513.Certificates.ComplexCornerBound
