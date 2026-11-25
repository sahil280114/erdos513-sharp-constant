/- From four endpoint disk checks to the full polar rectangle in Table K.
Howe--Huffman--Kohlmeyer--Kruer, Hexagon 2611.00583v1.
Prepared with AI assistance. -/
import Erdos513.ArithmeticSectorCorrection
import Erdos513.ArithmeticSectorSupport

namespace Erdos513.ArithmeticPairDisk
open ArithmeticSectorSupport
noncomputable section

theorem dot_ge_min_on_arc {c l r u : ℂ}
    (hl : ‖l‖=1) (hr : ‖r‖=1) (hu : ‖u‖=1) (hc : 0<cross l r)
    (hs : InSector l r u) (hcl : 0≤dot c l) (hcr : 0≤dot c r) :
    min (dot c l) (dot c r)≤dot c u := by
  obtain ⟨a,b,ha,hb,he⟩ := cone_decomposition hc hs
  have hab : 1≤a+b := by
    have h := norm_add_le ((a:ℂ)*l) ((b:ℂ)*r)
    rw [←he,hu] at h
    simpa [norm_mul,hl,hr,abs_of_nonneg ha,abs_of_nonneg hb] using h
  have hd : dot c u=a*dot c l+b*dot c r := by
    rw [he]
    simp only [dot_eq,Complex.add_re,Complex.add_im,Complex.mul_re,Complex.mul_im,
      Complex.ofReal_re,Complex.ofReal_im]
    ring
  rw [hd]
  have hmin : 0≤min (dot c l) (dot c r) := le_min hcl hcr
  have h0 := mul_le_mul_of_nonneg_left (min_le_left (dot c l) (dot c r)) ha
  have h1 := mul_le_mul_of_nonneg_left (min_le_right (dot c l) (dot c r)) hb
  have h2 := mul_le_mul_of_nonneg_right hab hmin
  nlinarith only [h0,h1,h2]

theorem norm_sub_sq (x : ℝ) (u c : ℂ) (hu : ‖u‖=1) :
    ‖(x:ℂ)*u-c‖^2=x^2+‖c‖^2-2*x*dot c u := by
  have hunit := unit_coordinates hu
  rw [←Complex.normSq_eq_norm_sq,←Complex.normSq_eq_norm_sq]
  simp only [Complex.normSq_apply,dot_eq,Complex.sub_re,Complex.sub_im,
    Complex.mul_re,Complex.mul_im,Complex.ofReal_re,Complex.ofReal_im]
  nlinarith [hunit]

theorem direction_disk {c l r u : ℂ} {x δ : ℝ}
    (hl : ‖l‖=1) (hr : ‖r‖=1) (hu : ‖u‖=1) (hc : 0<cross l r)
    (hs : InSector l r u) (hcl : 0≤dot c l) (hcr : 0≤dot c r)
    (hx : 0≤x) (hδ : 0≤δ) (hleft : ‖(x:ℂ)*l-c‖≤δ) (hright : ‖(x:ℂ)*r-c‖≤δ) :
    ‖(x:ℂ)*u-c‖≤δ := by
  have hd := dot_ge_min_on_arc hl hr hu hc hs hcl hcr
  have he := norm_sub_sq x u c hu
  have hel := norm_sub_sq x l c hl
  have her := norm_sub_sq x r c hr
  have hlsq : ‖(x:ℂ)*l-c‖^2≤δ^2 := by nlinarith [norm_nonneg ((x:ℂ)*l-c)]
  have hrsq : ‖(x:ℂ)*r-c‖^2≤δ^2 := by nlinarith [norm_nonneg ((x:ℂ)*r-c)]
  have hm := mul_le_mul_of_nonneg_left hd hx
  rcases le_total (dot c l) (dot c r) with h|h
  · rw [min_eq_left h] at hm
    nlinarith [norm_nonneg ((x:ℂ)*u-c)]
  · rw [min_eq_right h] at hm
    nlinarith [norm_nonneg ((x:ℂ)*u-c)]

theorem polar_rectangle_disk {c l r u : ℂ} {a b x δ : ℝ}
    (hl : ‖l‖=1) (hr : ‖r‖=1) (hu : ‖u‖=1) (hc : 0<cross l r)
    (hs : InSector l r u) (hcl : 0≤dot c l) (hcr : 0≤dot c r)
    (ha : 0≤a) (hx : x∈Set.Icc a b) (hδ : 0≤δ)
    (haL : ‖(a:ℂ)*l-c‖≤δ) (haR : ‖(a:ℂ)*r-c‖≤δ)
    (hbL : ‖(b:ℂ)*l-c‖≤δ) (hbR : ‖(b:ℂ)*r-c‖≤δ) :
    ‖(x:ℂ)*u-c‖≤δ := by
  have hab : a≤b := hx.1.trans hx.2
  have h0 := direction_disk hl hr hu hc hs hcl hcr ha hδ haL haR
  have h1 := direction_disk hl hr hu hc hs hcl hcr (ha.trans hab) hδ hbL hbR
  rcases hab.eq_or_lt with he|hab
  · have hxa : x=a := le_antisymm (by simpa [←he] using hx.2) hx.1
    simpa only [hxa] using h0
  · let t := (x-a)/(b-a)
    have ht : t∈Set.Icc 0 1 :=
      ⟨div_nonneg (sub_nonneg.mpr hx.1) (sub_nonneg.mpr hab.le),
        (div_le_one (sub_pos.mpr hab)).mpr (by linarith [hx.2])⟩
    have he : (x:ℂ)*u-c=((1-t:ℝ):ℂ)*((a:ℂ)*u-c)+(t:ℂ)*((b:ℂ)*u-c) := by
      have hd : (b:ℂ)-(a:ℂ)≠0 := by exact_mod_cast (sub_pos.mpr hab).ne'
      dsimp [t]
      push_cast
      field_simp [hd]
      <;> ring
    rw [he]
    calc
      _ ≤ ‖((1-t:ℝ):ℂ)*((a:ℂ)*u-c)‖+‖(t:ℂ)*((b:ℂ)*u-c)‖ := norm_add_le _ _
      _ = (1-t)*‖(a:ℂ)*u-c‖+t*‖(b:ℂ)*u-c‖ := by
        simp only [norm_mul,Complex.norm_real,Real.norm_eq_abs,
          abs_of_nonneg ht.1,abs_of_nonneg (sub_nonneg.mpr ht.2)]
      _ ≤ (1-t)*δ+t*δ := add_le_add
        (mul_le_mul_of_nonneg_left h0 (sub_nonneg.mpr ht.2)) (mul_le_mul_of_nonneg_left h1 ht.1)
      _ = δ := by ring

end
end Erdos513.ArithmeticPairDisk
