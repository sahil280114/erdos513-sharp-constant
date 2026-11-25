/- Pointwise soundness of the exact annular-sector support formula.
Section 11, Hexagon2611.00583v1. Prepared with AI assistance. -/
import Erdos513.ArithmeticSectorSupportBasic

namespace Erdos513.ArithmeticSectorSupport
noncomputable section

theorem dot_conj (a b : ℂ) : dot (star a) (star b)=dot a b := by
  simp [dot_eq]
theorem cross_conj (a b : ℂ) : cross (star a) (star b)= -cross a b := by
  simp [cross_eq]
  ring

theorem inSector_conj (l r z : ℂ) : InSector (star r) (star l) (star z) ↔ InSector l r z := by
  simp only [InSector,cross_conj,cross_antisymm r z,cross_antisymm z l,neg_neg]
  exact and_comm

theorem inSector_mul {l r z : ℂ} (hz : InSector l r z) {a : ℝ} (ha : 0≤a) :
    InSector l r ((a:ℂ)*z) := by
  simp only [InSector,cross_ofReal_mul_right,cross_ofReal_mul_left]
  exact ⟨mul_nonneg ha hz.1,mul_nonneg ha hz.2⟩

theorem cone_decomposition {l r z : ℂ} (hcross : 0<cross l r) (hz : InSector l r z) :
    ∃ s t : ℝ, 0≤s ∧ 0≤t ∧ z=(s:ℂ)*l+(t:ℂ)*r := by
  refine ⟨cross z r/cross l r,cross l z/cross l r,
    div_nonneg hz.2 hcross.le,div_nonneg hz.1 hcross.le,?_⟩
  apply Complex.ext
  · simp only [Complex.add_re,Complex.mul_re,Complex.ofReal_re,Complex.ofReal_im,
      zero_mul,sub_zero]
    field_simp [hcross.ne']
    simp only [cross_eq]
    ring
  · simp only [Complex.add_im,Complex.mul_im,Complex.ofReal_re,Complex.ofReal_im,
      zero_mul,add_zero]
    field_simp [hcross.ne']
    simp only [cross_eq]
    ring

theorem lower_cross_nonpos {l r u : ℂ} (hl : ‖l‖=1) (hr : ‖r‖=1)
    (hcross : 0<cross l r) (hout : ¬InSector l r u)
    (ha : 0≤dot u l) (hab : dot u r≤dot u l) : cross l u≤0 := by
  by_contra hn
  have he : 0<cross l u := lt_of_not_ge hn
  have hc : cross u r<0 := by
    by_contra hn'
    exact hout ⟨he.le,le_of_not_gt hn'⟩
  have hd := dot_coordinates hl u r
  have ht := cross_coordinates hl u r
  have hunit := unit_dot_cross hl hr
  have hcos : dot l r≤1 := by simpa [hl,hr] using dot_le_norm l r
  have hcpos : 0<dot l r := by
    by_contra hn'
    have h0 := mul_nonneg hcross.le ha
    have h1 := mul_nonpos_of_nonpos_of_nonneg (le_of_not_gt hn') he.le
    linarith
  have h1 := mul_le_mul_of_nonneg_left hab hcpos.le
  have h2 := mul_lt_mul_of_pos_left hc hcross
  have h3 := mul_nonneg (sub_nonneg.mpr hcos) ha
  have h4 := congrArg (fun v : ℝ => dot u l*v) hunit
  rw [hd] at h1
  rw [ht] at h2
  nlinarith

theorem upper_cross_nonpos {l r u : ℂ} (hl : ‖l‖=1) (hr : ‖r‖=1)
    (hcross : 0<cross l r) (hout : ¬InSector l r u)
    (ha : 0≤dot u r) (hab : dot u l≤dot u r) : cross u r≤0 := by
  have hcross' : 0<cross (star r) (star l) := by
    simpa only [cross_conj,cross_antisymm r l,neg_neg] using hcross
  have hout' : ¬InSector (star r) (star l) (star u) := by
    simpa only [inSector_conj] using hout
  have hh := lower_cross_nonpos (by simpa using hr) (by simpa using hl) hcross' hout'
    (by simpa only [dot_conj] using ha) (by simpa only [dot_conj] using hab)
  simpa only [cross_conj,cross_antisymm r u,neg_neg] using hh

theorem dot_le_left_norm {l u z : ℂ} (hl : ‖l‖=1)
    (ha : 0≤dot u l) (hu : cross l u≤0) (hz : 0≤cross l z) :
    dot u z≤dot u l*‖z‖ := by
  have hd := dot_coordinates hl u z
  have hp := mul_nonpos_of_nonpos_of_nonneg hu hz
  have hn : dot l z≤‖z‖ := by simpa [hl] using dot_le_norm l z
  have hm := mul_le_mul_of_nonneg_left hn ha
  linarith

theorem dot_le_right_norm {r u z : ℂ} (hr : ‖r‖=1)
    (ha : 0≤dot u r) (hu : cross u r≤0) (hz : 0≤cross z r) :
    dot u z≤dot u r*‖z‖ := by
  have hh := dot_le_left_norm (l := star r) (u := star u) (z := star z)
    (by simpa using hr) (by simpa only [dot_conj] using ha)
    (by simpa only [cross_conj,cross_antisymm r u,neg_neg] using hu)
    (by simpa only [cross_conj,cross_antisymm r z,neg_neg] using hz)
  simpa only [dot_conj,norm_star] using hh

theorem outside_dot_le_norm_mul_max {l r u z : ℂ} (hl : ‖l‖=1) (hr : ‖r‖=1)
    (hcross : 0<cross l r) (hout : ¬InSector l r u) (hz : InSector l r z) :
    dot u z≤max (dot u l) (dot u r)*‖z‖ := by
  let p := max (dot u l) (dot u r)
  by_cases hp : 0≤p
  · rcases le_total (dot u r) (dot u l) with hab | hab
    · have hpa : p=dot u l := max_eq_left hab
      rw [hpa] at hp
      rw [max_eq_left hab]
      exact dot_le_left_norm hl hp (lower_cross_nonpos hl hr hcross hout hp hab) hz.1
    · have hpb : p=dot u r := max_eq_right hab
      rw [hpb] at hp
      rw [max_eq_right hab]
      exact dot_le_right_norm hr hp (upper_cross_nonpos hl hr hcross hout hp hab) hz.2
  · obtain ⟨s,t,hs,ht,he⟩ := cone_decomposition hcross hz
    have hnorm : ‖z‖≤s+t := by
      rw [he]
      calc
        _ ≤ ‖(s:ℂ)*l‖+‖(t:ℂ)*r‖ := norm_add_le _ _
        _ = s+t := by simp [norm_mul,hl,hr,Complex.norm_real,Real.norm_eq_abs,
          abs_of_nonneg hs,abs_of_nonneg ht]
    have hd : dot u z=s*dot u l+t*dot u r := by
      rw [he,dot_eq]
      simp [Complex.mul_re,Complex.mul_im,dot_eq]
      ring
    have h1 := mul_le_mul_of_nonneg_left (le_max_left (dot u l) (dot u r)) hs
    have h2 := mul_le_mul_of_nonneg_left (le_max_right (dot u l) (dot u r)) ht
    have h3 := mul_le_mul_of_nonpos_left hnorm (le_of_not_ge hp)
    dsimp [p] at h3
    nlinarith

/-- The explicit support majorizes every actual point of the annular sector. -/
theorem point_le_support {ρ : ℝ} {l r u z : ℂ}
    (hl : ‖l‖=1) (hr : ‖r‖=1) (hcross : 0<cross l r)
    (hz : Sector ρ l r z) : dot u z≤support ρ l r u := by
  unfold support
  by_cases hu : InSector l r u
  · rw [if_pos hu]
    exact (dot_le_norm u z).trans (by nlinarith [norm_nonneg u,hz.2.1])
  · rw [if_neg hu]
    dsimp only
    by_cases hp : 0≤max (dot u l) (dot u r)
    · rw [if_pos hp]
      have h := outside_dot_le_norm_mul_max hl hr hcross hu hz.2.2
      have h1 := mul_le_mul_of_nonneg_left hz.2.1 hp
      simpa only [mul_one] using h.trans h1
    · rw [if_neg hp]
      have h := outside_dot_le_norm_mul_max hl hr hcross hu hz.2.2
      have h1 := mul_le_mul_of_nonpos_left hz.1 (le_of_not_ge hp)
      nlinarith

end
end Erdos513.ArithmeticSectorSupport
