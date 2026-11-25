/- Attainment, convexity and sharp Lipschitz continuity of annular support.
Section 11, Hexagon2611.00583v1. Prepared with AI assistance. -/
import Erdos513.ArithmeticSectorGeometry
import Mathlib.Analysis.Convex.Function

namespace Erdos513.ArithmeticSectorSupport
noncomputable section

theorem left_mem_sector {ρ : ℝ} {l r : ℂ} (hρ : ρ≤1)
    (hl : ‖l‖=1) (hcross : 0≤cross l r) : Sector ρ l r l := by
  exact ⟨by simpa [hl] using hρ,by simp [hl],by simp [InSector,hcross]⟩

theorem right_mem_sector {ρ : ℝ} {l r : ℂ} (hρ : ρ≤1)
    (hr : ‖r‖=1) (hcross : 0≤cross l r) : Sector ρ l r r := by
  exact ⟨by simpa [hr] using hρ,by simp [hr],by simp [InSector,hcross]⟩

theorem scaled_unit_mem {ρ a : ℝ} {l r z : ℂ} (hρ : 0≤ρ)
    (ha : a∈Set.Icc ρ 1) (hz : ‖z‖=1) (hin : InSector l r z) :
    Sector ρ l r ((a:ℂ)*z) := by
  have ha0 : 0≤a := hρ.trans ha.1
  have hn : ‖(a:ℂ)*z‖=a := by simp [norm_mul,hz,abs_of_nonneg ha0]
  refine ⟨?_,?_,inSector_mul hin ha0⟩
  · rw [hn]
    exact ha.1
  · rw [hn]
    exact ha.2

theorem normalized_mem {ρ : ℝ} {l r u : ℂ} (hρ : ρ≤1)
    (hu : u≠0) (hin : InSector l r u) :
    Sector ρ l r (((‖u‖⁻¹:ℝ):ℂ)*u) := by
  have hn : 0<‖u‖ := norm_pos_iff.mpr hu
  have he : ‖((‖u‖⁻¹:ℝ):ℂ)*u‖=1 := by
    simp [norm_mul,abs_of_nonneg (inv_nonneg.mpr hn.le),hn.ne']
  refine ⟨?_,?_,inSector_mul hin (inv_nonneg.mpr hn.le)⟩
  · rw [he]
    exact hρ
  · rw [he]

/-- The piecewise formula is attained by an actual point of its sector. -/
theorem exists_attaining {ρ : ℝ} {l r : ℂ} (hρ : ρ∈Set.Icc 0 1)
    (hl : ‖l‖=1) (hr : ‖r‖=1) (hcross : 0≤cross l r) (u : ℂ) :
    ∃ z : ℂ, Sector ρ l r z ∧ dot u z=support ρ l r u := by
  by_cases hin : InSector l r u
  · by_cases hu : u=0
    · refine ⟨l,left_mem_sector hρ.2 hl hcross,?_⟩
      simp [support,hin,hu,dot_eq]
    · refine ⟨((‖u‖⁻¹:ℝ):ℂ)*u,normalized_mem hρ.2 hu hin,?_⟩
      rw [support,if_pos hin,dot_ofReal_mul_right,dot_self]
      field_simp
  · have hleft := left_mem_sector hρ.2 hl hcross
    have hright := right_mem_sector hρ.2 hr hcross
    rcases le_total (dot u r) (dot u l) with hab | hab
    · by_cases hp : 0≤dot u l
      · refine ⟨l,hleft,?_⟩
        simp [support,hin,max_eq_left hab,hp]
      · refine ⟨(ρ:ℂ)*l,scaled_unit_mem hρ.1 ⟨le_rfl,hρ.2⟩ hl hleft.2.2,?_⟩
        simp [support,hin,max_eq_left hab,hp,dot_ofReal_mul_right]
    · by_cases hp : 0≤dot u r
      · refine ⟨r,hright,?_⟩
        simp [support,hin,max_eq_right hab,hp]
      · refine ⟨(ρ:ℂ)*r,scaled_unit_mem hρ.1 ⟨le_rfl,hρ.2⟩ hr hright.2.2,?_⟩
        simp [support,hin,max_eq_right hab,hp,dot_ofReal_mul_right]

theorem convexOn_support {ρ : ℝ} {l r : ℂ} (hρ : ρ∈Set.Icc 0 1)
    (hl : ‖l‖=1) (hr : ‖r‖=1) (hcross : 0<cross l r) :
    ConvexOn ℝ Set.univ (support ρ l r) := by
  refine ⟨convex_univ,?_⟩
  intro u hu v hv a b ha hb hab
  obtain ⟨z,hz,he⟩ := exists_attaining hρ hl hr hcross.le (a • u+b • v)
  rw [← he]
  change dot ((a:ℂ)*u+(b:ℂ)*v) z≤a*support ρ l r u+b*support ρ l r v
  rw [dot_add_left,dot_ofReal_mul_left,dot_ofReal_mul_left]
  exact add_le_add (mul_le_mul_of_nonneg_left (point_le_support hl hr hcross hz) ha)
    (mul_le_mul_of_nonneg_left (point_le_support hl hr hcross hz) hb)

theorem support_sub_le {ρ : ℝ} {l r : ℂ} (hρ : ρ∈Set.Icc 0 1)
    (hl : ‖l‖=1) (hr : ‖r‖=1) (hcross : 0<cross l r) (u v : ℂ) :
    support ρ l r u-support ρ l r v≤‖u-v‖ := by
  obtain ⟨z,hz,he⟩ := exists_attaining hρ hl hr hcross.le u
  have hv := point_le_support (u := v) hl hr hcross hz
  have hd := dot_sub_left u v z
  have hn := dot_le_norm (u-v) z
  have hnorm := mul_le_mul_of_nonneg_left hz.2.1 (norm_nonneg (u-v))
  nlinarith

theorem abs_support_sub_le {ρ : ℝ} {l r : ℂ} (hρ : ρ∈Set.Icc 0 1)
    (hl : ‖l‖=1) (hr : ‖r‖=1) (hcross : 0<cross l r) (u v : ℂ) :
    |support ρ l r u-support ρ l r v|≤‖u-v‖ := by
  apply abs_le.mpr
  have h0 := support_sub_le hρ hl hr hcross u v
  have h1 := support_sub_le hρ hl hr hcross v u
  rw [norm_sub_rev v u] at h1
  exact ⟨by linarith,h0⟩

theorem lipschitz_support {ρ : ℝ} {l r : ℂ} (hρ : ρ∈Set.Icc 0 1)
    (hl : ‖l‖=1) (hr : ‖r‖=1) (hcross : 0<cross l r) :
    LipschitzWith 1 (support ρ l r) := by
  rw [lipschitzWith_iff_dist_le_mul]
  intro u v
  simpa [Real.dist_eq,dist_eq_norm] using abs_support_sub_le hρ hl hr hcross u v

end
end Erdos513.ArithmeticSectorSupport
