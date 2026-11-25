/- Actual analytic bounds for the shared deeper-circle window rows.
Section 11, Howe--Huffman--Kohlmeyer--Kruer, Hexagon 2611.00583v1.
Prepared with AI assistance. -/
import Erdos513.ArithmeticWindowRows
import Erdos513.ArithmeticA1Analytic

namespace Erdos513.ArithmeticWindowAnalytic
open ArithmeticRows ArithmeticSectorSupport ArithmeticWindow ArithmeticWindow.Window
open ArithmeticWindowRows
open CurvatureProfiles CurvatureSymmetric CurvatureProductSectors
open scoped BigOperators
noncomputable section

theorem norm_normalized_le {p : Window} (hp : Geometry p) {w : Curvatures}
    (hw : boundedBy w (p.radius:ℝ)) (k : ℤ) (n : ℕ) :
    ‖normalizedOutward w k (p.radius:ℝ) n‖≤1 := by
  rw [normalizedOutward,norm_scale hp.radius_pos]
  exact (div_le_one (pow_pos hp.radius_pos _)).mpr
    (norm_outwardMean_le hp.radius_pos.le hw k n)

theorem real_pair_lower {p : Window} (hp : Geometry p) {w : Curvatures}
    (hw : boundedBy w (p.radius:ℝ)) (hlo : ∀ j,(p.floor:ℝ)≤‖w j‖)
    (hphase : ∀ j,∃ t : ℝ,t∈Set.Icc (p.phaseLower:ℝ) (p.phaseUpper:ℝ) ∧
      w j=(‖w j‖:ℂ)*(chi t)^2)
    (k : ℤ) (M : ℕ → ℤ → ℂ) (σ : ℕ → ℝ) (x t : ℝ) (n : ℕ) (hn : 2≤n) :
    -adverse p M σ x t n≤
      (normalizedOutward w k (p.radius:ℝ) (n-1)*correctedFactor p M σ x t n).re := by
  by_cases hs : n≤p.sectorN
  · have hsector := phase_window_sector hp.phaseLower_nonneg hp.phaseUpper_le_one hphase
    have hdegree := triangular_mono (show n-1≤p.sectorN-1 by omega)
    have hc (j : ℕ) (hj : 1≤j) (hjt : j≤Theta.triangular (n-1)) :=
      hp.cross_pos j hj (hjt.trans hdegree)
    have h := normalizedOutward_support hp.floor_pos.le hp.radius_pos hlo hw
      (by simp [norm_pow]) (by simp [norm_pow]) hsector k (n-1) (by omega)
      hc (-star (correctedFactor p M σ x t n))
    rw [adverse_dot,ray_power _ n (by omega),ray_power _ n (by omega)] at h
    simpa only [adverse,if_pos hs,innerRadius,leftRay,rightRay,neg_neg] using neg_le_neg h
  · have hnK : ¬(2≤n ∧ n≤p.depth) := by have := hp.depth_le_sector; omega
    have hc := norm_normalized_le hp hw k (n-1)
    have h := ArithmeticA1Analytic.real_pair_lower hc (D := correctedFactor p M σ x t n)
    simpa [adverse,hs,correctedFactor,correctionMass,hnK,norm_mul,norm_pow] using h

theorem norm_virtual_sub_polynomial_le {p : Window} (hp : Geometry p) {w : Curvatures}
    (hw : boundedBy w (p.radius:ℝ)) (k : ℤ) {x : ℝ} (hx : x∈Set.Icc 0 (p.radius:ℝ))
    {ξ z : ℂ} (hξ : ‖ξ‖=1) (hz : ‖z‖=1) (hu : w (k-1)=(x:ℂ)*ξ^2)
    (g : ℕ) (hg : g<p.groups) :
    ‖virtualSymmetric w k ξ (p.radius:ℝ) (groupDepth g) z-
      polynomial p (actualCoefficients p w k ξ) x g z‖≤tail p := by
  have hR0 : (p.radius:ℂ)≠0 := by exact_mod_cast hp.radius_pos.ne'
  have hz0 : z≠0 := norm_ne_zero_iff.mp (by rw [hz]; norm_num)
  rw [polynomial_eq_truncation p w k x ξ z hR0 hz0 g hg]
  convert CurvatureVirtualTail.norm_virtual_sub_truncation_le hp.radius_pos hp.radius_lt_one
    hw k hx hξ hz hu p.length p.depth (groupDepth g) (groupDepth_le hg) (by simp [length]) using 1
  <;> push_cast <;> rfl

def penalty (p : Window) (w : Curvatures) (k : ℤ) (g : ℕ) : ℝ :=
  if corrected g then cap*(normalizedOutward w k (p.radius:ℝ) (groupDepth g-1)*
    direction p (groupDepth g)).re-cap else 0

theorem corrected_row_le_cap {p : Window} (hp : Geometry p) {w : Curvatures}
    (hw : boundedBy w (p.radius:ℝ)) (hlo : ∀ j,(p.floor:ℝ)≤‖w j‖)
    (hphase : ∀ j,∃ t : ℝ,t∈Set.Icc (p.phaseLower:ℝ) (p.phaseUpper:ℝ) ∧
      w j=(‖w j‖:ℂ)*(chi t)^2)
    (hcap : ∀ j θ, ‖profile w j θ‖≤cap) (k : ℤ)
    {ξ z η : ℂ} (hξ : ‖ξ‖=1) (hz : ‖z‖=1) (hη : ‖η‖=1)
    (g : ℕ) (hg : g<p.groups) :
    (star η*virtualSymmetric w k ξ (p.radius:ℝ) (groupDepth g) z).re-
      penalty p w k g≤cap := by
  have hh := Complex.re_le_norm
    (star η*virtualSymmetric w k ξ (p.radius:ℝ) (groupDepth g) z)
  rw [norm_mul,norm_star,hη,one_mul] at hh
  by_cases hc : corrected g
  · have hd := corrected_depth hc
    have hdk := groupDepth_le hg
    have hds := hdk.trans hp.depth_le_sector
    have hs := phase_window_sector hp.phaseLower_nonneg hp.phaseUpper_le_one hphase
    have hcross (j : ℕ) (hj : 1≤j) (hjt : j≤Theta.triangular (groupDepth g-1)) :=
      hp.cross_pos j hj (hjt.trans (triangular_mono (by omega)))
    have hdepth := hp.strong_depth (groupDepth g) hd hdk
    have he : groupDepth g-1+1=groupDepth g := by omega
    have h := CurvatureCorrectedVirtual.norm_virtualSymmetric_le_corrected
      hp.floor_pos hp.radius_pos hp.radius_lt_one hlo hw
      (by simp [norm_pow]) (by simp [norm_pow]) hs hcap k (groupDepth g-1)
      (by omega) hcross (by simpa only [he] using hdepth) hξ hz
    rw [he,ray_power _ (groupDepth g) (by omega),ray_power _ (groupDepth g) (by omega),
      linearMajorant_eq_pair] at h
    change ‖virtualSymmetric w k ξ (p.radius:ℝ) (groupDepth g) z‖≤
      cap*(normalizedOutward w k (p.radius:ℝ) (groupDepth g-1)*direction p (groupDepth g)).re at h
    rw [penalty,if_pos hc]
    linarith
  · rw [penalty,if_neg hc,sub_zero]
    exact hh.trans (norm_virtualSymmetric_le hp.radius_pos hp.radius_lt_one hw hcap k
      (groupDepth g) hξ hz)

theorem corrected_average_le {p : Window} (hp : Geometry p) {w : Curvatures}
    (hw : boundedBy w (p.radius:ℝ)) (hlo : ∀ j,(p.floor:ℝ)≤‖w j‖)
    (hphase : ∀ j,∃ t : ℝ,t∈Set.Icc (p.phaseLower:ℝ) (p.phaseUpper:ℝ) ∧
      w j=(‖w j‖:ℂ)*(chi t)^2)
    (hcap : ∀ j θ, ‖profile w j θ‖≤cap) (k : ℤ)
    {x t : ℝ} (hx : x∈Set.Icc 0 (p.radius:ℝ))
    (hu : w (k-1)=(x:ℂ)*(chi t)^2) (rows : List Row) (hr : Valid p rows) :
    ArithmeticRows.average rows (fun r =>
      (star (sample r.direction)*polynomial p (actualCoefficients p w k (chi t)) x
        r.group (sample r.point)).re-penalty p w k r.group)≤cap+tail p := by
  apply ArithmeticRows.average_le rows hr.1
  intro r hmem
  have he := norm_virtual_sub_polynomial_le hp hw k hx (norm_chi t)
    (norm_sample r.point) hu r.group (hr.2 r hmem)
  have hd := Complex.re_le_norm (star (sample r.direction)*
    (polynomial p (actualCoefficients p w k (chi t)) x r.group (sample r.point)-
      virtualSymmetric w k (chi t) (p.radius:ℝ) (groupDepth r.group) (sample r.point)))
  simp only [norm_mul,norm_star,norm_sample,one_mul] at hd
  rw [norm_sub_rev] at he
  rw [mul_sub,Complex.sub_re] at hd
  have hc := corrected_row_le_cap hp hw hlo hphase hcap k (norm_chi t)
    (norm_sample r.point) (norm_sample r.direction) r.group (hr.2 r hmem)
  linarith

end
end Erdos513.ArithmeticWindowAnalytic
