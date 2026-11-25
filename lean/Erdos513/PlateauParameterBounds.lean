/- Exact parameter restrictions used by the Section 6 plateau exclusion.
Source: Howe--Huffman--Kohlmeyer--Kruer, Hexagon2611.00583v1.
Prepared with AI assistance. -/
import Erdos513.PlateauSchur

namespace Erdos513.PlateauParameterBounds

open PlateauP
noncomputable section

def ell : ℝ := 343889/1214100

theorem ell_pos : 0<ell := by norm_num [ell]
theorem ell_gt_cutoff : cutoff<ell := by norm_num [ell,cutoff]
theorem ell_eq : ell=a0-r0 := by
  norm_num [ell,a0,r0,s0,schurL,cap]

theorem c_bounds {c : ℝ} (hxi : (xi c)^2 ≤ 1) : -2*a0+ell ≤ c ∧ c ≤ -ell := by
  have h := abs_le.mp ((sq_le_one_iff_abs_le_one _).mp hxi)
  norm_num [xi,r0,s0,schurL,a0,cap] at h
  norm_num [ell,a0,cap]
  constructor <;> linarith [h.1,h.2]

theorem c_mem_certificate_domain {c : ℝ} (hxi : (xi c)^2 ≤ 1) : -1 ≤ c ∧ c ≤ 0 := by
  obtain ⟨h0,h1⟩ := c_bounds hxi
  norm_num [ell,a0,cap] at h0 h1
  constructor <;> linarith

theorem c_sq_ge {c : ℝ} (hxi : (xi c)^2 ≤ 1) : ell^2 ≤ c^2 := by
  have h := (c_bounds hxi).2
  nlinarith [ell_pos,sq_nonneg (c+ell)]

/-- The explicit upper bound x<.91 follows directly from the two anchor
energy bound and the Schur lower bound on the magnitude of c. -/
theorem x_lt_upper {x c : ℝ} (hx : 0<x) (hxi : (xi c)^2 ≤ 1)
    (henergy : x^2+c^2/x^2 ≤ cap^2-2) : x<91/100 := by
  have hx2 : 0<x^2 := sq_pos_of_pos hx
  have he : x^4+c^2 ≤ (cap^2-2)*x^2 := by
    have h := (div_le_iff₀ hx2).mp (show c^2/x^2 ≤ cap^2-2-x^2 by linarith)
    nlinarith
  have hc := c_sq_ge hxi
  by_contra hn
  have hxl : (91/100:ℝ) ≤ x := le_of_not_gt hn
  have hx2l : (91/100:ℝ)^2 ≤ x^2 := (sq_le_sq₀ (by norm_num) hx.le).mpr hxl
  norm_num [cap,ell] at he hc
  nlinarith [sq_nonneg (x^2-(91/100:ℝ)^2)]

theorem beta_lt_upper {β : ℝ} (hβ : 0 ≤ β) (henergy : 2+β^2 ≤ cap^2) :
    β<97/100 := by
  norm_num [cap] at henergy
  nlinarith

end
end Erdos513.PlateauParameterBounds
