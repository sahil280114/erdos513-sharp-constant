/- Exact monotonicity of the scalar radial tests in Section 6 of
Hexagon2611.00583v1. Prepared with AI assistance. -/
import Erdos513.PlateauParameterBounds
import Erdos513.PlateauTailEnergy

namespace Erdos513.PlateauRadialMonotonicity

open PlateauP PlateauParameterBounds
noncomputable section

def energy (p c u : ℝ) : ℝ := cap^2-2-p-c^2/p-u^2/p^2

theorem energy_at_square (x c u : ℝ) :
    energy (x^2) c u=PlateauTailEnergy.remainder cap x c u := by
  unfold energy PlateauTailEnergy.remainder
  congr 1
  ring

theorem energy_at_cutoff (c u : ℝ) : energy cutoff c u=PlateauP.remainder c u := rfl

theorem radial_pair_mono {p P c : ℝ} (hp : 0<p) (hpP : p ≤ P) (hc : P^2 ≤ c^2) :
    P+c^2/P ≤ p+c^2/p := by
  have hP := hp.trans_le hpP
  have he (t : ℝ) (ht : t ≠ 0) : t+c^2/t=(t^2+c^2)/t := by field_simp
  rw [he P hP.ne',he p hp.ne',div_le_div_iff₀ hP hp]
  have hpc : p*P ≤ c^2 :=
    (mul_le_mul_of_nonneg_right hpP hP.le).trans (by nlinarith [hc])
  nlinarith [mul_nonneg (sub_nonneg.mpr hpP) (sub_nonneg.mpr hpc)]

theorem energy_mono {p P c u : ℝ} (hp : 0<p) (hpP : p ≤ P) (hc : P^2 ≤ c^2) :
    energy p c u ≤ energy P c u := by
  have h := radial_pair_mono hp hpP hc
  have hP := hp.trans_le hpP
  have hsq : p^2 ≤ P^2 := (sq_le_sq₀ hp.le hP.le).mpr hpP
  have hu : u^2/P^2 ≤ u^2/p^2 := div_le_div_of_nonneg_left (sq_nonneg u)
    (sq_pos_of_pos hp) hsq
  unfold energy
  linarith

theorem energy_le_cutoff {p c u : ℝ} (hp : 0<p) (hpP : p ≤ cutoff)
    (hxi : (xi c)^2 ≤ 1) : energy p c u ≤ PlateauP.remainder c u := by
  apply energy_mono hp hpP
  exact ((sq_le_sq₀ cutoff_pos.le ell_pos.le).mpr ell_gt_cutoff.le).trans (c_sq_ge hxi)

theorem geometric_mono {p P : ℝ} (hp0 : 0 ≤ p) (hpP : p ≤ P) (hP1 : P<1) :
    p^3/(1-p) ≤ P^3/(1-P) := by
  have hP0 := hp0.trans hpP
  have hp1 := hpP.trans_lt hP1
  apply (div_le_div_iff₀ (sub_pos.mpr hp1) (sub_pos.mpr hP1)).mpr
  have hpow : p^3 ≤ P^3 := pow_le_pow_left₀ hp0 hpP 3
  exact (mul_le_mul_of_nonneg_right hpow (sub_pos.mpr hP1).le).trans
    (mul_le_mul_of_nonneg_left (by linarith) (pow_nonneg hP0 3))

theorem tail_square_le_cutoff {p c u : ℝ} (hp : 0<p) (hpP : p ≤ cutoff)
    (hxi : (xi c)^2 ≤ 1) (he : 0 ≤ energy p c u) :
    energy p c u*(p^3/(1-p)) ≤ cutoff^3*PlateauP.remainder c u/(1-cutoff) := by
  have hR := energy_le_cutoff (u:=u) hp hpP hxi
  have hP := geometric_mono hp.le hpP cutoff_lt_one
  have hp1 := hpP.trans_lt cutoff_lt_one
  have hg0 : 0 ≤ p^3/(1-p) := div_nonneg (pow_nonneg hp.le _) (sub_pos.mpr hp1).le
  calc
    _ ≤ PlateauP.remainder c u*(cutoff^3/(1-cutoff)) :=
      mul_le_mul hR hP hg0 (he.trans hR)
    _ = _ := by ring

end
end Erdos513.PlateauRadialMonotonicity
