import Erdos513.Certificates.SpectralFiniteIdentity

/-! Positive definiteness for the actual convergent infinite spectral sums.
The finite graph is evaluated with the true omitted tails, whose coordinate
bounds were proved in RawSpectral. No unproved analytic error premise remains.
The Fourier representation of the cyclic perturbation energy is separate. -/

set_option maxHeartbeats 0
set_option maxRecDepth 100000

namespace Erdos513.Certificates.Spectral
open Erdos513.Certificates.IntervalKernel Erdos513.SpectralFormulas

noncomputable section

def finiteInputRaw (env : ℕ → ℝ) (y : ℝ) (offset : ℕ) : Raw :=
  {
    H := Erdos513.RawSpectral.finitePart .H (inputCurvature env) (env 2) y + ⟨env (offset+0),env (offset+1)⟩
    Hp := Erdos513.RawSpectral.finitePart .Hp (inputCurvature env) (env 2) y + ⟨env (offset+2),env (offset+3)⟩
    U := Erdos513.RawSpectral.finitePart .U (inputCurvature env) (env 2) y + ⟨env (offset+4),env (offset+5)⟩
    V := Erdos513.RawSpectral.finitePart .V (inputCurvature env) (env 2) y + ⟨env (offset+6),env (offset+7)⟩
    Up := Erdos513.RawSpectral.finitePart .Up (inputCurvature env) (env 2) y + ⟨env (offset+8),env (offset+9)⟩
    Vp := Erdos513.RawSpectral.finitePart .Vp (inputCurvature env) (env 2) y + ⟨env (offset+10),env (offset+11)⟩
    Zraw := Erdos513.RawSpectral.finitePart .Zraw (inputCurvature env) (env 2) y + ⟨env (offset+12),env (offset+13)⟩
  }

def fullRaw (w : ℂ) (X y : ℝ) : Raw :=
  {
    H := Erdos513.RawSpectral.full .H w X y
    Hp := Erdos513.RawSpectral.full .Hp w X y
    U := Erdos513.RawSpectral.full .U w X y
    V := Erdos513.RawSpectral.full .V w X y
    Up := Erdos513.RawSpectral.full .Up w X y
    Vp := Erdos513.RawSpectral.full .Vp w X y
    Zraw := Erdos513.RawSpectral.full .Zraw w X y
  }

theorem graph_zero_raw_eq_finite (env : ℕ → ℝ) :
    graphZeroRaw env = finiteInputRaw env 1 4 := by
  ext <;> apply Complex.ext <;> simp only [graphZeroRaw, finiteInputRaw, Complex.add_re, Complex.add_im, Nat.reduceAdd,
    graph_node_506, graph_node_505, graph_finite_zero_H_re, graph_node_508, graph_node_507, graph_finite_zero_H_im, graph_node_510, graph_node_509, graph_finite_zero_Hp_re, graph_node_512, graph_node_511, graph_finite_zero_Hp_im, graph_node_1159, graph_node_1158, graph_finite_zero_U_re, graph_node_1161, graph_node_1160, graph_finite_zero_U_im, graph_node_1163, graph_node_1162, graph_finite_zero_V_re, graph_node_1165, graph_node_1164, graph_finite_zero_V_im, graph_node_1167, graph_node_1166, graph_finite_zero_Up_re, graph_node_1169, graph_node_1168, graph_finite_zero_Up_im, graph_node_1171, graph_node_1170, graph_finite_zero_Vp_re, graph_node_1173, graph_node_1172, graph_finite_zero_Vp_im, graph_node_1175, graph_node_1174, graph_finite_zero_Zraw_re, graph_node_1177, graph_node_1176, graph_finite_zero_Zraw_im]

theorem graph_interior_raw_eq_finite (env : ℕ → ℝ) :
    graphInteriorRaw env = finiteInputRaw env (env 3) 18 := by
  ext <;> apply Complex.ext <;> simp only [graphInteriorRaw, finiteInputRaw, Complex.add_re, Complex.add_im, Nat.reduceAdd,
    graph_node_1537, graph_node_1536, graph_finite_interior_H_re, graph_node_1539, graph_node_1538, graph_finite_interior_H_im, graph_node_1541, graph_node_1540, graph_finite_interior_Hp_re, graph_node_1543, graph_node_1542, graph_finite_interior_Hp_im, graph_node_1834, graph_node_1833, graph_finite_interior_U_re, graph_node_1836, graph_node_1835, graph_finite_interior_U_im, graph_node_1838, graph_node_1837, graph_finite_interior_V_re, graph_node_1840, graph_node_1839, graph_finite_interior_V_im, graph_node_1842, graph_node_1841, graph_finite_interior_Up_re, graph_node_1844, graph_node_1843, graph_finite_interior_Up_im, graph_node_1846, graph_node_1845, graph_finite_interior_Vp_re, graph_node_1848, graph_node_1847, graph_finite_interior_Vp_im, graph_node_1850, graph_node_1849, graph_finite_interior_Zraw_re, graph_node_1852, graph_node_1851, graph_finite_interior_Zraw_im]

def actualNoise (w : ℂ) (X y : ℝ) : ℕ → ℝ
  | 0 => (Erdos513.RawSpectral.error .H w X 1).re
  | 1 => (Erdos513.RawSpectral.error .H w X 1).im
  | 2 => (Erdos513.RawSpectral.error .Hp w X 1).re
  | 3 => (Erdos513.RawSpectral.error .Hp w X 1).im
  | 4 => (Erdos513.RawSpectral.error .U w X 1).re
  | 5 => (Erdos513.RawSpectral.error .U w X 1).im
  | 6 => (Erdos513.RawSpectral.error .V w X 1).re
  | 7 => (Erdos513.RawSpectral.error .V w X 1).im
  | 8 => (Erdos513.RawSpectral.error .Up w X 1).re
  | 9 => (Erdos513.RawSpectral.error .Up w X 1).im
  | 10 => (Erdos513.RawSpectral.error .Vp w X 1).re
  | 11 => (Erdos513.RawSpectral.error .Vp w X 1).im
  | 12 => (Erdos513.RawSpectral.error .Zraw w X 1).re
  | 13 => (Erdos513.RawSpectral.error .Zraw w X 1).im
  | 14 => (Erdos513.RawSpectral.error .H w X y).re
  | 15 => (Erdos513.RawSpectral.error .H w X y).im
  | 16 => (Erdos513.RawSpectral.error .Hp w X y).re
  | 17 => (Erdos513.RawSpectral.error .Hp w X y).im
  | 18 => (Erdos513.RawSpectral.error .U w X y).re
  | 19 => (Erdos513.RawSpectral.error .U w X y).im
  | 20 => (Erdos513.RawSpectral.error .V w X y).re
  | 21 => (Erdos513.RawSpectral.error .V w X y).im
  | 22 => (Erdos513.RawSpectral.error .Up w X y).re
  | 23 => (Erdos513.RawSpectral.error .Up w X y).im
  | 24 => (Erdos513.RawSpectral.error .Vp w X y).re
  | 25 => (Erdos513.RawSpectral.error .Vp w X y).im
  | 26 => (Erdos513.RawSpectral.error .Zraw w X y).re
  | 27 => (Erdos513.RawSpectral.error .Zraw w X y).im
  | _ => 0

theorem actualNoise_bound {w : ℂ} {X y : ℝ}
    (hw : ‖w‖ ≤ Erdos513.SpectralTail.radius)
    (hX : X ∈ Set.Icc (-1:ℝ) 1) (hy : y ∈ Set.Icc (0:ℝ) 1) :
    ∀ j < 28, |actualNoise w X y j| ≤ (1/10^12:ℝ) := by
  intro j hj
  interval_cases j
  · exact (Erdos513.RawSpectral.error_coordinates .H hw hX (by norm_num : (1:ℝ) ∈ Set.Icc (0:ℝ) 1)).1.le
  · exact (Erdos513.RawSpectral.error_coordinates .H hw hX (by norm_num : (1:ℝ) ∈ Set.Icc (0:ℝ) 1)).2.le
  · exact (Erdos513.RawSpectral.error_coordinates .Hp hw hX (by norm_num : (1:ℝ) ∈ Set.Icc (0:ℝ) 1)).1.le
  · exact (Erdos513.RawSpectral.error_coordinates .Hp hw hX (by norm_num : (1:ℝ) ∈ Set.Icc (0:ℝ) 1)).2.le
  · exact (Erdos513.RawSpectral.error_coordinates .U hw hX (by norm_num : (1:ℝ) ∈ Set.Icc (0:ℝ) 1)).1.le
  · exact (Erdos513.RawSpectral.error_coordinates .U hw hX (by norm_num : (1:ℝ) ∈ Set.Icc (0:ℝ) 1)).2.le
  · exact (Erdos513.RawSpectral.error_coordinates .V hw hX (by norm_num : (1:ℝ) ∈ Set.Icc (0:ℝ) 1)).1.le
  · exact (Erdos513.RawSpectral.error_coordinates .V hw hX (by norm_num : (1:ℝ) ∈ Set.Icc (0:ℝ) 1)).2.le
  · exact (Erdos513.RawSpectral.error_coordinates .Up hw hX (by norm_num : (1:ℝ) ∈ Set.Icc (0:ℝ) 1)).1.le
  · exact (Erdos513.RawSpectral.error_coordinates .Up hw hX (by norm_num : (1:ℝ) ∈ Set.Icc (0:ℝ) 1)).2.le
  · exact (Erdos513.RawSpectral.error_coordinates .Vp hw hX (by norm_num : (1:ℝ) ∈ Set.Icc (0:ℝ) 1)).1.le
  · exact (Erdos513.RawSpectral.error_coordinates .Vp hw hX (by norm_num : (1:ℝ) ∈ Set.Icc (0:ℝ) 1)).2.le
  · exact (Erdos513.RawSpectral.error_coordinates .Zraw hw hX (by norm_num : (1:ℝ) ∈ Set.Icc (0:ℝ) 1)).1.le
  · exact (Erdos513.RawSpectral.error_coordinates .Zraw hw hX (by norm_num : (1:ℝ) ∈ Set.Icc (0:ℝ) 1)).2.le
  · exact (Erdos513.RawSpectral.error_coordinates .H hw hX hy).1.le
  · exact (Erdos513.RawSpectral.error_coordinates .H hw hX hy).2.le
  · exact (Erdos513.RawSpectral.error_coordinates .Hp hw hX hy).1.le
  · exact (Erdos513.RawSpectral.error_coordinates .Hp hw hX hy).2.le
  · exact (Erdos513.RawSpectral.error_coordinates .U hw hX hy).1.le
  · exact (Erdos513.RawSpectral.error_coordinates .U hw hX hy).2.le
  · exact (Erdos513.RawSpectral.error_coordinates .V hw hX hy).1.le
  · exact (Erdos513.RawSpectral.error_coordinates .V hw hX hy).2.le
  · exact (Erdos513.RawSpectral.error_coordinates .Up hw hX hy).1.le
  · exact (Erdos513.RawSpectral.error_coordinates .Up hw hX hy).2.le
  · exact (Erdos513.RawSpectral.error_coordinates .Vp hw hX hy).1.le
  · exact (Erdos513.RawSpectral.error_coordinates .Vp hw hX hy).2.le
  · exact (Erdos513.RawSpectral.error_coordinates .Zraw hw hX hy).1.le
  · exact (Erdos513.RawSpectral.error_coordinates .Zraw hw hX hy).2.le

theorem graph_zero_raw_eq_full (q t X y : ℝ) :
    graphZeroRaw (environment q t X y (actualNoise ((q:ℂ)*Erdos513.Theta.arc t) X y)) =
      fullRaw ((q:ℂ)*Erdos513.Theta.arc t) X 1 := by
  rw [graph_zero_raw_eq_finite]
  ext <;> apply Complex.ext <;> simp [finiteInputRaw, fullRaw, inputCurvature, environment, actualNoise,
    Erdos513.RawSpectral.full_eq_finite_add_error, Complex.add_re, Complex.add_im]

theorem graph_interior_raw_eq_full (q t X y : ℝ) :
    graphInteriorRaw (environment q t X y (actualNoise ((q:ℂ)*Erdos513.Theta.arc t) X y)) =
      fullRaw ((q:ℂ)*Erdos513.Theta.arc t) X y := by
  rw [graph_interior_raw_eq_finite]
  ext <;> apply Complex.ext <;> simp [finiteInputRaw, fullRaw, inputCurvature, environment, actualNoise,
    Erdos513.RawSpectral.full_eq_finite_add_error, Complex.add_re, Complex.add_im]

theorem actual_environment_domain (q t X y : ℝ)
    (hq : q ∈ Set.Icc (28010/100000:ℝ) (28040/100000:ℝ))
    (ht : t ∈ Set.Icc (43450/100000:ℝ) (43472/100000:ℝ))
    (hX : X ∈ Set.Icc (-1:ℝ) 1)
    (hy : y ∈ Set.Icc (633/1000:ℝ) (643/1000:ℝ)) :
    Domain (environment q t X y (actualNoise ((q:ℂ)*Erdos513.Theta.arc t) X y)) := by
  apply environment_domain q t X y _ hq ht hX hy
  apply actualNoise_bound (Erdos513.RawSpectral.norm_curvature_le hq) hX
  constructor <;> linarith [hy.1,hy.2]

theorem actual_first_matrix_positive (q t X y : ℝ)
    (hq : q ∈ Set.Icc (28010/100000:ℝ) (28040/100000:ℝ))
    (ht : t ∈ Set.Icc (43450/100000:ℝ) (43472/100000:ℝ))
    (hX : X ∈ Set.Icc (-1:ℝ) 1)
    (hy : y ∈ Set.Icc (633/1000:ℝ) (643/1000:ℝ))
    (a b : ℝ) (hab : a ≠ 0 ∨ b ≠ 0) :
    0 < (excessForm X (7/25)
      (fullRaw ((q:ℂ)*Erdos513.Theta.arc t) X 1)
      (fullRaw ((q:ℂ)*Erdos513.Theta.arc t) X y)).value a b := by
  have h := first_finite_matrix_positive
    (environment q t X y (actualNoise ((q:ℂ)*Erdos513.Theta.arc t) X y))
    (actual_environment_domain q t X y hq ht hX hy) a b hab
  rw [graph_first_a, graph_first_b, graph_first_c,
    graph_zero_raw_eq_full, graph_interior_raw_eq_full] at h
  simpa [SymmetricForm.value, environment] using h

theorem actual_second_matrix_positive (q t X y : ℝ)
    (hq : q ∈ Set.Icc (28010/100000:ℝ) (28040/100000:ℝ))
    (ht : t ∈ Set.Icc (43450/100000:ℝ) (43472/100000:ℝ))
    (hX : X ∈ Set.Icc (-1:ℝ) 1)
    (hy : y ∈ Set.Icc (633/1000:ℝ) (643/1000:ℝ))
    (a b : ℝ) (hab : a ≠ 0 ∨ b ≠ 0) :
    0 < (excessForm X (3/10)
      (fullRaw ((q:ℂ)*Erdos513.Theta.arc t) X 1)
      (fullRaw ((q:ℂ)*Erdos513.Theta.arc t) X y)).value a b := by
  have h := second_finite_matrix_positive
    (environment q t X y (actualNoise ((q:ℂ)*Erdos513.Theta.arc t) X y))
    (actual_environment_domain q t X y hq ht hX hy) a b hab
  rw [graph_second_a, graph_second_b, graph_second_c,
    graph_zero_raw_eq_full, graph_interior_raw_eq_full] at h
  simpa [SymmetricForm.value, environment] using h

theorem excessForm_value_affine (X w0 w1 alpha : ℝ) (r0 r1 : Raw) (a b : ℝ) :
    (excessForm X ((1-alpha)*w0+alpha*w1) r0 r1).value a b =
      (1-alpha)*(excessForm X w0 r0 r1).value a b +
      alpha*(excessForm X w1 r0 r1).value a b := by
  simp only [excessForm, SymmetricForm.value, SymmetricForm.add, SymmetricForm.scale]
  ring

/-- The actual infinite spectral form is strictly above `(4/3)I` at every
frequency parameter, every allowed interior angle, and every intermediate
weight. Both diagonal and determinant tests have been transferred from the
finite certificate to the actual infinite sums. -/
theorem actual_spectral_matrix_positive (q t X y weight : ℝ)
    (hq : q ∈ Set.Icc (28010/100000:ℝ) (28040/100000:ℝ))
    (ht : t ∈ Set.Icc (43450/100000:ℝ) (43472/100000:ℝ))
    (hX : X ∈ Set.Icc (-1:ℝ) 1)
    (hy : y ∈ Set.Icc (633/1000:ℝ) (643/1000:ℝ))
    (hw : weight ∈ Set.Icc (7/25:ℝ) (3/10:ℝ))
    (a b : ℝ) (hab : a ≠ 0 ∨ b ≠ 0) :
    0 < (excessForm X weight
      (fullRaw ((q:ℂ)*Erdos513.Theta.arc t) X 1)
      (fullRaw ((q:ℂ)*Erdos513.Theta.arc t) X y)).value a b := by
  have h0 := actual_first_matrix_positive q t X y hq ht hX hy a b hab
  have h1 := actual_second_matrix_positive q t X y hq ht hX hy a b hab
  let alpha : ℝ := 50*(weight-7/25)
  have ha0 : 0 ≤ alpha := by dsimp [alpha]; linarith [hw.1]
  have ha1 : alpha ≤ 1 := by dsimp [alpha]; linarith [hw.2]
  have he : weight = (1-alpha)*(7/25)+alpha*(3/10) := by dsimp [alpha]; ring
  rw [he, excessForm_value_affine]
  by_cases hzero : alpha = 0
  · simpa [hzero] using h0
  · exact add_pos_of_nonneg_of_pos
      (mul_nonneg (sub_nonneg.mpr ha1) h0.le)
      (mul_pos (lt_of_le_of_ne ha0 (Ne.symm hzero)) h1)

end
end Erdos513.Certificates.Spectral
