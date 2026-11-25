import Erdos513.Certificates.Spectral
import Erdos513.Certificates.SpectralMatrixIdentity
import Erdos513.Certificates.SpectralEnvironment

/-! The two finite symmetric matrices encoded by the graph are positive
definite throughout the parameter domain. The independent bounded coordinates
represent proposed analytic tails; theorems identifying them with the actual
infinite series tails are outside the scope of these finite certificates. -/

namespace Erdos513.Certificates.Spectral
open Erdos513.Certificates.IntervalKernel

theorem first_finite_matrix_positive (env : ℕ → ℝ) (hd : Domain env)
    (x y : ℝ) (hxy : x ≠ 0 ∨ y ≠ 0) :
    0 < Annotated.value graph env 2026*x^2 +
      2*Annotated.value graph env 2021*x*y + Annotated.value graph env 2027*y^2 := by
  apply quadratic_positive_of_det _ _ _ x y
  · exact positive_on_domain env hd 2026 (by decide)
  · rw [← determinant_first_identity env]
    exact positive_on_domain env hd 2031 (by decide)
  · exact hxy

theorem second_finite_matrix_positive (env : ℕ → ℝ) (hd : Domain env)
    (x y : ℝ) (hxy : x ≠ 0 ∨ y ≠ 0) :
    0 < Annotated.value graph env 2044*x^2 +
      2*Annotated.value graph env 2042*x*y + Annotated.value graph env 2045*y^2 := by
  apply quadratic_positive_of_det _ _ _ x y
  · exact positive_on_domain env hd 2044 (by decide)
  · rw [← determinant_second_identity env]
    exact positive_on_domain env hd 2049 (by decide)
  · exact hxy

theorem positive_for_parameters (q t X y : ℝ) (noise : ℕ → ℝ)
    (hq : (28010 / 100000 : ℝ) ≤ q ∧ q ≤ 28040 / 100000)
    (ht : (43450 / 100000 : ℝ) ≤ t ∧ t ≤ 43472 / 100000)
    (hX : -1 ≤ X ∧ X ≤ 1)
    (hy : (633 / 1000 : ℝ) ≤ y ∧ y ≤ 643 / 1000)
    (hn : ∀ j < 28, |noise j| ≤ (1 / 10^12 : ℝ))
    (i : ℕ) (hi : i ∈ outputs) :
    0 < Annotated.value graph (environment q t X y noise) i :=
  positive_on_domain _ (environment_domain q t X y noise hq ht hX hy hn) i hi

end Erdos513.Certificates.Spectral
