import Erdos513.Certificates.ThetaNewtonFinite
import Erdos513.Certificates.ThetaNewtonIdentity

/-! Generated exact Newton certificate data. The generator is untrusted;
each proposed integer enclosure is checked by Lean's kernel. These arithmetic
claims are connected to the actual infinite jets in ThetaNewtonInfinite. -/

set_option maxRecDepth 300000
set_option maxHeartbeats 0
set_option Elab.async false

namespace Erdos513.Certificates.ThetaNewton
open Erdos513.Certificates.IntervalKernel


open scoped Matrix

theorem finite_residual_bound (env : ℕ → ℝ) (hp : ParameterDomain 0 env) (ht : TailDomain env)
    (i : Fin 3) : |(J *ᵥ finiteResidual env) i| < eta := by
  fin_cases i
  · change |(J *ᵥ finiteResidual env) 0| < eta
    have hm := positive_in_leaf 0 env hp ht 2474 (by decide)
    have hp := positive_in_leaf 0 env hp ht 2475 (by decide)
    rw [graph_center_test_0] at hm
    rw [graph_center_test_1] at hp
    exact abs_lt.mpr ⟨by linarith,by linarith⟩
  · change |(J *ᵥ finiteResidual env) 1| < eta
    have hm := positive_in_leaf 0 env hp ht 2477 (by decide)
    have hp := positive_in_leaf 0 env hp ht 2478 (by decide)
    rw [graph_center_test_2] at hm
    rw [graph_center_test_3] at hp
    exact abs_lt.mpr ⟨by linarith,by linarith⟩
  · change |(J *ᵥ finiteResidual env) 2| < eta
    have hm := positive_in_leaf 0 env hp ht 2480 (by decide)
    have hp := positive_in_leaf 0 env hp ht 2481 (by decide)
    rw [graph_center_test_4] at hm
    rw [graph_center_test_5] at hp
    exact abs_lt.mpr ⟨by linarith,by linarith⟩

theorem finite_jacobian_bound (env : ℕ → ℝ) (hp : ParameterDomain 1 env) (ht : TailDomain env)
    (i j : Fin 3) : |(1-J*finiteJacobian env) i j| < kappa/3 := by
  fin_cases i <;> fin_cases j
  · change |(1-J*finiteJacobian env) 0 0| < kappa/3
    have hm := positive_in_leaf 1 env hp ht 2486 (by decide)
    have hp := positive_in_leaf 1 env hp ht 2487 (by decide)
    rw [graph_box_test_0] at hm
    rw [graph_box_test_1] at hp
    exact abs_lt.mpr ⟨by linarith,by linarith⟩
  · change |(1-J*finiteJacobian env) 0 1| < kappa/3
    have hm := positive_in_leaf 1 env hp ht 2489 (by decide)
    have hp := positive_in_leaf 1 env hp ht 2490 (by decide)
    rw [graph_box_test_2] at hm
    rw [graph_box_test_3] at hp
    exact abs_lt.mpr ⟨by linarith,by linarith⟩
  · change |(1-J*finiteJacobian env) 0 2| < kappa/3
    have hm := positive_in_leaf 1 env hp ht 2492 (by decide)
    have hp := positive_in_leaf 1 env hp ht 2493 (by decide)
    rw [graph_box_test_4] at hm
    rw [graph_box_test_5] at hp
    exact abs_lt.mpr ⟨by linarith,by linarith⟩
  · change |(1-J*finiteJacobian env) 1 0| < kappa/3
    have hm := positive_in_leaf 1 env hp ht 2495 (by decide)
    have hp := positive_in_leaf 1 env hp ht 2496 (by decide)
    rw [graph_box_test_6] at hm
    rw [graph_box_test_7] at hp
    exact abs_lt.mpr ⟨by linarith,by linarith⟩
  · change |(1-J*finiteJacobian env) 1 1| < kappa/3
    have hm := positive_in_leaf 1 env hp ht 2498 (by decide)
    have hp := positive_in_leaf 1 env hp ht 2499 (by decide)
    rw [graph_box_test_8] at hm
    rw [graph_box_test_9] at hp
    exact abs_lt.mpr ⟨by linarith,by linarith⟩
  · change |(1-J*finiteJacobian env) 1 2| < kappa/3
    have hm := positive_in_leaf 1 env hp ht 2501 (by decide)
    have hp := positive_in_leaf 1 env hp ht 2502 (by decide)
    rw [graph_box_test_10] at hm
    rw [graph_box_test_11] at hp
    exact abs_lt.mpr ⟨by linarith,by linarith⟩
  · change |(1-J*finiteJacobian env) 2 0| < kappa/3
    have hm := positive_in_leaf 1 env hp ht 2504 (by decide)
    have hp := positive_in_leaf 1 env hp ht 2505 (by decide)
    rw [graph_box_test_12] at hm
    rw [graph_box_test_13] at hp
    exact abs_lt.mpr ⟨by linarith,by linarith⟩
  · change |(1-J*finiteJacobian env) 2 1| < kappa/3
    have hm := positive_in_leaf 1 env hp ht 2507 (by decide)
    have hp := positive_in_leaf 1 env hp ht 2508 (by decide)
    rw [graph_box_test_14] at hm
    rw [graph_box_test_15] at hp
    exact abs_lt.mpr ⟨by linarith,by linarith⟩
  · change |(1-J*finiteJacobian env) 2 2| < kappa/3
    have hm := positive_in_leaf 1 env hp ht 2510 (by decide)
    have hp := positive_in_leaf 1 env hp ht 2511 (by decide)
    rw [graph_box_test_16] at hm
    rw [graph_box_test_17] at hp
    exact abs_lt.mpr ⟨by linarith,by linarith⟩

theorem finite_value_bounds (env : ℕ → ℝ) (hp : ParameterDomain 1 env) (ht : TailDomain env) :
    lowerNorm^2 < (finiteRealJet false env).R ∧ (finiteRealJet false env).R < upperNorm^2 := by
  have hlo := positive_in_leaf 1 env hp ht 2517 (by decide)
  have hhi := positive_in_leaf 1 env hp ht 2523 (by decide)
  rw [graph_value_test_0] at hlo
  rw [graph_value_test_1] at hhi
  constructor <;> linarith

end Erdos513.Certificates.ThetaNewton
