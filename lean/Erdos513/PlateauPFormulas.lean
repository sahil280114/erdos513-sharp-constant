/-
The two-variable radial Schur test P in Section 6 of
Howe--Huffman--Kohlmeyer--Kruer, Hexagon2611.00583v1.
These are the manuscript's explicit rational necessary inequalities;
their incompatibility is proved in Certificates.PlateauP.
-/
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Tactic

namespace Erdos513.PlateauP

noncomputable section

def cap : ℝ := 171/100
def a0 : ℝ := (cap^2-1)⁻¹
def schurL : ℝ := cap-cap⁻¹
def s0 : ℝ := 1-(schurL^2)⁻¹
def r0 : ℝ := schurL*s0
def cutoff : ℝ := (41/100)^2

def xi (c : ℝ) : ℝ := (c+a0)/r0
def c2 (c : ℝ) : ℝ := -2*a0*c-a0^2-s0*(xi c)^2
def allowance (c : ℝ) : ℝ := r0*(1-(xi c)^2)
def remainder (c u : ℝ) : ℝ := cap^2-2-cutoff-c^2/cutoff-u^2/cutoff^2
def linearTest (u : ℝ) : ℝ := 1/20-(4/5)*u

structure Necessary (c u : ℝ) : Prop where
  xi_sq : (xi c)^2 ≤ 1
  schur : |u-c2 c| ≤ allowance c
  energy : 0 ≤ remainder c u
  transport : linearTest u ≤ 0 ∨ (linearTest u)^2 ≤ cutoff^3*remainder c u/(1-cutoff)

theorem r0_pos : 0 < r0 := by norm_num [r0,s0,schurL,cap]
theorem cutoff_pos : 0 < cutoff := by norm_num [cutoff]
theorem cutoff_lt_one : cutoff < 1 := by norm_num [cutoff]

theorem transport_of_sqrt {c u : ℝ} (henergy : 0 ≤ remainder c u)
    (htransport : linearTest u ≤ Real.sqrt (cutoff^3*remainder c u/(1-cutoff))) :
    linearTest u ≤ 0 ∨ (linearTest u)^2 ≤ cutoff^3*remainder c u/(1-cutoff) := by
  by_cases h : linearTest u ≤ 0
  · exact Or.inl h
  · right
    have h0 : 0 ≤ cutoff^3*remainder c u/(1-cutoff) :=
      div_nonneg (mul_nonneg (pow_nonneg cutoff_pos.le _) henergy) (sub_pos.mpr cutoff_lt_one).le
    have hs := Real.sq_sqrt h0
    have hn := Real.sqrt_nonneg (cutoff^3*remainder c u/(1-cutoff))
    nlinarith

end
end Erdos513.PlateauP
