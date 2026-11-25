/- The exact residue dichotomy on a nearly equal increasing block of gaps.
Section 5/7, Howe--Huffman--Kohlmeyer--Kruer, Hexagon2611.00583v1.
Prepared with AI assistance. -/
import Erdos513.GapSequence
import Mathlib.Data.ZMod.Basic

namespace Erdos513.MixedGapResidues

noncomputable section

def residues (P D R : ℕ) : Fin 4 → ZMod D := ![(P : ZMod D), -(P : ZMod D),
  (R : ZMod D), -(R : ZMod D)]

def Separated (P D R : ℕ) : Prop :=
  (∀ i, residues P D R i ≠ 0) ∧ Function.Injective (residues P D R)

def representatives (P D R : ℕ) : Fin 4 → ℕ := ![P,D-P,R-D,2*D-R]

theorem representative_bounds {P D R : ℕ} (hP : 0<P) (hPD : P<D) (hDR : D<R)
    (hleft : 10000*D ≤ 10001*P) (hright : 10000*R ≤ 10001*D) (i : Fin 4) :
    0<representatives P D R i ∧ representatives P D R i<D := by
  fin_cases i <;> norm_num [representatives] <;> omega

theorem representatives_injective {P D R : ℕ} (hP : 0<P) (hPD : P<D) (hDR : D<R)
    (hleft : 10000*D ≤ 10001*P) (hright : 10000*R ≤ 10001*D) (hne : P+R≠2*D) :
    Function.Injective (representatives P D R) := by
  intro i j he
  fin_cases i <;> fin_cases j <;>
    norm_num [representatives] at he ⊢ <;>
    omega

theorem residues_eq_representatives {P D R : ℕ} (hPD : P<D) (hDR : D<R)
    (hright : 10000*R ≤ 10001*D) (i : Fin 4) :
    residues P D R i=(representatives P D R i : ZMod D) := by
  have hR : R≤2*D := by omega
  fin_cases i <;> norm_num [residues,representatives]
  · rw [Nat.cast_sub hPD.le,ZMod.natCast_self,zero_sub]
  · rw [Nat.cast_sub hDR.le,ZMod.natCast_self,sub_zero]
  · rw [Nat.cast_sub hR,Nat.cast_mul,ZMod.natCast_self,mul_zero,zero_sub]

theorem separated_of_not_arithmetic {P D R : ℕ} (hP : 0<P) (hPD : P<D) (hDR : D<R)
    (hleft : 10000*D ≤ 10001*P) (hright : 10000*R ≤ 10001*D) (hne : P+R≠2*D) :
    Separated P D R := by
  have hb := representative_bounds hP hPD hDR hleft hright
  constructor
  · intro i hi
    rw [residues_eq_representatives hPD hDR hright] at hi
    have hv := congrArg ZMod.val hi
    rw [ZMod.val_natCast_of_lt (hb i).2,ZMod.val_zero] at hv
    exact (hb i).1.ne' hv
  · intro i j hij
    apply representatives_injective hP hPD hDR hleft hright hne
    rw [residues_eq_representatives hPD hDR hright,
      residues_eq_representatives hPD hDR hright] at hij
    have hv := congrArg ZMod.val hij
    simpa only [ZMod.val_natCast_of_lt (hb i).2,ZMod.val_natCast_of_lt (hb j).2] using hv

theorem large_relative_order {P D : ℕ} (hP : 0<P) (hPD : P<D)
    (hleft : 10000*D ≤ 10001*P) : 10001≤D/Nat.gcd D P := by
  have hg : 0<Nat.gcd D P := Nat.gcd_pos_of_pos_right D hP
  have hdiv : Nat.gcd D P ∣ D-P := Nat.dvd_sub (Nat.gcd_dvd_left D P) (Nat.gcd_dvd_right D P)
  have hle : Nat.gcd D P ≤ D-P := Nat.le_of_dvd (Nat.sub_pos_of_lt hPD) hdiv
  apply (Nat.le_div_iff_mul_le hg).2
  omega

/-- On the increasing block selected with epsilon 10^-4, the only failure
of four distinct nonzero residues is an arithmetic triple, whose relative
cyclic order is at least 10001. -/
theorem dichotomy {P D R : ℕ} (hP : 0<P) (hPD : P<D) (hDR : D<R)
    (hleft : 10000*D ≤ 10001*P) (hright : 10000*R ≤ 10001*D) :
    Separated P D R ∨ (P+R=2*D ∧ 10001≤D/Nat.gcd D P) := by
  by_cases he : P+R=2*D
  · exact Or.inr ⟨he,large_relative_order hP hPD hleft⟩
  · exact Or.inl (separated_of_not_arithmetic hP hPD hDR hleft hright he)

theorem dichotomy_real_ratios {P D R : ℕ} (hP : 0<P) (hPD : P<D) (hDR : D<R)
    (hleft : (D:ℝ) ≤ (1+1/10000)*(P:ℝ))
    (hright : (R:ℝ) ≤ (1+1/10000)*(D:ℝ)) :
    Separated P D R ∨ (P+R=2*D ∧ 10001≤addOrderOf (P:ZMod D)) := by
  have hl : 10000*D≤10001*P := by exact_mod_cast (show (10000:ℝ)*D≤10001*P by linarith)
  have hr : 10000*R≤10001*D := by exact_mod_cast (show (10000:ℝ)*R≤10001*D by linarith)
  simpa only [ZMod.addOrderOf_coe P (by omega : D≠0)] using dichotomy hP hPD hDR hl hr

end
end Erdos513.MixedGapResidues
