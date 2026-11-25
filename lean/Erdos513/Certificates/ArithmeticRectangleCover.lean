/- Exact rational rectangle cover trees for arithmetic-window certificates. -/
import Erdos513.Certificates.ArithmeticA1Checker

namespace Erdos513.Certificates.ArithmeticRectangleCover
open ArithmeticA1Checker

def subsetCheck (a b : Rectangle) : Bool :=
  decide (b.xl ≤ a.xl ∧ a.xh ≤ b.xh ∧ b.tl ≤ a.tl ∧ a.th ≤ b.th)

theorem subset_check_sound {a b : Rectangle} (h : subsetCheck a b=true)
    {x t : ℝ} (ha : a.Contains x t) : b.Contains x t := by
  simp only [subsetCheck,decide_eq_true_eq] at h
  have h0 : (b.xl:ℝ) ≤ a.xl := by exact_mod_cast h.1
  have h1 : (a.xh:ℝ) ≤ b.xh := by exact_mod_cast h.2.1
  have h2 : (b.tl:ℝ) ≤ a.tl := by exact_mod_cast h.2.2.1
  have h3 : (a.th:ℝ) ≤ b.th := by exact_mod_cast h.2.2.2
  exact ⟨h0.trans ha.1,ha.2.1.trans h1,h2.trans ha.2.2.1,ha.2.2.2.trans h3⟩

inductive Tree (n : ℕ) where
  | leaf (index : Fin n)
  | radial (cut : ℚ) (lower upper : Tree n)
  | phase (cut : ℚ) (lower upper : Tree n)
  deriving Repr

def Tree.check {n : ℕ} (leaves : Fin n → Rectangle) : Tree n → Rectangle → Bool
  | .leaf i,b => subsetCheck b (leaves i)
  | .radial cut lower upper,b =>
    lower.check leaves {b with xh:=cut} && upper.check leaves {b with xl:=cut}
  | .phase cut lower upper,b =>
    lower.check leaves {b with th:=cut} && upper.check leaves {b with tl:=cut}

theorem Tree.check_sound {n : ℕ} (leaves : Fin n → Rectangle) (tree : Tree n)
    (b : Rectangle) (h : tree.check leaves b=true) (x t : ℝ) (hb : b.Contains x t) :
    ∃ i, (leaves i).Contains x t := by
  induction tree generalizing b with
  | leaf i => exact ⟨i,subset_check_sound h hb⟩
  | radial cut lower upper ihl ihu =>
    simp only [Tree.check,Bool.and_eq_true] at h
    rcases le_total x (cut:ℝ) with hc | hc
    · exact ihl _ h.1 ⟨hb.1,hc,hb.2.2.1,hb.2.2.2⟩
    · exact ihu _ h.2 ⟨hc,hb.2.1,hb.2.2.1,hb.2.2.2⟩
  | phase cut lower upper ihl ihu =>
    simp only [Tree.check,Bool.and_eq_true] at h
    rcases le_total t (cut:ℝ) with hc | hc
    · exact ihl _ h.1 ⟨hb.1,hb.2.1,hb.2.2.1,hc⟩
    · exact ihu _ h.2 ⟨hb.1,hb.2.1,hc,hb.2.2.2⟩

end Erdos513.Certificates.ArithmeticRectangleCover
