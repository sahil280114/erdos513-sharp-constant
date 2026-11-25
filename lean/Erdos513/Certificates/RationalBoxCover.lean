/- Exact rational box cover trees, including the four-coordinate Table K tree.
Prepared with AI assistance. -/
import Erdos513.Certificates.ArithmeticRectangleCover

namespace Erdos513.Certificates.RationalBoxCover

structure Box (n : ℕ) where
  lower : Fin n → ℚ
  upper : Fin n → ℚ

def Box.Contains {n : ℕ} (b : Box n) (x : Fin n → ℝ) : Prop :=
  ∀ i,(b.lower i:ℝ)≤x i ∧ x i≤(b.upper i:ℝ)

def lowerBox {n : ℕ} (b : Box n) (i : Fin n) (cut : ℚ) : Box n :=
  {b with upper := Function.update b.upper i cut}
def upperBox {n : ℕ} (b : Box n) (i : Fin n) (cut : ℚ) : Box n :=
  {b with lower := Function.update b.lower i cut}

def subsetCheck {n : ℕ} (a b : Box n) : Bool :=
  decide (∀ i,b.lower i≤a.lower i ∧ a.upper i≤b.upper i)

theorem subset_check_sound {n : ℕ} {a b : Box n} (h : subsetCheck a b=true)
    {x : Fin n → ℝ} (ha : a.Contains x) : b.Contains x := by
  simp only [subsetCheck,decide_eq_true_eq] at h
  intro i
  have hl : (b.lower i:ℝ)≤a.lower i := by exact_mod_cast (h i).1
  have hu : (a.upper i:ℝ)≤b.upper i := by exact_mod_cast (h i).2
  exact ⟨hl.trans (ha i).1,(ha i).2.trans hu⟩

theorem split_cover {n : ℕ} {b : Box n} {x : Fin n → ℝ} (hx : b.Contains x)
    (i : Fin n) (cut : ℚ) : (lowerBox b i cut).Contains x ∨ (upperBox b i cut).Contains x := by
  rcases le_total (x i) (cut:ℝ) with h|h
  · left
    intro j
    by_cases hj : j=i
    · subst j
      simpa only [lowerBox,Function.update_self] using And.intro (hx i).1 h
    · simpa only [lowerBox,Function.update_of_ne hj] using hx j
  · right
    intro j
    by_cases hj : j=i
    · subst j
      simpa only [upperBox,Function.update_self] using And.intro h (hx i).2
    · simpa only [upperBox,Function.update_of_ne hj] using hx j

inductive Tree (n m : ℕ) where
  | leaf (index : Fin m)
  | split (coordinate : Fin n) (cut : ℚ) (lower upper : Tree n m)

def Tree.check {n m : ℕ} (leaves : Fin m → Box n) : Tree n m → Box n → Bool
  | .leaf i,b => subsetCheck b (leaves i)
  | .split i cut lower upper,b =>
    lower.check leaves (lowerBox b i cut) && upper.check leaves (upperBox b i cut)

theorem Tree.check_sound {n m : ℕ} (leaves : Fin m → Box n) (tree : Tree n m)
    (b : Box n) (h : tree.check leaves b=true) (x : Fin n → ℝ) (hx : b.Contains x) :
    ∃ i,(leaves i).Contains x := by
  induction tree generalizing b with
  | leaf i => exact ⟨i,subset_check_sound h hx⟩
  | split i cut lower upper ihl ihu =>
    simp only [Tree.check,Bool.and_eq_true] at h
    rcases split_cover hx i cut with hl|hu
    · exact ihl _ h.1 hl
    · exact ihu _ h.2 hu

end Erdos513.Certificates.RationalBoxCover
