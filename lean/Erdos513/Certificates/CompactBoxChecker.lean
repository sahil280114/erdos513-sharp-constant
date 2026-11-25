/-
A structurally recursive interval cover verifier. The checker recomputes each
box from its parent; no repeated annotated arithmetic DAG is stored at leaves.
Soundness requires only a separately proved local rejection criterion.
-/
import Erdos513.Certificates.EndpointInterval

namespace Erdos513.Certificates.CompactBoxChecker
open EndpointInterval

abbrev Box (n : ℕ) := Fin n → Interval
def Within (E : ℕ) {n : ℕ} (b : Box n) (x : Fin n → ℝ) : Prop :=
  ∀ i, (b i).Encl E (x i)

def left {n : ℕ} (b : Box n) (k : Fin n) (cut : ℤ) : Box n :=
  Function.update b k ⟨(b k).lo,cut⟩
def right {n : ℕ} (b : Box n) (k : Fin n) (cut : ℤ) : Box n :=
  Function.update b k ⟨cut,(b k).hi⟩
def midpoint {n : ℕ} (b : Box n) (k : Fin n) : ℤ := ((b k).lo+(b k).hi)/2

theorem split_cover {E n : ℕ} {b : Box n} {x : Fin n → ℝ}
    (hb : Within E b x) (k : Fin n) (cut : ℤ) :
    Within E (left b k cut) x ∨ Within E (right b k cut) x := by
  rcases le_total (x k*(scale E:ℝ)) (cut:ℝ) with hl | hr
  · left
    intro i
    by_cases hi : i=k
    · subst i
      simp only [left,Function.update_self]
      rw [Interval.encl_scaled]
      exact ⟨(Interval.encl_scaled.mp (hb k)).1,hl⟩
    · simpa only [left,Function.update_of_ne hi] using hb i
  · right
    intro i
    by_cases hi : i=k
    · subst i
      simp only [right,Function.update_self]
      rw [Interval.encl_scaled]
      exact ⟨hr,(Interval.encl_scaled.mp (hb k)).2⟩
    · simpa only [right,Function.update_of_ne hi] using hb i

/-- Deterministic subdivision, with an arbitrary computable axis selection.
The depth is only fuel; successful acceptance proves the entire box excluded.
The local rejection program is untrusted until `reject_sound` is supplied. -/
def check {n : ℕ} (chooseAxis : Box n → Fin n) (reject : Box n → Bool) :
    ℕ → Box n → Bool
  | 0,b => reject b
  | fuel+1,b => if reject b then true else
      let k := chooseAxis b
      let cut := midpoint b k
      check chooseAxis reject fuel (left b k cut) &&
        check chooseAxis reject fuel (right b k cut)

theorem check_sound {n E : ℕ} (chooseAxis : Box n → Fin n)
    (reject : Box n → Bool) (P : (Fin n → ℝ) → Prop)
    (reject_sound : ∀ b x, Within E b x → reject b=true → ¬P x)
    (fuel : ℕ) (b : Box n) (hc : check chooseAxis reject fuel b=true)
    (x : Fin n → ℝ) (hx : Within E b x) : ¬P x := by
  induction fuel generalizing b with
  | zero => exact reject_sound b x hx hc
  | succ fuel ih =>
    simp only [check] at hc
    split_ifs at hc with hr
    · exact reject_sound b x hx hr
    · simp only [Bool.and_eq_true] at hc
      obtain ⟨hl,hu⟩ := hc
      rcases split_cover hx (chooseAxis b) (midpoint b (chooseAxis b)) with h | h
      · exact ih _ hl h
      · exact ih _ hu h

end Erdos513.Certificates.CompactBoxChecker
