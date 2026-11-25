/- Exact Gaussian rationals for annular-sector endpoint certificates. -/
import Erdos513.ArithmeticRows
import Erdos513.ArithmeticSectorSupportBasic
import Erdos513.Certificates.ComplexEndpoint

namespace Erdos513.Certificates
open ArithmeticSectorSupport EndpointInterval

structure RationalComplex where
  re : ℚ
  im : ℚ
  deriving Repr, Inhabited, DecidableEq

namespace RationalComplex

def val (z : RationalComplex) : ℂ := ⟨(z.re:ℝ),(z.im:ℝ)⟩
def zero : RationalComplex := ⟨0,0⟩
def one : RationalComplex := ⟨1,0⟩
def add (z w : RationalComplex) : RationalComplex := ⟨z.re+w.re,z.im+w.im⟩
def neg (z : RationalComplex) : RationalComplex := ⟨-z.re,-z.im⟩
def conj (z : RationalComplex) : RationalComplex := ⟨z.re,-z.im⟩
def mul (z w : RationalComplex) : RationalComplex :=
  ⟨z.re*w.re-z.im*w.im,z.re*w.im+z.im*w.re⟩
def pow (z : RationalComplex) : ℕ → RationalComplex
  | 0 => one
  | n+1 => (z.pow n).mul z
def chi (t : ℚ) : RationalComplex := ⟨(1-t^2)/(1+t^2),2*t/(1+t^2)⟩
def dot (z w : RationalComplex) : ℚ := z.re*w.re+z.im*w.im
def cross (z w : RationalComplex) : ℚ := z.re*w.im-z.im*w.re
def normSq (z : RationalComplex) : ℚ := z.re^2+z.im^2
def inside (l r z : RationalComplex) : Prop := 0≤cross l z ∧ 0≤cross z r
instance (l r z : RationalComplex) : Decidable (inside l r z) := inferInstanceAs (Decidable (_ ∧ _))

@[simp] theorem val_zero : zero.val=0 := by apply Complex.ext <;> simp [zero,val]
@[simp] theorem val_one : one.val=1 := by apply Complex.ext <;> simp [one,val]
@[simp] theorem val_add (z w : RationalComplex) : (z.add w).val=z.val+w.val := by
  apply Complex.ext <;> simp [add,val]
@[simp] theorem val_neg (z : RationalComplex) : z.neg.val= -z.val := by
  apply Complex.ext <;> simp [neg,val]
@[simp] theorem val_conj (z : RationalComplex) : z.conj.val=star z.val := by
  apply Complex.ext <;> simp [conj,val,Complex.star_def]
@[simp] theorem val_mul (z w : RationalComplex) : (z.mul w).val=z.val*w.val := by
  apply Complex.ext <;> simp [mul,val]
@[simp] theorem val_pow (z : RationalComplex) (n : ℕ) : (z.pow n).val=z.val^n := by
  induction n with
  | zero => simp [pow]
  | succ n ih => simp [pow,pow_succ,ih]
@[simp] theorem val_chi (t : ℚ) : (chi t).val=ArithmeticRows.chi (t:ℝ) := by
  apply Complex.ext <;> simp [chi,val,ArithmeticRows.chi]
@[simp] theorem dot_cast (z w : RationalComplex) :
    (dot z w:ℝ)=ArithmeticSectorSupport.dot z.val w.val := by
  simp [dot,val,ArithmeticSectorSupport.dot_eq]
@[simp] theorem cross_cast (z w : RationalComplex) :
    (cross z w:ℝ)=ArithmeticSectorSupport.cross z.val w.val := by
  simp [cross,val,ArithmeticSectorSupport.cross_eq]
@[simp] theorem normSq_cast (z : RationalComplex) : (normSq z:ℝ)=‖z.val‖^2 := by
  rw [← ArithmeticSectorSupport.normSq_coordinates]
  simp [normSq,val]

theorem inside_iff (l r z : RationalComplex) :
    inside l r z ↔ InSector l.val r.val z.val := by
  unfold inside InSector
  rw [← cross_cast,← cross_cast]
  exact_mod_cast (Iff.rfl : (0≤cross l z ∧ 0≤cross z r) ↔ _)

/-- Proposed upper value for the exact piecewise annular-sector support. -/
def supportCheck (ρ : ℚ) (l r u : RationalComplex) (q : ℚ) : Bool :=
  if inside l r u then decide (0≤q ∧ normSq u≤q^2)
  else let p := max (dot u l) (dot u r)
    decide ((if 0≤p then p else ρ*p)≤q)

theorem supportCheck_sound (ρ : ℚ) (l r u : RationalComplex) (q : ℚ)
    (h : supportCheck ρ l r u q=true) :
    support (ρ:ℝ) l.val r.val u.val≤(q:ℝ) := by
  by_cases hi : inside l r u
  · simp only [supportCheck,if_pos hi,decide_eq_true_eq] at h
    rw [support,if_pos ((inside_iff l r u).mp hi)]
    have hq : (0:ℝ)≤q := by exact_mod_cast h.1
    have hsq : ‖u.val‖^2≤(q:ℝ)^2 := by
      have h' : (normSq u:ℝ)≤(q:ℝ)^2 := by exact_mod_cast h.2
      simpa using h'
    exact (sq_le_sq₀ (norm_nonneg _) hq).mp hsq
  · simp only [supportCheck,if_neg hi,decide_eq_true_eq] at h
    rw [support,if_neg (fun hh => hi ((inside_iff l r u).mpr hh))]
    have hmax : ((max (dot u l) (dot u r):ℚ):ℝ)=
        max (ArithmeticSectorSupport.dot u.val l.val) (ArithmeticSectorSupport.dot u.val r.val) := by
      push_cast
      simp
    by_cases hp : 0≤max (dot u l) (dot u r)
    · rw [if_pos hp] at h
      have hp' : 0≤max (ArithmeticSectorSupport.dot u.val l.val)
          (ArithmeticSectorSupport.dot u.val r.val) := by
        rw [← hmax]
        exact_mod_cast hp
      rw [if_pos hp',← hmax]
      exact_mod_cast h
    · rw [if_neg hp] at h
      have hp' : ¬0≤max (ArithmeticSectorSupport.dot u.val l.val)
          (ArithmeticSectorSupport.dot u.val r.val) := by
        rw [← hmax]
        exact_mod_cast hp
      rw [if_neg hp',← hmax]
      exact_mod_cast h

end RationalComplex
end Erdos513.Certificates
