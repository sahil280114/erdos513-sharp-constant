/- Kernel-checkable deeper-circle arithmetic-window rows.
Howe--Huffman--Kohlmeyer--Kruer, Hexagon 2611.00583v1.
Prepared with AI assistance. -/
import Erdos513.Certificates.ArithmeticWindowIntervals

namespace Erdos513.Certificates.ArithmeticWindowChecker
open EndpointInterval ArithmeticRows ArithmeticPhaseIntervals ArithmeticSectorSupport
open ArithmeticA1Checker (Rectangle)
open Erdos513.ArithmeticWindow Erdos513.ArithmeticWindow.Window ArithmeticWindowIntervals
open scoped BigOperators

def correctedBox (E : ℕ) (p : Window) (M : ℕ → ℤ → ComplexBox) (σ : ℕ → ℚ)
    (b : Rectangle) (n : ℕ) : ComplexBox :=
  (((phaseBox E b.tl b.th).pow E n).mul E (factorBox E p M (b.radial E) n)).add
    (ComplexBox.smul E (Interval.rational E (capQ*correctionMassQ p σ n)) (directionBox E p n)).neg
def rotatedBox (E : ℕ) (p : Window) (M : ℕ → ℤ → ComplexBox) (σ : ℕ → ℚ)
    (b : Rectangle) (n : ℕ) : ComplexBox := (correctedBox E p M σ b n).conj.neg
def adverseCheck (E : ℕ) (p : Window) (M : ℕ → ℤ → ComplexBox) (σ : ℕ → ℚ)
    (b : Rectangle) (n : ℕ) (q : ℤ) : Bool :=
  if n≤p.sectorN then ComplexCornerBound.check E (rotatedBox E p M σ b n)
    (innerQ p n) (leftQ p n) (rightQ p n) q
  else ((factorBox E p M (b.radial E) n).normSq E).sqrtCheck E q
def upperSum {N : ℕ} (q : Fin N → ℤ) : Interval := ⟨∑ i,q i,∑ i,q i⟩
def evaluate (E : ℕ) (p : Window) (M : ℕ → ℤ → ComplexBox) (σ : ℕ → ℚ)
    (b : Rectangle) (q : Fin (p.length-1) → ℤ) : Interval :=
  let known := (meanBox E p M).add ((phaseBox E b.tl b.th).mul E (factorBox E p M (b.radial E) 1))
  (((known.re.add (Interval.rational E (capQ*correctionTotalQ p σ))).sub (upperSum q)).sub
    (Interval.rational E (tailQ p))).sub (Interval.rational E capQ)
def check (E : ℕ) (p : Window) (M : ℕ → ℤ → ComplexBox) (σ : ℕ → ℚ)
    (b : Rectangle) (q : Fin (p.length-1) → ℤ) : Bool :=
  decide (∀ i : Fin (p.length-1),adverseCheck E p M σ b (i.val+2) (q i)=true) &&
    decide (0<(evaluate E p M σ b q).lo)

theorem corrected_box_encl (E : ℕ) (p : Window) (M : ℕ → ℤ → ComplexBox)
    (m : ℕ → ℤ → ℂ) (σ : ℕ → ℚ) (b : Rectangle) (n : ℕ) (x t : ℝ)
    (hf : (factorBox E p M (b.radial E) n).Encl E (factor p m x n))
    (ht : (phaseBox E b.tl b.th).Encl E (chi t)) :
    (correctedBox E p M σ b n).Encl E
      (correctedFactor p m (fun g => (σ g:ℝ)) x t n) := by
  have hr := ComplexBox.mul_encl (ComplexBox.pow_encl ht n) hf
  have hs : (Interval.rational E (capQ*correctionMassQ p σ n)).Encl E
      (cap*correctionMass p (fun g => (σ g:ℝ)) n) := by
    simpa using Interval.rational_encl E (capQ*correctionMassQ p σ n)
  have hc := ComplexBox.smul_encl hs (direction_box_encl E p n)
  simpa [correctedBox,correctedFactor,sub_eq_add_neg] using
    ComplexBox.add_encl hr (ComplexBox.neg_encl hc)

theorem adverse_check_sound (E : ℕ) (p : Window) (hp : Geometry p)
    (M : ℕ → ℤ → ComplexBox) (m : ℕ → ℤ → ℂ) (σ : ℕ → ℚ)
    (b : Rectangle) (n : ℕ) (hn : 2≤n) (q : ℤ) (x t : ℝ)
    (hf : (factorBox E p M (b.radial E) n).Encl E (factor p m x n))
    (ht : (phaseBox E b.tl b.th).Encl E (chi t))
    (hc : adverseCheck E p M σ b n q=true) :
    adverse p m (fun g => (σ g:ℝ)) x t n≤(q:ℝ)/(scale E:ℝ) := by
  by_cases hs : n≤p.sectorN
  · rw [adverseCheck,if_pos hs] at hc
    have hr := ComplexBox.neg_encl (ComplexBox.conj_encl
      (corrected_box_encl E p M m σ b n x t hf ht))
    have h := ComplexCornerBound.check_sound E (rotatedBox E p M σ b n)
      (innerQ p n) (leftQ p n) (rightQ p n) q
      (by simpa using support_convex p hp n hn hs) hc _ hr
    simpa only [adverse,if_pos hs,innerQ_cast,leftQ_val,rightQ_val] using h
  · rw [adverseCheck,if_neg hs] at hc
    simpa [adverse,hs,Interval.sqrtEnclosure] using (ComplexBox.norm_encl_of_check hf hc).2

theorem upperSum_encl (E N : ℕ) (q : Fin N → ℤ) :
    (upperSum q).Encl E (∑ i,(q i:ℝ)/(scale E:ℝ)) := by
  simp only [upperSum,Interval.Encl,Int.cast_sum,Finset.sum_div]
  exact ⟨le_rfl,le_rfl⟩

theorem check_sound (E : ℕ) (p : Window) (hp : Geometry p)
    (M : ℕ → ℤ → ComplexBox) (m : ℕ → ℤ → ℂ)
    (hm : ∀ g : ℕ,g<p.groups → ∀ n : ℤ,-9≤n → n≤9 → (M g n).Encl E (m g n))
    (σ : ℕ → ℚ) (b : Rectangle) (q : Fin (p.length-1) → ℤ)
    (hc : check E p M σ b q=true) (htl : 0≤b.tl) (hth : b.th≤1)
    (x t : ℝ) (hb : b.Contains x t) :
    cap<lower p m (fun g => (σ g:ℝ)) x t := by
  simp only [check,Bool.and_eq_true,decide_eq_true_eq] at hc
  obtain ⟨hchecks,hpos⟩ := hc
  have hN : p.length≤9 := by rcases hp.depth_cases with h|h <;> simp [length,h]
  have hN1 : 1≤p.length := by simp [length]
  have hx := ArithmeticA1Checker.radial_encl (E:=E) hb
  have hf (n : ℕ) (hn : 1≤n) (hn' : n≤p.length) :
      (factorBox E p M (b.radial E) n).Encl E (factor p m x n) :=
    factor_box_encl E p M m (b.radial E) x hx n (fun g hg =>
      ⟨hm g hg _ (by omega) (by omega),hm g hg _ (by omega) (by omega)⟩)
  have ht := phase_box_encl E b.tl b.th htl hth hb.2.2.1 hb.2.2.2
  have hs (i : Fin (p.length-1)) :
      adverse p m (fun g => (σ g:ℝ)) x t (i.val+2)≤(q i:ℝ)/(scale E:ℝ) :=
    adverse_check_sound E p hp M m σ b _ (by omega) (q i) x t
      (hf (i.val+2) (by omega) (by omega)) ht (hchecks i)
  have hsum := Finset.sum_le_sum (fun i (_ : i∈(Finset.univ : Finset (Fin (p.length-1)))) => hs i)
  rw [Fin.sum_univ_eq_sum_range
    (fun i => adverse p m (fun g => (σ g:ℝ)) x t (i+2)) (p.length-1)] at hsum
  have hmean := mean_box_encl E p M m (fun g hg => hm g hg 0 (by omega) (by omega))
  have hk := ComplexBox.add_encl hmean (ComplexBox.mul_encl ht (hf 1 (by omega) hN1))
  have hmass : (Interval.rational E (capQ*correctionTotalQ p σ)).Encl E
      (cap*correctionTotal p (fun g => (σ g:ℝ))) := by
    simpa using Interval.rational_encl E (capQ*correctionTotalQ p σ)
  have htail : (Interval.rational E (tailQ p)).Encl E (tail p) := by
    simpa using Interval.rational_encl E (tailQ p)
  have hcap : (Interval.rational E capQ).Encl E cap := by
    simpa using Interval.rational_encl E capQ
  have hv : (evaluate E p M σ b q).Encl E
      ((mean p m+chi t*factor p m x 1).re+cap*correctionTotal p (fun g => (σ g:ℝ))-
        (∑ i,(q i:ℝ)/(scale E:ℝ))-tail p-cap) :=
    Interval.sub_encl (Interval.sub_encl (Interval.sub_encl
      (Interval.add_encl hk.1 hmass) (upperSum_encl E _ q)) htail) hcap
  have hlow : (0:ℝ)<((evaluate E p M σ b q).lo:ℝ)/(scale E:ℝ) :=
    div_pos (by exact_mod_cast hpos) (scale_real_pos E)
  have h := hlow.trans_le hv.1
  unfold lower
  linarith

end Erdos513.Certificates.ArithmeticWindowChecker
