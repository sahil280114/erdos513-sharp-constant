/- Concrete gauged, real-averaged, truncated residue profiles formed from
an entire function in Section 6 of Hexagon2611.00583v1.
Prepared with AI assistance. -/
import Erdos513.PlateauGauges
import Erdos513.PlateauDeletion
import Erdos513.PlateauCoefficientDecay

namespace Erdos513.PlateauTruncatedResidues

open Complex PlateauFourier PlateauEntireProjection PlateauBoundaryOperations
open PlateauGauges PlateauDeletion PlateauCoefficientDecay
open scoped Real
noncomputable section

theorem periodic_boundary (f : ℂ → ℂ) (r : ℝ) (γ : ℂ) :
    Function.Periodic (boundary f r γ) (2*π) := by
  intro θ
  simp only [boundary,periodic_circleMap 0 r θ]

theorem periodic_residue (f : ℂ → ℂ) (r : ℝ) (γ : ℂ) {d : ℕ} [NeZero d] (n : ℤ) :
    Function.Periodic (residue f r γ d n) (2*π) :=
  PlateauResidueProjection.periodic_projected (periodic_boundary f r γ) n

def deletedSet (n : ℕ) (K : ℤ) : Finset ℤ := Finset.Icc (-((n:ℤ)+1)) (K-1)

def cleaned (f : ℂ → ℂ) (r : ℝ) (γ : ℂ) (d n : ℕ) (z : ℂ) (β : ℝ) (K : ℤ) : ℝ → ℂ :=
  remove (prepared (residue f r γ d (n:ℤ)) z β) (deletedSet n K)

theorem continuous_cleaned {f : ℂ → ℂ} (hf : Continuous f)
    (r : ℝ) (γ : ℂ) (d n : ℕ) (z : ℂ) (β : ℝ) (K : ℤ) :
    Continuous (cleaned f r γ d n z β K) :=
  continuous_remove (continuous_prepared (continuous_residue hf r γ d n) z β) _

theorem periodic_cleaned (f : ℂ → ℂ) (r : ℝ) (γ : ℂ) {d : ℕ} [NeZero d]
    (n : ℕ) (z : ℂ) (β : ℝ) (K : ℤ) : Function.Periodic (cleaned f r γ d n z β K) (2*π) :=
  periodic_remove (periodic_prepared (periodic_residue f r γ (n:ℤ)) z β) _

theorem coeff_prepared_below {f : ℂ → ℂ} (hf : Differentiable ℂ f) {r : ℝ} (hr : 0<r)
    (γ : ℂ) {d : ℕ} [NeZero d] (n : ℕ) (z : ℂ) (β : ℝ) (k : ℤ)
    (hk : k< -((n:ℤ)+1)) : coeff (prepared (residue f r γ d (n:ℤ)) z β) k=0 := by
  have hd : (1:ℤ) ≤ d := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne d)
  have hj : (n:ℤ)+(d:ℤ)*k<0 := by
    have hp := mul_nonpos_of_nonneg_of_nonpos (sub_nonneg.mpr hd) (by omega : k ≤ 0)
    nlinarith
  rw [coeff_prepared (continuous_residue hf.continuous r γ d n)
    (periodic_residue f r γ (n:ℤ)),coeff_residue_vanishes hf hr γ _ _ hj]
  simp

theorem coeff_cleaned {f : ℂ → ℂ} (hf : Differentiable ℂ f) {r : ℝ} (hr : 0<r)
    (γ : ℂ) {d : ℕ} [NeZero d] (n : ℕ) (z : ℂ) (β : ℝ) (K k : ℤ) :
    coeff (cleaned f r γ d n z β K) k=
      if k<K then 0 else ((z*(Fejer.character k β*(Mt51a.cc f r ((n:ℤ)+(d:ℤ)*k)/γ))).re:ℂ) := by
  have hc := continuous_prepared (continuous_residue hf.continuous r γ d n) z β
  unfold cleaned deletedSet
  by_cases hk : k<K
  · rw [if_pos hk]
    exact coeff_remove_below hc _ _ _ (coeff_prepared_below hf hr γ n z β) hk
  · rw [if_neg hk,coeff_remove_above hc _ _ _ (by omega),
      coeff_prepared (continuous_residue hf.continuous r γ d n)
        (periodic_residue f r γ (n:ℤ)),coeff_residue hf hr]

theorem coeff_cleaned_below {f : ℂ → ℂ} (hf : Differentiable ℂ f) {r : ℝ} (hr : 0<r)
    (γ : ℂ) {d : ℕ} [NeZero d] (n : ℕ) (z : ℂ) (β : ℝ) (K k : ℤ) (hk : k<K) :
    coeff (cleaned f r γ d n z β K) k=0 := by rw [coeff_cleaned hf hr,if_pos hk]

theorem norm_cleaned_coefficient_le {f : ℂ → ℂ} (hf : Differentiable ℂ f)
    {r : ℝ} (hr : 0<r) (γ : ℂ) {d : ℕ} [NeZero d] (n : ℕ)
    {z : ℂ} (hz : ‖z‖=1) (β : ℝ) (K k : ℤ) :
    ‖coeff (cleaned f r γ d n z β K) k‖ ≤ ‖Mt51a.cc f r ((n:ℤ)+(d:ℤ)*k)/γ‖ := by
  rw [coeff_cleaned hf hr]
  split_ifs
  · simpa using norm_nonneg (Mt51a.cc f r ((n:ℤ)+(d:ℤ)*k)/γ)
  · rw [Complex.norm_real,Real.norm_eq_abs]
    apply (Complex.abs_re_le_norm _).trans
    simp [norm_mul,hz]

theorem cleaned_coefficients_unit {f : ℂ → ℂ} (hf : Differentiable ℂ f)
    {r : ℝ} (hr : 0<r) {M : ℕ} (hM : Mt51a.IsMax f r M)
    {γ : ℂ} (hγ : ‖γ‖=Mt51a.term f r M) {d : ℕ} [NeZero d] (n : ℕ)
    {z : ℂ} (hz : ‖z‖=1) (β : ℝ) (K k : ℤ) :
    ‖coeff (cleaned f r γ d n z β K) k‖ ≤ 1 := by
  apply (norm_cleaned_coefficient_le hf hr γ n hz β K k).trans
  rw [norm_div,hγ,div_le_one (Mt51a.term_pos hr hM.1)]
  exact Mt51a.norm_cc_le hr.le hM _

/-- The actual two residue profiles, after one common rotation, independent
unit phases, real averaging and the stipulated deletions, satisfy cap C1
at every later knot whenever q≤1/2500. -/
theorem cleaned_two_cap {f : ℂ → ℂ} (hf : Differentiable ℂ f)
    {t r v : ℝ} (ht : 0<t) (htr : t ≤ r) (hrv : r ≤ v)
    {N d E : ℕ} [NeZero d] (hE : 0<E) (hEd : E<d) (hN : Mt51a.IsMax f t N)
    {γ : ℂ} (hγ : Mt51a.term f v N ≤ ‖γ‖)
    (hcap : Mt51a.maxModulus f v ≤ originalCap*‖γ‖)
    (hq : (t/r)^d ≤ 1/2500) {z w : ℂ} (hz : ‖z‖=1) (hw : ‖w‖=1) (β θ : ℝ) :
    ‖cleaned f v γ d N z β 0 θ‖^2+
      ‖cleaned f v γ d (N+E) w β (-1) θ‖^2 ≤ PlateauP.cap^2 := by
  have hr := ht.trans_le htr
  have hv := hr.trans_le hrv
  have hγ0 : γ ≠ 0 := norm_pos_iff.mp ((Mt51a.term_pos hv hN.1).trans_le hγ)
  have hraw : ∀ θ, ‖residue f v γ d (N:ℤ) θ‖^2+
      ‖residue f v γ d ((N+E:ℕ):ℤ) θ‖^2 ≤ originalCap^2 := by
    intro θ
    simpa only [Nat.cast_add] using plateau_residue_cap hf.continuous hv.le hγ0 hcap hE hEd (N:ℤ) θ
  have hc := prepared_two_cap hraw hz hw β
  have hq0 : 0 ≤ (t/r)^d := pow_nonneg (div_nonneg ht.le hr.le) _
  unfold cleaned
  apply removed_two_cap_at_C1 hq0 hq hc (deletedSet N 0) (deletedSet (N+E) (-1)) 0 (-1)
  · intro k hk
    have hh := (Finset.mem_Icc.mp hk).2
    omega
  · intro k hk
    have hh := (Finset.mem_Icc.mp hk).2
    omega
  · intro k hk
    have hh := (Finset.mem_Icc.mp hk).2
    have hk0 : k<0 := by omega
    apply (norm_coeff_prepared_le (continuous_residue hf.continuous v γ d N)
      (periodic_residue f v γ (N:ℤ)) hz β k).trans
    simpa only [zero_sub] using first_residue_decay hf ht hr hrv hN hγ k hk0
  · intro k hk
    have hh := (Finset.mem_Icc.mp hk).2
    have hk0 : k< -1 := by omega
    apply (norm_coeff_prepared_le (continuous_residue hf.continuous v γ d (N+E))
      (periodic_residue f v γ ((N+E:ℕ):ℤ)) hw β k).trans
    simpa only [Nat.cast_add] using second_residue_decay hf ht htr hrv hEd hN hγ k hk0

end
end Erdos513.PlateauTruncatedResidues
