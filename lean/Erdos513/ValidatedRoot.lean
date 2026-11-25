/-
A genuine validated-Newton existence and uniqueness theorem. Residual and
derivative bounds imply that x ↦ x-J(F(x)) contracts a closed ball into itself;
Banach's theorem supplies the root. No fixed point or numerical certificate
is assumed.

Prepared for the theta parameter equations associated with
Howe--Huffman--Kohlmeyer--Kruer, Hexagon2611.00583v1.
New formalization prepared with AI assistance.
-/
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Normed.Module.FiniteDimension
import Mathlib.Topology.MetricSpace.Contracting
import Mathlib.Tactic

namespace Erdos513.ValidatedRoot

open Set Metric

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

def newtonMap (F : E → E) (J : E →L[ℝ] E) (x : E) : E := x-J (F x)

theorem newtonMap_hasFDerivAt {F : E → E} {J D : E →L[ℝ] E} {x : E}
    (hF : HasFDerivAt F D x) :
    HasFDerivAt (newtonMap F J) (ContinuousLinearMap.id ℝ E-J.comp D) x := by
  exact (hasFDerivAt_id x).sub (J.hasFDerivAt.comp x hF)

/-- The actual derivative bound produces the Lipschitz estimate on the
closed ball. No Lipschitz or contraction hypothesis is assumed. -/
theorem newtonMap_norm_sub_le {F : E → E} {J : E →L[ℝ] E}
    {DF : E → E →L[ℝ] E} {c : E} {r k : ℝ}
    (hF : ∀ x ∈ closedBall c r, HasFDerivAt F (DF x) x)
    (hD : ∀ x ∈ closedBall c r, ‖ContinuousLinearMap.id ℝ E-J.comp (DF x)‖ ≤ k)
    {x y : E} (hx : x ∈ closedBall c r) (hy : y ∈ closedBall c r) :
    ‖newtonMap F J x-newtonMap F J y‖ ≤ k*‖x-y‖ := by
  exact (convex_closedBall c r).norm_image_sub_le_of_norm_hasFDerivWithin_le
    (fun z hz => (newtonMap_hasFDerivAt (hF z hz)).hasFDerivWithinAt) hD hy hx

theorem newtonMap_center_norm (F : E → E) (J : E →L[ℝ] E) (c : E) :
    ‖newtonMap F J c-c‖ = ‖J (F c)‖ := by
  rw [newtonMap,show c-J (F c)-c = -J (F c) by abel,norm_neg]

/-- The residual and radius inequality prove forward invariance of the
closed ball under the actual preconditioned Newton map. -/
theorem newtonMap_mapsTo_closedBall {F : E → E} {J : E →L[ℝ] E}
    {DF : E → E →L[ℝ] E} {c : E} {r eta k : ℝ}
    (hr : 0 ≤ r)
    (hF : ∀ x ∈ closedBall c r, HasFDerivAt F (DF x) x)
    (hres : ‖J (F c)‖ ≤ eta)
    (hD : ∀ x ∈ closedBall c r, ‖ContinuousLinearMap.id ℝ E-J.comp (DF x)‖ ≤ k)
    (hball : eta+k*r ≤ r) :
    MapsTo (newtonMap F J) (closedBall c r) (closedBall c r) := by
  have hc : c ∈ closedBall c r := mem_closedBall_self hr
  have hk : 0 ≤ k := (norm_nonneg _).trans (hD c hc)
  intro x hx
  change dist (newtonMap F J x) c ≤ r
  rw [dist_eq_norm]
  have hxr : ‖x-c‖ ≤ r := by simpa only [mem_closedBall,dist_eq_norm] using hx
  calc
    ‖newtonMap F J x-c‖ ≤ ‖newtonMap F J x-newtonMap F J c‖+‖newtonMap F J c-c‖ := by
      simpa using norm_add_le (newtonMap F J x-newtonMap F J c) (newtonMap F J c-c)
    _ ≤ k*‖x-c‖+eta := add_le_add (newtonMap_norm_sub_le hF hD hx hc)
      (by rw [newtonMap_center_norm]; exact hres)
    _ ≤ k*r+eta := add_le_add (mul_le_mul_of_nonneg_left hxr hk) le_rfl
    _ ≤ r := by linarith only [hball]

/-- Every zero is a fixed point of the actual iteration. -/
theorem newtonMap_eq_self_of_root {F : E → E} {J : E →L[ℝ] E} {x : E} (hx : F x = 0) :
    newtonMap F J x = x := by simp [newtonMap,hx]

/-- Injectivity of the preconditioner makes every fixed point a genuine root. -/
theorem root_of_newtonMap_eq_self {F : E → E} {J : E →L[ℝ] E} {x : E}
    (hJ : Function.Injective J) (hx : newtonMap F J x = x) : F x = 0 := by
  have hz : J (F x) = 0 := sub_eq_self.mp hx
  apply hJ
  simpa only [map_zero] using hz

theorem root_unique_in_closedBall {F : E → E} {J : E →L[ℝ] E}
    {DF : E → E →L[ℝ] E} {c : E} {r k : ℝ}
    (hF : ∀ x ∈ closedBall c r, HasFDerivAt F (DF x) x)
    (hD : ∀ x ∈ closedBall c r, ‖ContinuousLinearMap.id ℝ E-J.comp (DF x)‖ ≤ k)
    (hk : k < 1) {x y : E}
    (hx : x ∈ closedBall c r) (hy : y ∈ closedBall c r)
    (hFx : F x = 0) (hFy : F y = 0) : x = y := by
  have h := newtonMap_norm_sub_le hF hD hx hy
  rw [newtonMap_eq_self_of_root hFx,newtonMap_eq_self_of_root hFy] at h
  have hz : ‖x-y‖ = 0 := by nlinarith [norm_nonneg (x-y)]
  exact sub_eq_zero.mp (norm_eq_zero.mp hz)

section Complete

variable [CompleteSpace E]

/-- Validated-Newton existence and uniqueness on a closed ball in any real
Banach space. All contraction and self-map hypotheses are derived from the
actual function, derivative, residual and radius bounds. -/
theorem existsUnique_root_closedBall {F : E → E} {J : E →L[ℝ] E}
    {DF : E → E →L[ℝ] E} {c : E} {r eta k : ℝ}
    (hJ : Function.Injective J) (hr : 0 ≤ r)
    (hF : ∀ x ∈ closedBall c r, HasFDerivAt F (DF x) x)
    (hres : ‖J (F c)‖ ≤ eta)
    (hD : ∀ x ∈ closedBall c r, ‖ContinuousLinearMap.id ℝ E-J.comp (DF x)‖ ≤ k)
    (hk : k < 1) (hball : eta+k*r ≤ r) :
    ∃! x, x ∈ closedBall c r ∧ F x = 0 := by
  have hc : c ∈ closedBall c r := mem_closedBall_self hr
  have hk0 : 0 ≤ k := (norm_nonneg _).trans (hD c hc)
  let K : NNReal := ⟨k,hk0⟩
  have hself := newtonMap_mapsTo_closedBall hr hF hres hD hball
  have hcontract : ContractingWith K (hself.restrict (newtonMap F J) (closedBall c r) (closedBall c r)) := by
    constructor
    · exact hk
    · apply LipschitzWith.of_dist_le_mul
      intro x y
      change dist (newtonMap F J x.val) (newtonMap F J y.val) ≤ k*dist x.val y.val
      simpa only [dist_eq_norm] using newtonMap_norm_sub_le hF hD x.property y.property
  obtain ⟨x,hx,hfixed,-⟩ := hcontract.exists_fixedPoint' isClosed_closedBall.isComplete hself hc
    (edist_ne_top c (newtonMap F J c))
  have hroot := root_of_newtonMap_eq_self hJ hfixed
  refine ⟨x,⟨hx,hroot⟩,?_⟩
  intro y hy
  exact root_unique_in_closedBall hF hD hk hy.1 hx hy.2 hroot

/-- Direct interface for an invertible continuous linear preconditioner. -/
theorem existsUnique_root_closedBall_equiv {F : E → E} (J : E ≃L[ℝ] E)
    {DF : E → E →L[ℝ] E} {c : E} {r eta k : ℝ}
    (hr : 0 ≤ r)
    (hF : ∀ x ∈ closedBall c r, HasFDerivAt F (DF x) x)
    (hres : ‖J (F c)‖ ≤ eta)
    (hD : ∀ x ∈ closedBall c r,
      ‖ContinuousLinearMap.id ℝ E-J.toContinuousLinearMap.comp (DF x)‖ ≤ k)
    (hk : k < 1) (hball : eta+k*r ≤ r) :
    ∃! x, x ∈ closedBall c r ∧ F x = 0 :=
  existsUnique_root_closedBall J.injective hr hF hres hD hk hball

end Complete

/-- Every root in the validated ball obeys the sharper a posteriori enclosure. -/
theorem root_distance_le_residual {F : E → E} {J : E →L[ℝ] E}
    {DF : E → E →L[ℝ] E} {c : E} {r eta k : ℝ}
    (hr : 0 ≤ r)
    (hF : ∀ x ∈ closedBall c r, HasFDerivAt F (DF x) x)
    (hres : ‖J (F c)‖ ≤ eta)
    (hD : ∀ x ∈ closedBall c r, ‖ContinuousLinearMap.id ℝ E-J.comp (DF x)‖ ≤ k)
    (hk : k < 1) {x : E} (hx : x ∈ closedBall c r) (hroot : F x = 0) :
    ‖x-c‖ ≤ eta/(1-k) := by
  have hc : c ∈ closedBall c r := mem_closedBall_self hr
  have h : ‖x-c‖ ≤ k*‖x-c‖+eta := by
    calc
      ‖x-c‖ = ‖newtonMap F J x-c‖ := by rw [newtonMap_eq_self_of_root hroot]
      _ ≤ ‖newtonMap F J x-newtonMap F J c‖+‖newtonMap F J c-c‖ := by
        simpa using norm_add_le (newtonMap F J x-newtonMap F J c) (newtonMap F J c-c)
      _ ≤ k*‖x-c‖+eta := add_le_add (newtonMap_norm_sub_le hF hD hx hc)
        (by rw [newtonMap_center_norm]; exact hres)
  apply (le_div_iff₀ (sub_pos.mpr hk)).mpr
  nlinarith only [h]

theorem injective_of_norm_id_sub_le {A : E →L[ℝ] E} {k : ℝ}
    (hA : ‖ContinuousLinearMap.id ℝ E-A‖ ≤ k) (hk : k < 1) :
    Function.Injective A := by
  intro x y hxy
  have hz : A (x-y) = 0 := by rw [map_sub,hxy,sub_self]
  have heq : (ContinuousLinearMap.id ℝ E-A) (x-y) = x-y := by simp [hz]
  have hn : ‖x-y‖ ≤ k*‖x-y‖ := by
    calc
      ‖x-y‖ = ‖(ContinuousLinearMap.id ℝ E-A) (x-y)‖ := by rw [heq]
      _ ≤ ‖ContinuousLinearMap.id ℝ E-A‖*‖x-y‖ := (ContinuousLinearMap.id ℝ E-A).le_opNorm _
      _ ≤ k*‖x-y‖ := mul_le_mul_of_nonneg_right hA (norm_nonneg _)
  have hn0 : ‖x-y‖ = 0 := by nlinarith [norm_nonneg (x-y)]
  exact sub_eq_zero.mp (norm_eq_zero.mp hn0)

section FiniteDimensional

variable [FiniteDimensional ℝ E]

/-- In finite dimension the same derivative certificate already forces the
preconditioner to be injective, so no independent invertibility certificate
is necessary. -/
theorem preconditioner_injective {J D : E →L[ℝ] E} {k : ℝ}
    (hD : ‖ContinuousLinearMap.id ℝ E-J.comp D‖ ≤ k) (hk : k < 1) :
    Function.Injective J := by
  have hcomp := injective_of_norm_id_sub_le hD hk
  have hsurj : Function.Surjective (J.comp D) :=
    LinearMap.surjective_of_injective (f:=(J.comp D).toLinearMap) hcomp
  have hJsurj : Function.Surjective J := by
    intro y
    obtain ⟨x,hx⟩ := hsurj y
    exact ⟨D x,hx⟩
  exact (LinearMap.injective_iff_surjective (f:=J.toLinearMap)).mpr hJsurj

/-- Validated-Newton theorem for finite-dimensional real normed spaces. Every
analytic and numerical certificate premise is explicit, and the preconditioner
needs no separately assumed inverse. -/
theorem existsUnique_root_closedBall_finiteDimensional {F : E → E} {J : E →L[ℝ] E}
    {DF : E → E →L[ℝ] E} {c : E} {r eta k : ℝ}
    (hr : 0 ≤ r)
    (hF : ∀ x ∈ closedBall c r, HasFDerivAt F (DF x) x)
    (hres : ‖J (F c)‖ ≤ eta)
    (hD : ∀ x ∈ closedBall c r, ‖ContinuousLinearMap.id ℝ E-J.comp (DF x)‖ ≤ k)
    (hk : k < 1) (hball : eta+k*r ≤ r) :
    ∃! x, x ∈ closedBall c r ∧ F x = 0 := by
  have hJ := preconditioner_injective (hD c (mem_closedBall_self hr)) hk
  exact existsUnique_root_closedBall hJ hr hF hres hD hk hball

/-- Existence with both the certified ball and the sharper residual enclosure,
together with uniqueness among all roots in the certified ball. -/
theorem exists_root_with_enclosure {F : E → E} {J : E →L[ℝ] E}
    {DF : E → E →L[ℝ] E} {c : E} {r eta k : ℝ}
    (hr : 0 ≤ r)
    (hF : ∀ x ∈ closedBall c r, HasFDerivAt F (DF x) x)
    (hres : ‖J (F c)‖ ≤ eta)
    (hD : ∀ x ∈ closedBall c r, ‖ContinuousLinearMap.id ℝ E-J.comp (DF x)‖ ≤ k)
    (hk : k < 1) (hball : eta+k*r ≤ r) :
    ∃ x ∈ closedBall c r, F x = 0 ∧ ‖x-c‖ ≤ eta/(1-k) ∧
      ∀ y ∈ closedBall c r, F y = 0 → y = x := by
  obtain ⟨x,⟨hx,hroot⟩,hunique⟩ :=
    existsUnique_root_closedBall_finiteDimensional hr hF hres hD hk hball
  exact ⟨x,hx,hroot,root_distance_le_residual hr hF hres hD hk hx hroot,
    fun y hy hFy => hunique y ⟨hy,hFy⟩⟩

end FiniteDimensional

/-- The standard norm on a finite real coordinate space is the sup norm,
so a closed ball is exactly the coordinate box used by interval certificates. -/
theorem mem_closedBall_pi_iff {n : ℕ} {x c : Fin n → ℝ} {r : ℝ} (hr : 0 ≤ r) :
    x ∈ closedBall c r ↔ ∀ i, |x i-c i| ≤ r := by
  simp only [mem_closedBall,dist_pi_le_iff hr,Real.dist_eq]

/-- Direct interval-box interface, including `Fin 3 → ℝ` for the theta system.
The operator norm in the derivative certificate is the actual induced sup
norm. No numerical premise is automatically assumed verified. -/
theorem existsUnique_root_fin_box {n : ℕ} {F : (Fin n → ℝ) → (Fin n → ℝ)}
    {J : (Fin n → ℝ) →L[ℝ] (Fin n → ℝ)}
    {DF : (Fin n → ℝ) → (Fin n → ℝ) →L[ℝ] (Fin n → ℝ)}
    {c : Fin n → ℝ} {r eta k : ℝ}
    (hr : 0 ≤ r)
    (hF : ∀ x, (∀ i, |x i-c i| ≤ r) → HasFDerivAt F (DF x) x)
    (hres : ‖J (F c)‖ ≤ eta)
    (hD : ∀ x, (∀ i, |x i-c i| ≤ r) →
      ‖ContinuousLinearMap.id ℝ (Fin n → ℝ)-J.comp (DF x)‖ ≤ k)
    (hk : k < 1) (hbox : eta+k*r ≤ r) :
    ∃! x, (∀ i, |x i-c i| ≤ r) ∧ F x = 0 := by
  have h := existsUnique_root_closedBall_finiteDimensional hr
    (fun x hx => hF x ((mem_closedBall_pi_iff hr).mp hx)) hres
    (fun x hx => hD x ((mem_closedBall_pi_iff hr).mp hx)) hk hbox
  simpa only [mem_closedBall_pi_iff hr] using h

end Erdos513.ValidatedRoot
