/-
Parameter interpolation with exact second-derivative allowances for the
Section8 three-knot certificates. The tensor-box bound is proved by induction
on the coordinates, including shared faces and zero/one endpoints.
Prepared with AI assistance.
-/
import Erdos513.SurrogateNormsDirectedQuadrature

namespace Erdos513.SurrogateParameter

open Set MeasureTheory SurrogateInterpolation
open scoped BigOperators Topology

noncomputable section

variable {ι : Type*} [Fintype ι]

def unitBox (x : ι → ℝ) : Prop := ∀ i, x i ∈ Icc (0:ℝ) 1
def isCorner (x : ι → ℝ) : Prop := ∀ i, x i=0 ∨ x i=1

theorem unitBox_update [DecidableEq ι] {x : ι → ℝ} (hx : unitBox x)
    (i : ι) {r : ℝ} (hr : r ∈ Icc (0:ℝ) 1) : unitBox (Function.update x i r) := by
  intro j
  by_cases hji : j=i
  · subst j
    simpa using hr
  · simpa [Function.update_of_ne hji] using hx j

/-- Repeated one-coordinate interpolation gives exactly the sum of the
one-coordinate error allowances. No interior point is omitted. -/
theorem tensor_lower_bound [DecidableEq ι] (G : (ι → ℝ) → ℝ) (err : ι → ℝ) {m : ℝ}
    (hcorner : ∀ x, isCorner x → m ≤ G x)
    (hline : ∀ x, unitBox x → ∀ i,
      (1-x i)*G (Function.update x i 0)+x i*G (Function.update x i 1)-err i ≤ G x)
    (x : ι → ℝ) (hx : unitBox x) : m-(∑ i, err i) ≤ G x := by
  classical
  have haux (s : Finset ι) : ∀ y : ι → ℝ, unitBox y →
      (∀ i, i∉s → y i=0 ∨ y i=1) → m-(∑ i ∈ s, err i) ≤ G y := by
    induction s using Finset.induction_on with
    | empty =>
      intro y hy hc
      simpa using hcorner y (fun i => hc i (by simp))
    | @insert i s hi ih =>
      intro y hy hc
      have hy0 := unitBox_update hy i (by norm_num : (0:ℝ) ∈ Icc 0 1)
      have hy1 := unitBox_update hy i (by norm_num : (1:ℝ) ∈ Icc 0 1)
      have h0 := ih (Function.update y i 0) hy0 (by
        intro j hj
        by_cases hji : j=i
        · subst j
          simp
        · simpa [Function.update_of_ne hji] using hc j (by simp [hj,hji]))
      have h1 := ih (Function.update y i 1) hy1 (by
        intro j hj
        by_cases hji : j=i
        · subst j
          simp
        · simpa [Function.update_of_ne hji] using hc j (by simp [hj,hji]))
      have hm0 := mul_le_mul_of_nonneg_left h0 (sub_nonneg.mpr (hy i).2)
      have hm1 := mul_le_mul_of_nonneg_left h1 (hy i).1
      have hl := hline y hy i
      rw [Finset.sum_insert hi]
      nlinarith only [hm0,hm1,hl]
  exact haux Finset.univ x hx (fun i hi => False.elim (hi (Finset.mem_univ i)))

section Curves

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]

def rescale (a b s : ℝ) : ℝ := a+(b-a)*s

theorem rescale_mem {a b s : ℝ} (hab : a ≤ b) (hs : s ∈ Icc (0:ℝ) 1) :
    rescale a b s ∈ Icc a b := by
  unfold rescale
  constructor <;> nlinarith [mul_nonneg (sub_nonneg.mpr hab) hs.1,
    mul_nonneg (sub_nonneg.mpr hab) (sub_nonneg.mpr hs.2)]

theorem rescale_hasDerivAt (a b s : ℝ) : HasDerivAt (rescale a b) (b-a) s := by
  change HasDerivAt (fun t => a+(b-a)*t) (b-a) s
  convert ((hasDerivAt_id s).const_mul (b-a)).const_add a using 1 <;> simp only [mul_one,id_eq]

/-- The affine remainder on an actual parameter interval carries its squared
width, rather than a normalized-coordinate assumption. -/
theorem norm_interpolate_interval_le {f f' f'' : ℝ → E} {a b : ℝ} (hab : a ≤ b)
    (hf : ∀ t ∈ Icc a b, HasDerivAt f (f' t) t)
    (hf' : ∀ t ∈ Icc a b, HasDerivAt f' (f'' t) t)
    (hc : ContinuousOn f'' (Icc a b)) {D s : ℝ} (hs : s ∈ Icc (0:ℝ) 1)
    (hD : ∀ t ∈ Icc a b, ‖f'' t‖ ≤ D) :
    ‖(1-s) • f a+s • f b-f (rescale a b s)‖ ≤ (b-a)^2*D/8 := by
  let g := fun t => f (rescale a b t)
  let g' := fun t => (b-a) • f' (rescale a b t)
  let g'' := fun t => (b-a)^2 • f'' (rescale a b t)
  have hg : ∀ t ∈ Icc (0:ℝ) 1, HasDerivAt g (g' t) t := by
    intro t ht
    exact (hf _ (rescale_mem hab ht)).scomp t (rescale_hasDerivAt a b t)
  have hg' : ∀ t ∈ Icc (0:ℝ) 1, HasDerivAt g' (g'' t) t := by
    intro t ht
    simpa only [g',g'',smul_smul,pow_two,Function.comp_def,Pi.smul_def] using
      ((hf' _ (rescale_mem hab ht)).scomp t (rescale_hasDerivAt a b t)).const_smul (b-a)
  have hgc : ContinuousOn g'' (Icc (0:ℝ) 1) :=
    (hc.comp (by unfold rescale; fun_prop) (fun t ht => rescale_mem hab ht)).const_smul _
  have hgb : ∀ t ∈ Icc (0:ℝ) 1, ‖g'' t‖ ≤ (b-a)^2*D := by
    intro t ht
    dsimp [g'']
    rw [norm_smul,Real.norm_eq_abs,abs_of_nonneg (sq_nonneg _)]
    exact mul_le_mul_of_nonneg_left (hD _ (rescale_mem hab ht)) (sq_nonneg _)
  have h := norm_affine_sub_le_eighth hg hg' hgc hs hgb
  simpa only [affine,g,rescale,mul_zero,add_zero,mul_one,add_sub_cancel] using h

variable {κ : Type*} [Fintype κ]

/-- The source's fixed-row margin allowance, with actual numerator and vector
coefficient curves. The coefficient norm can be a circle-mean norm once its
convexity and coefficient Lipschitz estimate have been proved. -/
theorem margin_interpolation_lower {ψ : E → ℝ}
    (hψ : ConvexOn ℝ Set.univ ψ) (hLip : ∀ p q, ψ p-ψ q ≤ ‖p-q‖)
    (N N' N'' : ℝ → ℝ) (P P' P'' : κ → ℝ → E)
    (hN : ∀ t ∈ Icc (0:ℝ) 1, HasDerivAt N (N' t) t)
    (hN' : ∀ t ∈ Icc (0:ℝ) 1, HasDerivAt N' (N'' t) t)
    (hcN : ContinuousOn N'' (Icc (0:ℝ) 1))
    (hP : ∀ k t, t ∈ Icc (0:ℝ) 1 → HasDerivAt (P k) (P' k t) t)
    (hP' : ∀ k t, t ∈ Icc (0:ℝ) 1 → HasDerivAt (P' k) (P'' k t) t)
    (hcP : ∀ k, ContinuousOn (P'' k) (Icc (0:ℝ) 1))
    {DN C s : ℝ} (DP : κ → ℝ) (hC : 0 ≤ C) (hs : s ∈ Icc (0:ℝ) 1)
    (hbN : ∀ t ∈ Icc (0:ℝ) 1, |N'' t| ≤ DN)
    (hbP : ∀ k t, t ∈ Icc (0:ℝ) 1 → ‖P'' k t‖ ≤ DP k) :
    (1-s)*(N 0-C*∑ k, ψ (P k 0))+s*(N 1-C*∑ k, ψ (P k 1))-
      (DN+C*∑ k, DP k)/8 ≤ N s-C*∑ k, ψ (P k s) := by
  have hn := norm_affine_sub_le_eighth hN hN' hcN hs hbN
  simp only [affine,smul_eq_mul,Real.norm_eq_abs] at hn
  have hnl := (abs_le.mp hn).2
  have hp (k : κ) := convex_value_le_affine_eighth hψ (L:=1) (by norm_num)
    (by simpa using hLip) (hP k) (hP' k) (hcP k) hs (hbP k)
  have hpSum := Finset.sum_le_sum (s:=Finset.univ) (fun k _ => hp k)
  simp only [one_mul,Finset.sum_add_distrib,← Finset.mul_sum,← Finset.sum_div] at hpSum
  have hpm := mul_le_mul_of_nonneg_left hpSum hC
  nlinarith only [hnl,hpm]

end Curves
end
end Erdos513.SurrogateParameter
