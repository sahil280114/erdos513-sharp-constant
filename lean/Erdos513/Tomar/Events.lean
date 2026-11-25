/-
Derived from Tejasvi Singh Tomar, maximum-term-bound, tag v4,
commit 2c3f8bb7f3e16ef63625bc62760ec8ebd6191db1.
Source: https://github.com/tejasvi/maximum-term-bound
License: Apache-2.0; see vendor/maximum-term-bound/LICENSE.
Modification (24 November 2026): imports use the local Erdos513.Tomar prefix.
The mathematical declarations and proofs are otherwise unchanged at this stage.
-/
/-
Events of the Newton polygon (Section 3.1 of the paper): for a transcendental entire function and
every `R₀` there are radii `R₀ ≤ r₀ ≤ r₁` and indices `n₀ < n₁ < n₂` such that `n₀, n₁` attain the
maximum term at `r₀` and `n₁, n₂` attain it at `r₁`. This is all the proof uses of the polygon:
(E1) is the definition of `μ`, (E2) is the attainment, and (E3) is `c_k(r₁) = c_k(r₀) (r₁/r₀)^k`.
-/
import Erdos513.Tomar.Dual
import Mathlib.Analysis.Complex.TaylorSeries

namespace Mt51a

open Complex Filter Metric Topology Set
open scoped Real

variable {f : ℂ → ℂ}

/-- `|a_k| r^k`. -/
noncomputable def term (f : ℂ → ℂ) (r : ℝ) (k : ℕ) : ℝ := ‖coeff f k‖ * r ^ k

/-- `k` attains the maximum term at `r`. -/
def IsMax (f : ℂ → ℂ) (r : ℝ) (k : ℕ) : Prop := coeff f k ≠ 0 ∧ ∀ j, term f r j ≤ term f r k

/-- The Taylor term of an entire function at `0`, in our notation. -/
theorem taylor_term_eq (z : ℂ) (n : ℕ) :
    (n.factorial : ℂ)⁻¹ • (z - 0) ^ n • iteratedDeriv n f 0 = coeff f n * z ^ n := by
  simp only [coeff, smul_eq_mul, sub_zero]
  ring

theorem hasSum_coeff (hf : Differentiable ℂ f) (z : ℂ) :
    HasSum (fun n => coeff f n * z ^ n) (f z) := by
  have h := Complex.hasSum_taylorSeries_of_entire hf 0 z
  simpa only [taylor_term_eq] using h

/-- The terms `|a_k| r^k` tend to `0`. -/
theorem tendsto_term (hf : Differentiable ℂ f) {r : ℝ} (hr : 0 ≤ r) :
    Tendsto (term f r) atTop (𝓝 0) := by
  have h := ((hasSum_coeff hf (r : ℂ)).summable.tendsto_atTop_zero).norm
  rw [norm_zero] at h
  refine h.congr (fun n => ?_)
  simp only [term, norm_mul, norm_pow, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg hr]

theorem term_nonneg (r : ℝ) (hr : 0 ≤ r) (k : ℕ) : 0 ≤ term f r k :=
  mul_nonneg (norm_nonneg _) (pow_nonneg hr k)

theorem term_pos {r : ℝ} (hr : 0 < r) {k : ℕ} (hk : coeff f k ≠ 0) : 0 < term f r k :=
  mul_pos (norm_pos_iff.mpr hk) (pow_pos hr k)

theorem continuous_term (k : ℕ) : Continuous (fun r => term f r k) :=
  continuous_const.mul (continuous_pow k)

/-- A transcendental entire function has nonzero coefficients of arbitrarily large index. -/
theorem exists_coeff_ne_zero_ge (hf : IsTranscendentalEntire f) (N : ℕ) :
    ∃ k, N ≤ k ∧ coeff f k ≠ 0 := by
  by_contra hcon
  push Not at hcon
  obtain ⟨z, hz⟩ := hf.2 (∑ k ∈ Finset.range N, Polynomial.C (coeff f k) * Polynomial.X ^ k)
  apply hz
  rw [Polynomial.eval_finsetSum]
  simp only [Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_pow, Polynomial.eval_X]
  refine (hasSum_coeff hf.1 z).unique (hasSum_sum_of_ne_finset_zero ?_)
  intro k hk
  rw [Finset.mem_range, not_lt] at hk
  rw [hcon k hk, zero_mul]

/-- The maximum term is attained. -/
theorem exists_isMax (hf : Differentiable ℂ f) {r : ℝ} (hr : 0 < r) {k₀ : ℕ}
    (hk₀ : coeff f k₀ ≠ 0) : ∃ k, IsMax f r k := by
  have hε := term_pos hr hk₀ (f := f)
  obtain ⟨N, hN⟩ := eventually_atTop.mp
    ((tendsto_term hf hr.le).eventually (gt_mem_nhds hε))
  have hk₀N : k₀ < N := by
    by_contra h
    push Not at h
    exact lt_irrefl _ (hN k₀ h)
  obtain ⟨k, hk, hmax⟩ := Finset.exists_max_image (Finset.range N) (term f r)
    ⟨k₀, Finset.mem_range.mpr hk₀N⟩
  have hall : ∀ j, term f r j ≤ term f r k := by
    intro j
    by_cases hj : j < N
    · exact hmax j (Finset.mem_range.mpr hj)
    · push Not at hj
      exact ((hN j hj).trans_le (hmax k₀ (Finset.mem_range.mpr hk₀N))).le
  refine ⟨k, ?_, hall⟩
  intro h0
  have := hall k₀
  simp only [term, h0, norm_zero, zero_mul] at this
  exact absurd this (not_le.mpr hε)

theorem maxTerm_eq_of_isMax {r : ℝ} {k : ℕ} (h : IsMax f r k) : maxTerm f r = term f r k := by
  unfold maxTerm
  apply le_antisymm
  · exact ciSup_le h.2
  · exact le_ciSup (f := fun j => ‖coeff f j‖ * r ^ j) ⟨term f r k, by
      rintro _ ⟨j, rfl⟩
      exact h.2 j⟩ k

/-- Lemma A: the indices that attain the maximum term increase with the radius. -/
theorem isMax_mono {r r' : ℝ} (hr : 0 < r) (hrr : r < r') {k k' : ℕ} (hk : IsMax f r k)
    (hk' : IsMax f r' k') : k ≤ k' := by
  by_contra hlt
  push Not at hlt
  obtain ⟨d, rfl⟩ : ∃ d, k = k' + (d + 1) := ⟨k - k' - 1, by omega⟩
  have hr' : 0 < r' := hr.trans hrr
  have ha : 0 < ‖coeff f (k' + (d + 1))‖ := norm_pos_iff.mpr hk.1
  have ha' : 0 < ‖coeff f k'‖ := norm_pos_iff.mpr hk'.1
  have h1 : ‖coeff f k'‖ * r ^ k' ≤ ‖coeff f (k' + (d + 1))‖ * (r ^ k' * r ^ (d + 1)) := by
    have := hk.2 k'
    simp only [term] at this
    rwa [pow_add r k' (d + 1)] at this
  have h2 : ‖coeff f (k' + (d + 1))‖ * (r' ^ k' * r' ^ (d + 1)) ≤ ‖coeff f k'‖ * r' ^ k' := by
    have := hk'.2 (k' + (d + 1))
    simp only [term] at this
    rwa [pow_add r' k' (d + 1)] at this
  have hpk : 0 < r ^ k' := pow_pos hr k'
  have hpk' : 0 < r' ^ k' := pow_pos hr' k'
  have e1 : ‖coeff f k'‖ ≤ ‖coeff f (k' + (d + 1))‖ * r ^ (d + 1) := by
    have : ‖coeff f k'‖ * r ^ k' ≤ (‖coeff f (k' + (d + 1))‖ * r ^ (d + 1)) * r ^ k' := by
      nlinarith
    exact le_of_mul_le_mul_right this hpk
  have e2 : ‖coeff f (k' + (d + 1))‖ * r' ^ (d + 1) ≤ ‖coeff f k'‖ := by
    have : (‖coeff f (k' + (d + 1))‖ * r' ^ (d + 1)) * r' ^ k' ≤ ‖coeff f k'‖ * r' ^ k' := by
      nlinarith
    exact le_of_mul_le_mul_right this hpk'
  have hpow : r ^ (d + 1) < r' ^ (d + 1) := pow_lt_pow_left₀ hrr hr.le (Nat.succ_ne_zero d)
  nlinarith

/-- Beyond any radius, some index larger than a given `n` attains the maximum term. -/
theorem exists_isMax_gt (hf : IsTranscendentalEntire f) {R : ℝ} (hR : 0 < R) (n : ℕ) :
    ∃ r, R < r ∧ ∃ k, n < k ∧ IsMax f r k := by
  obtain ⟨K, hK, hKne⟩ := exists_coeff_ne_zero_ge hf (n + 1)
  set a := ‖coeff f K‖ with ha_def
  have ha : 0 < a := norm_pos_iff.mpr hKne
  set A := ∑ j ∈ Finset.range (n + 1), ‖coeff f j‖ with hA_def
  have hA : 0 ≤ A := Finset.sum_nonneg (fun j _ => norm_nonneg _)
  set r := max (R + 1) (A / a + 2) with hr_def
  have hrR : R < r := lt_of_lt_of_le (by linarith) (le_max_left _ _)
  have hr1 : 1 ≤ r := le_trans (by linarith [div_nonneg hA ha.le]) (le_max_right _ _)
  have hr0 : 0 < r := by linarith
  have hrA : A < a * r := by
    have h1 : A / a + 2 ≤ r := le_max_right _ _
    have h2 : A / a * a = A := div_mul_cancel₀ A ha.ne'
    nlinarith
  obtain ⟨k, hk⟩ := exists_isMax hf.1 hr0 hKne
  refine ⟨r, hrR, k, ?_, hk⟩
  by_contra hkn
  push Not at hkn
  have h1 : term f r K ≤ term f r k := hk.2 K
  have h2 : term f r k ≤ A * r ^ n := by
    unfold term
    have hc : ‖coeff f k‖ ≤ A :=
      Finset.single_le_sum (f := fun j => ‖coeff f j‖) (fun j _ => norm_nonneg _)
        (Finset.mem_range.mpr (Nat.lt_succ_of_le hkn))
    have hp : r ^ k ≤ r ^ n := pow_le_pow_right₀ hr1 hkn
    calc ‖coeff f k‖ * r ^ k ≤ A * r ^ k := mul_le_mul_of_nonneg_right hc (pow_nonneg hr0.le _)
      _ ≤ A * r ^ n := mul_le_mul_of_nonneg_left hp hA
  have h3 : a * r * r ^ n ≤ term f r K := by
    unfold term
    have hp : r ^ (n + 1) ≤ r ^ K := pow_le_pow_right₀ hr1 hK
    rw [← ha_def]
    calc a * r * r ^ n = a * r ^ (n + 1) := by ring
      _ ≤ a * r ^ K := mul_le_mul_of_nonneg_left hp ha.le
  have hpn : 0 < r ^ n := pow_pos hr0 n
  nlinarith

/-- A fixed index attains the maximum term only on a bounded set of radii. -/
theorem bddAbove_isMax (hf : IsTranscendentalEntire f) (n : ℕ) :
    BddAbove {ρ : ℝ | 0 < ρ ∧ ∀ j, term f ρ j ≤ term f ρ n} := by
  obtain ⟨K, hK, hKne⟩ := exists_coeff_ne_zero_ge hf (n + 1)
  set a := ‖coeff f K‖ with ha_def
  have ha : 0 < a := norm_pos_iff.mpr hKne
  refine ⟨max 1 (‖coeff f n‖ / a + 1), ?_⟩
  rintro ρ ⟨hρ, hmax⟩
  by_contra hlt
  push Not at hlt
  have hρ1 : 1 ≤ ρ := le_trans (le_max_left _ _) hlt.le
  have hρa : ‖coeff f n‖ < a * ρ := by
    have h1 : ‖coeff f n‖ / a + 1 ≤ ρ := le_trans (le_max_right _ _) hlt.le
    have h2 : ‖coeff f n‖ / a * a = ‖coeff f n‖ := div_mul_cancel₀ _ ha.ne'
    nlinarith
  have h1 := hmax K
  unfold term at h1
  have hp : ρ ^ (n + 1) ≤ ρ ^ K := pow_le_pow_right₀ hρ1 hK
  have hpn : 0 < ρ ^ n := pow_pos hρ n
  have : a * ρ * ρ ^ n ≤ ‖coeff f n‖ * ρ ^ n := by
    calc a * ρ * ρ ^ n = a * ρ ^ (n + 1) := by ring
      _ ≤ a * ρ ^ K := mul_le_mul_of_nonneg_left hp ha.le
      _ ≤ ‖coeff f n‖ * ρ ^ n := h1
  nlinarith

theorem not_isMax_lt {r : ℝ} (hr : 0 < r) {n k : ℕ} (hn : IsMax f r n) (hk : ¬ IsMax f r k) :
    term f r k < term f r n := by
  by_cases hc : coeff f k = 0
  · have : term f r k = 0 := by simp [term, hc]
    rw [this]
    exact term_pos hr hn.1
  · have : ¬ ∀ j, term f r j ≤ term f r k := fun h => hk ⟨hc, h⟩
    push Not at this
    obtain ⟨j, hj⟩ := this
    exact hj.trans_le (hn.2 j)

/-- Events at arbitrarily large radii. -/
theorem exists_event (hf : IsTranscendentalEntire f) (R₀ : ℝ) :
    ∃ r₀ r₁ : ℝ, R₀ ≤ r₀ ∧ 0 < r₀ ∧ r₀ ≤ r₁ ∧ ∃ n₀ n₁ n₂ : ℕ, n₀ < n₁ ∧ n₁ < n₂ ∧
      IsMax f r₀ n₀ ∧ IsMax f r₀ n₁ ∧ IsMax f r₁ n₁ ∧ IsMax f r₁ n₂ := by
  set R₁ := max R₀ 1 with hR₁
  have hR₁pos : 0 < R₁ := lt_of_lt_of_le one_pos (le_max_right _ _)
  obtain ⟨k₀, -, hk₀⟩ := exists_coeff_ne_zero_ge hf 0
  obtain ⟨m, hm⟩ := exists_isMax hf.1 (by linarith : (0 : ℝ) < R₁ + 1) hk₀
  obtain ⟨r, hrR, n₁, hn₁m, hn₁⟩ := exists_isMax_gt hf (by linarith : (0 : ℝ) < R₁ + 1) m
  set J := {ρ : ℝ | R₁ ≤ ρ ∧ ∀ j, term f ρ j ≤ term f ρ n₁} with hJ
  have hJne : J.Nonempty := ⟨r, by linarith, hn₁.2⟩
  have hJclosed : IsClosed J := by
    have hJeq : J = Ici R₁ ∩ ⋂ j, {ρ : ℝ | term f ρ j ≤ term f ρ n₁} := by
      ext ρ
      simp [hJ]
    rw [hJeq]
    exact isClosed_Ici.inter
      (isClosed_iInter fun j => isClosed_le (continuous_term j) (continuous_term n₁))
  have hJbdd : BddAbove J := by
    obtain ⟨B, hB⟩ := bddAbove_isMax hf n₁
    exact ⟨B, fun ρ hρ => hB ⟨by linarith [hρ.1], hρ.2⟩⟩
  have hJbddb : BddBelow J := ⟨R₁, fun ρ hρ => hρ.1⟩
  have hmemJ : ∀ ρ ∈ J, IsMax f ρ n₁ := fun ρ hρ => ⟨hn₁.1, hρ.2⟩
  have hJge : ∀ ρ ∈ J, R₁ + 1 ≤ ρ := by
    intro ρ hρ
    by_contra hlt
    push Not at hlt
    have := isMax_mono (by linarith [hρ.1]) hlt (hmemJ ρ hρ) hm
    omega
  set r₀ := sInf J with hr₀
  set r₁ := sSup J with hr₁
  have hr₀J : r₀ ∈ J := hJclosed.csInf_mem hJne hJbddb
  have hr₁J : r₁ ∈ J := hJclosed.csSup_mem hJne hJbdd
  have hr₀ge : R₁ + 1 ≤ r₀ := le_csInf hJne hJge
  have hr₀pos : 0 < r₀ := by linarith
  have hr₁pos : 0 < r₁ := lt_of_lt_of_le hr₀pos (csInf_le_csSup hJne hJbddb hJbdd)
  -- the upper neighbour `n₂` at `r₁`
  have hup : ∃ n₂, n₁ < n₂ ∧ IsMax f r₁ n₂ := by
    by_contra hcon
    push Not at hcon
    obtain ⟨N, hN⟩ := exists_isMax hf.1 (by linarith : (0 : ℝ) < r₁ + 1) hn₁.1
    have hstrict : ∀ k ∈ Finset.Ioc n₁ N, term f r₁ k < term f r₁ n₁ := by
      intro k hk
      have hk' : n₁ < k := (Finset.mem_Ioc.mp hk).1
      exact not_isMax_lt hr₁pos (hmemJ r₁ hr₁J) (fun h => hcon k hk' h)
    have hev : ∀ᶠ ρ in 𝓝 r₁, ∀ k ∈ Finset.Ioc n₁ N, term f ρ k < term f ρ n₁ := by
      rw [Finset.eventually_all]
      intro k hk
      exact (continuous_term k).continuousAt.eventually_lt (continuous_term n₁).continuousAt
        (hstrict k hk)
    have hev' : ∀ᶠ ρ in 𝓝[>] r₁, (∀ k ∈ Finset.Ioc n₁ N, term f ρ k < term f ρ n₁) ∧
        ρ ∈ Ioo r₁ (r₁ + 1) :=
      (hev.filter_mono nhdsWithin_le_nhds).and (Ioo_mem_nhdsGT (by linarith))
    obtain ⟨ρ, hρk, hρ⟩ := hev'.exists
    obtain ⟨k, hk⟩ := exists_isMax hf.1 (by linarith [hρ.1] : (0 : ℝ) < ρ) hn₁.1
    have hk1 : n₁ ≤ k := isMax_mono hr₁pos hρ.1 (hmemJ r₁ hr₁J) hk
    have hk2 : k ≤ N := isMax_mono (by linarith [hρ.1]) hρ.2 hk hN
    have hkne : k ≠ n₁ := by
      rintro rfl
      have hρJ : ρ ∈ J := ⟨by linarith [hρ.1, hr₁J.1], hk.2⟩
      exact absurd (le_csSup hJbdd hρJ) (not_le.mpr hρ.1)
    have hkI : k ∈ Finset.Ioc n₁ N := Finset.mem_Ioc.mpr ⟨lt_of_le_of_ne hk1 (Ne.symm hkne), hk2⟩
    exact absurd (hk.2 n₁) (not_le.mpr (hρk k hkI))
  -- the lower neighbour `n₀` at `r₀`
  have hdown : ∃ n₀, n₀ < n₁ ∧ IsMax f r₀ n₀ := by
    by_contra hcon
    push Not at hcon
    have hstrict : ∀ k ∈ Finset.range n₁, term f r₀ k < term f r₀ n₁ := by
      intro k hk
      exact not_isMax_lt hr₀pos (hmemJ r₀ hr₀J) (fun h => hcon k (Finset.mem_range.mp hk) h)
    have hev : ∀ᶠ ρ in 𝓝 r₀, ∀ k ∈ Finset.range n₁, term f ρ k < term f ρ n₁ := by
      rw [Finset.eventually_all]
      intro k hk
      exact (continuous_term k).continuousAt.eventually_lt (continuous_term n₁).continuousAt
        (hstrict k hk)
    have hev' : ∀ᶠ ρ in 𝓝[<] r₀, (∀ k ∈ Finset.range n₁, term f ρ k < term f ρ n₁) ∧
        ρ ∈ Ioo R₁ r₀ :=
      (hev.filter_mono nhdsWithin_le_nhds).and (Ioo_mem_nhdsLT (by linarith))
    obtain ⟨ρ, hρk, hρ⟩ := hev'.exists
    obtain ⟨k, hk⟩ := exists_isMax hf.1 (by linarith [hρ.1] : (0 : ℝ) < ρ) hn₁.1
    have hk1 : k ≤ n₁ := isMax_mono (by linarith [hρ.1]) hρ.2 hk (hmemJ r₀ hr₀J)
    have hkne : k ≠ n₁ := by
      rintro rfl
      have hρJ : ρ ∈ J := ⟨hρ.1.le, hk.2⟩
      exact absurd (csInf_le hJbddb hρJ) (not_le.mpr hρ.2)
    have hkI : k ∈ Finset.range n₁ := Finset.mem_range.mpr (lt_of_le_of_ne hk1 hkne)
    exact absurd (hk.2 n₁) (not_le.mpr (hρk k hkI))
  obtain ⟨n₂, hn₂, hn₂m⟩ := hup
  obtain ⟨n₀, hn₀, hn₀m⟩ := hdown
  exact ⟨r₀, r₁, by linarith [le_max_left R₀ 1], hr₀pos, csInf_le_csSup hJne hJbddb hJbdd,
    n₀, n₁, n₂, hn₀, hn₂, hn₀m, hmemJ r₀ hr₀J, hmemJ r₁ hr₁J, hn₂m⟩

end Mt51a
