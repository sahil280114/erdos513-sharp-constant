# Stream `reflect` — finite Taylor reversal for local knots

Prefix: `LocalKnotsReversal`. Paper: `correction/main_corrected.tex` lines 213-216.
Last updated: 2026-11-25 ~19:50 CET.

## Files

| File | Status |
|---|---|
| `lean/Erdos513/LocalKnotsReversal.lean` | **STABLE**, compiled on VM, `exit=0` (main deliverable) |
| `lean/Erdos513/LocalKnotsReversalSymmetry.lean` | written, NOT yet compiled (peak WLOG by reversal) |
| `lean/Erdos513/LocalKnotsReversalCoefficients.lean` | written, NOT yet compiled (coefficient dictionary) |

VM build of the main file:
`[remote] exit=0 log=/home/ubuntu/buildlogs/20261125-194045-76998.log lines=299`
(`✔ [3730/3730] Built Erdos513.LocalKnotsReversal (2.1s)`, no warnings from this file).

## Delivered and compiled: `lean/Erdos513/LocalKnotsReversal.lean`

`namespace Erdos513`; imports `Erdos513.LocalKnots`, `Erdos513.MixedTaylorTruncation`.
No `sorry`, no axioms, no `native_decide`.

    -- the two theorems of the brief, exactly as requested
    theorem LocalKnots.exists_reversed {f : ℂ → ℂ} (hf : Differentiable ℂ f)
        (K : LocalKnots f) {C D : ℝ} (hCD : C<D) (hK : K.Capped C) :
        ∃ (g : ℂ → ℂ) (_ : Differentiable ℂ g) (K' : LocalKnots g), K'.Capped D ∧
          (∀ l : Fin 3, K'.gap l=K.gap l.rev) ∧
          (∀ l : Fin 3, K'.radius l=(K.radius l.rev)⁻¹)

    theorem riseFlat_of_drop (h : DropExclusion) : RiseFlatExclusion

Explicit construction behind them (same file), for streams that need the
reversed function itself rather than an existential:

    theorem LocalKnots.index_le_last (K : LocalKnots f) (j : Fin 4) :
        K.index j≤K.index (Fin.last 3)

    -- g = reflected Taylor polynomial z^m p_m(1/z), p_m = MixedTaylorTruncation.taylor f m
    noncomputable def LocalKnots.reversed (K : LocalKnots f) (m : ℕ)
        (hm : K.index (Fin.last 3)<m) :
        LocalKnots (fun z => ((MixedTaylorTruncation.taylor f m).reflect m).eval z)

    theorem LocalKnots.reversed_radius (K : LocalKnots f) (m : ℕ) (hm : K.index (Fin.last 3)<m)
        (l : Fin 3) : (K.reversed m hm).radius l=(K.radius l.rev)⁻¹        -- rfl
    theorem LocalKnots.reversed_index (K : LocalKnots f) (m : ℕ) (hm : K.index (Fin.last 3)<m)
        (j : Fin 4) : (K.reversed m hm).index j=m-K.index j.rev             -- rfl
    theorem LocalKnots.reversed_gap (K : LocalKnots f) (m : ℕ)
        (hm : K.index (Fin.last 3)<m) (l : Fin 3) : (K.reversed m hm).gap l=K.gap l.rev

    theorem LocalKnots.eventually_reversed_capped (hf : Differentiable ℂ f)
        (K : LocalKnots f) {C D : ℝ} (hCD : C<D) (hK : K.Capped C) :
        ∀ᶠ m in Filter.atTop, ∃ hm : K.index (Fin.last 3)<m, (K.reversed m hm).Capped D

Things another stream must know:

- The cap is NOT preserved exactly by truncation: a cap `C` for `f` gives any
  strictly larger cap `D` for the reversed polynomial. This is why
  `RiseFlatExclusion` has `C<85459/50000` while `DropExclusion` is at the cap,
  and why `riseFlat_of_drop` needs no extra hypothesis.
- `Fin.rev` on `Fin 3` is `0↦2, 1↦1, 2↦0`; on `Fin 4` it is `0↦3, 1↦2, 2↦1, 3↦0`.
  The middle gap `K.gap 1` is fixed; the frame index `K'.index 1` of the reversed
  knots corresponds to the ORIGINAL `K.index 2` (`K'.index 1 = m - K.index 2`).
- The reversed function is a polynomial (so it is not transcendental); the
  exclusions are stated for `Differentiable ℂ f` only, so this is harmless.

## Written, not yet compiled

`lean/Erdos513/LocalKnotsReversalSymmetry.lean` (statements provisional):

    theorem LocalKnots.exists_reversed_gaps (hf) (K) (hCD : C<D) (hK : K.Capped C) :
        ∃ g (_ : Differentiable ℂ g) (K' : LocalKnots g), K'.Capped D ∧
          (K'.gap 0=K.gap 2 ∧ K'.gap 1=K.gap 1 ∧ K'.gap 2=K.gap 0) ∧
          (K'.radius 0=(K.radius 2)⁻¹ ∧ K'.radius 1=(K.radius 1)⁻¹ ∧ K'.radius 2=(K.radius 0)⁻¹)
    theorem peakExclusion_of_first_le_last (h : <PeakExclusion body with extra hyp K.gap 0≤K.gap 2>) : PeakExclusion
    theorem peakExclusion_of_last_le_first (h : <... K.gap 2≤K.gap 0>) : PeakExclusion

`lean/Erdos513/LocalKnotsReversalCoefficients.lean` (statements provisional), with
`g = fun z => ((taylor f m).reflect m).eval z`:

- `Mt51a.coeff g k = if 0<k ∧ k≤m then Mt51a.coeff f (m-k) else 0`
- `Mt51a.maxTerm g r⁻¹ = (r⁻¹)^m*Mt51a.maxTerm f r` when `f` has a maximum index `<m` at `r`
- `Mt51a.cc g r⁻¹ (m-i) = (r⁻¹)^m * (if i<m then Mt51a.cc f r i else 0)`
- `ThreeKnotProfiles.coefficient g r⁻¹ (m-n) j =
     if (n:ℤ)-j<m then ThreeKnotProfiles.coefficient f r n (-j) else 0` (for `n≤m`)
- `ThreeKnotProfiles.phase g (m-n) = ThreeKnotProfiles.phase f n` (for `n<m`)
- knot versions and an existential `exists_reversed_coefficients` with a frequency window.

## Remaining

- compile the two extra files on the VM, fix errors
- final report
