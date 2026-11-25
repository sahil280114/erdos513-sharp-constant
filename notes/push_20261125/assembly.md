# Stream `assembly` — notes

Prefix `FinalAssembly`. Started 2026-11-25 ~19:36 CET.

## Status (update this line first)

2026-11-25 ~20:50 CET — DONE. All four files compile on the VM (exit=0), the
axiom audit shows only `propext`, `Classical.choice`, `Quot.sound`, and all four
files are STABLE (do not edit; add a new `FinalAssembly*` file instead).

The sharp theorem is still CONDITIONAL: `sharp_of_exclusions` takes the three
local exclusions as hypotheses. Nothing here proves any of them.

## Files (all under `lean/Erdos513/`)

| file | lines | content | status |
|---|---|---|---|
| `FinalAssemblyCore.lean` | 108 | whole assembly with `ArithmeticTestComparison` as an explicit hypothesis; does not import `MixedArithmeticComparison` | STABLE, exit=0 |
| `FinalAssemblyCoreAxioms.lean` | 10 | `#print axioms` for the core theorems | STABLE, exit=0 |
| `FinalAssembly.lean` | 25 | discharges the arithmetic hypothesis with `MixedArithmeticComparison.arithmetic_test_comparison` | STABLE, exit=0 |
| `FinalAssemblyAxioms.lean` | 8 | `#print axioms sharp_of_exclusions` | STABLE, exit=0 |

## Delivered statements (namespace `Erdos513.FinalAssembly`)

In `FinalAssembly.lean`:

    theorem sharp_of_exclusions (hpeak : PeakExclusion) (hdrop : DropExclusion)
        (hrise : RiseFlatExclusion) : Target.SharpMaximumTermTheorem

    theorem sharp_of_lateGapExclusions (hgap : LateGapExclusions) :
        Target.SharpMaximumTermTheorem

In `FinalAssemblyCore.lean` (`open Filter MixedTransport`):

    /-- weaker, "late" form of the three exclusions: exactly what the gap
    reduction consumes -/
    def LateGapExclusions : Prop :=
      ∀ (f : ℂ → ℂ), Mt51a.IsTranscendentalEntire f → ∀ (a : Knots f) (C : ℝ),
        0<C → C<85459/50000 → C^2<3 → Tendsto a.radius atTop atTop →
        (∀ j,Mt51a.maxModulus f (a.radius j)≤C*Mt51a.maxTerm f (a.radius j)) →
        ∃ K,NoLatePeak a.gap K ∧ NoLateFlatDrop a.gap K ∧ NoLateRiseFlat a.gap K

    theorem lateGapExclusions_of_exclusions (hpeak : PeakExclusion) (hdrop : DropExclusion)
        (hrise : RiseFlatExclusion) : LateGapExclusions

    theorem lowerRatio_le_inv_activeNorm
        (harith : IncreasingGapReduction.ArithmeticTestComparison) (hgap : LateGapExclusions)
        {q t y : ℝ} (hbox : Target.parameterBox q t y) (hcritical : Target.criticalEquations q t y)
        (hlo : (170917142/100000000:ℝ)<Theta.activeNorm q t)
        (hhi : Theta.activeNorm q t<(170917143/100000000:ℝ))
        {f : ℂ → ℂ} (hf : Mt51a.IsTranscendentalEntire f) :
        Analytic.lowerRatio f≤(Theta.activeNorm q t)⁻¹

    theorem sharp_of_lateGapExclusions_and_arith
        (harith : IncreasingGapReduction.ArithmeticTestComparison) (hgap : LateGapExclusions) :
        Target.SharpMaximumTermTheorem

    theorem sharp_of_exclusions_and_arith
        (harith : IncreasingGapReduction.ArithmeticTestComparison)
        (hpeak : PeakExclusion) (hdrop : DropExclusion) (hrise : RiseFlatExclusion) :
        Target.SharpMaximumTermTheorem

    theorem toLocal_gap_zero {f : ℂ → ℂ} (a : Knots f) (n : ℕ) : (a.toLocal n).gap 0=a.gap n
    theorem toLocal_gap_one  {f : ℂ → ℂ} (a : Knots f) (n : ℕ) : (a.toLocal n).gap 1=a.gap (n+1)
    theorem toLocal_gap_two  {f : ℂ → ℂ} (a : Knots f) (n : ℕ) : (a.toLocal n).gap 2=a.gap (n+2)

`LateGapExclusions` is an extra, not asked for in the brief. It is the escape
hatch if a stream can only prove an exclusion in a narrower setting: it allows
transcendence of `f`, `0<C`, `C^2<3`, cofinal radii, and a threshold `K>0`.

## VM build record

    [remote] exit=0 log=/home/ubuntu/buildlogs/20261125-194157-77941.log lines=2023   (FinalAssemblyCore, first try)
    [remote] exit=0 log=/home/ubuntu/buildlogs/20261125-194626-81416.log lines=2029   (FinalAssemblyCoreAxioms)
    [remote] exit=0 log=/home/ubuntu/buildlogs/20261125-194636-81538.log lines=2125   (FinalAssembly)
    [remote] exit=0 log=/home/ubuntu/buildlogs/20261125-194645-81670.log lines=2129   (FinalAssemblyAxioms)
    [remote] exit=0 log=/home/ubuntu/buildlogs/20261125-194736-82347.log lines=2136   (all four together)

(Log file names carry the VM clock, which is one hour behind CET.)

Axiom audit output, verbatim:

    info: Erdos513/FinalAssemblyAxioms.lean:6:0: Erdos513.FinalAssembly.sharp_of_exclusions : Erdos513.PeakExclusion →
      Erdos513.DropExclusion → Erdos513.RiseFlatExclusion → Erdos513.Target.SharpMaximumTermTheorem
    info: Erdos513/FinalAssemblyAxioms.lean:7:0: 'Erdos513.FinalAssembly.sharp_of_exclusions' depends on axioms: [propext, Classical.choice, Quot.sound]
    info: Erdos513/FinalAssemblyAxioms.lean:8:0: 'Erdos513.FinalAssembly.sharp_of_lateGapExclusions' depends on axioms: [propext, Classical.choice, Quot.sound]
    info: Erdos513/FinalAssemblyCoreAxioms.lean:7:0: 'Erdos513.FinalAssembly.sharp_of_exclusions_and_arith' depends on axioms: [propext, Classical.choice, Quot.sound]
    info: Erdos513/FinalAssemblyCoreAxioms.lean:8:0: 'Erdos513.FinalAssembly.sharp_of_lateGapExclusions_and_arith' depends on axioms: [propext, Classical.choice, Quot.sound]
    info: Erdos513/FinalAssemblyCoreAxioms.lean:9:0: 'Erdos513.FinalAssembly.lowerRatio_le_inv_activeNorm' depends on axioms: [propext, Classical.choice, Quot.sound]
    info: Erdos513/FinalAssemblyCoreAxioms.lean:10:0: 'Erdos513.FinalAssembly.lateGapExclusions_of_exclusions' depends on axioms: [propext, Classical.choice, Quot.sound]

## Proof route (for a successor)

1. `ThetaRoot.exists_critical_triple_with_entire` gives `(q,t,y)`, box,
   critical equations, uniqueness, `1.70917142 < A < 1.70917143`
   (`A = Theta.activeNorm q t`), transcendence of `Theta.entire q t`,
   `A⁻¹ ≤ Mt51a.B`, and the target's exact `liminf = A⁻¹`.
2. Upper bound, by contradiction: `A⁻¹ < lowerRatio f` →
   `StrictCapKnots.exists_knots_of_liminf_gt` (needs `A < sqrt 3`) → knots `a`,
   cofinal, cap `0 < C < A`, `C^2 < 3`. Then `C < A < 1.70917143 < 85459/50000`.
3. Exclusions → `NoLatePeak/NoLateFlatDrop/NoLateRiseFlat a.gap 0` via
   `Knots.toLocal`, `toLocal_gap`, `toLocal_capped`, `LocalKnots.Capped.mono`.
4. `MixedGapReductionVerified.bilateral_of_gap_comparisons` → `w` with
   `boundedBy w (sqrt (C^2-2))`, all profiles `≤ C`.
5. `ArithmeticLocalizationK.bilateral_cap_ge` with `R = max (sqrt (C^2-2)) (1/2)`
   gives `A ≤ C`, contradiction. `C` is NOT enlarged: `bilateral_cap_ge` takes
   `R` and `C` independently and `boundedBy` is monotone in `R`, so the
   `C^2 ≤ 2` case (where `sqrt (C^2-2) = 0`) needs no separate treatment.
6. `Analytic.B_le_of_lowerRatio_le` + `A⁻¹ ≤ B` → `B = A⁻¹`. Assemble.

No limit is substituted: `Analytic.lowerRatio f` is by definition
`liminf (fun r => maxTerm f r / maxModulus f r) atTop`, the same expression as
in `Mt51a.B` and in `Target.SharpMaximumTermTheorem`; the target's last
conjunct is passed through unchanged from `ThetaRoot`.

## For the coordinator: the last step

Once `PeakExclusion` and `DropExclusion` are proved (say `peak_exclusion`,
`drop_exclusion`) and stream `reflect` has `Erdos513.riseFlat_of_drop`:

    theorem sharp_maximum_term_theorem : Target.SharpMaximumTermTheorem :=
      FinalAssembly.sharp_of_exclusions peak_exclusion drop_exclusion
        (riseFlat_of_drop drop_exclusion)

I did not write this file: it would import modules of other streams that are
not STABLE yet.

## Not done / open

- The three exclusions themselves (other streams). The result is conditional.
- No two-hypothesis corollary (peak + drop only); see the recipe above.

## Incident

The VM's initial full build failed in `Certificates/MixedArithmeticData.lean`
at 703:75 (`linarith` on an unreduced `Matrix.vecHead (Matrix.vecTail ..)` in
`ball_margin`; not numerics). Reported to the coordinator, who fixed it; the
module and `MixedArithmeticComparison` build now. I did not touch that file.
