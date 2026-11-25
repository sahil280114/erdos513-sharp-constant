# Stream `assembly` — final theorem from the three exclusions
Prefix: `FinalAssembly`. Notes: `notes/push_20261125/assembly.md`. Budget: ~1.5 h.

Deliver `lean/Erdos513/FinalAssembly.lean` with

    theorem sharp_of_exclusions (hpeak : PeakExclusion) (hdrop : DropExclusion)
        (hrise : RiseFlatExclusion) : Target.SharpMaximumTermTheorem

(`PeakExclusion`, `DropExclusion`, `RiseFlatExclusion` are in `LocalKnots.lean`.)
Ingredients, all existing:
- `ThetaRoot.exists_critical_triple_with_entire` and neighbours in `ThetaRoot.lean`
  (critical triple, uniqueness, norm interval, attaining function, `1/A ≤ B`).
- `StrictCapKnots.exists_knots_of_liminf_gt`: knots, cofinal, strict cap `C<A`, `C^2<3`.
- `MixedGapReductionVerified.bilateral_of_gap_comparisons`: needs
  `IncreasingGapReduction.ArithmeticTestComparison` and `NoLatePeak/NoLateFlatDrop/
  NoLateRiseFlat a.gap K`. Get the latter three from the exclusions with
  `Knots.toLocal`, `toLocal_gap`, `toLocal_capped` (K = 0).
- The arithmetic comparison is the theorem in `MixedArithmeticComparison.lean`
  (never compiled before; it is being built now). If it does not compile, prove
  `sharp_of_exclusions_and_arith` with `harith : ArithmeticTestComparison` as an
  explicit hypothesis, report that, and do not try to repair the numerics.
- `ArithmeticLocalizationK.bilateral_cap_ge` gives `Theta.activeNorm q t ≤ C`.
  It needs `0<R<1` for `R = sqrt (C^2-2)`; if `C^2 ≤ 2` first enlarge `C`
  (the cap is monotone in `C`) to some `C'` with `sqrt 2 < C' < A`.
Steps: (1) for every transcendental entire `f`, `lowerRatio f ≤ A⁻¹`;
(2) `Mt51a.B ≤ A⁻¹` from the definition of `B`; (3) assemble every conjunct
of the target. Check the exact definitions (`Mt51a.B`, `Analytic.lowerRatio`,
the `liminf` in `Target.lean`); do not substitute a different limit.
Done means: builds with exit=0, and `#print axioms sharp_of_exclusions` (in a
separate `FinalAssemblyAxioms.lean`) shows only `propext`, `Classical.choice`,
`Quot.sound`; paste that output in your report.
