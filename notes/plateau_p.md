# Section 6: radial Schur test P

The numerical implication used to prove `x > 0.41` is now proved in Lean.
The endpoint `Erdos513.Certificates.PlateauP.necessary_impossible` excludes
every point of the complete rectangle `-1 ≤ c ≤ 0`, `-1 ≤ u ≤ 1` satisfying
the four explicit necessary conditions defined in `Erdos513.PlateauP`.
The square-root transport inequality is also connected to that endpoint by
`square_root_inequalities_impossible`.

This formal certificate uses a newly generated binary subdivision with
80 leaves, rather than reproducing the source's 41 rectangles. Its shared
rational expression graph has 83 nodes and 13 constant reciprocal witnesses.
All enclosure and strict-positivity claims are reduced by Lean's kernel;
the real expression identities and the full rectangular cover are proved.
The scale is `2^60`. The minimum strict lower margin is recorded exactly in
`plateau_p_manifest.json`.

The nine listed endpoint and infrastructure declarations have an independent
axiom audit in `plateau_p_axioms.txt`. The only axioms reported are `propext`,
`Classical.choice`, and `Quot.sound` (some arithmetic endpoints use fewer).
The original paper remains the source of the Schur conditions and constants;
the different cover, generators, and formal proof are new AI-assisted work.

This proves the finite arithmetic exclusion. The analytic implication from
actual bounded analytic profiles to all four Schur/transport conditions,
and the later six-variable two-matrix exclusion, are separate obligations.
It does not by itself establish the plateau theorem or the universal upper
bound in Erdős 513.
