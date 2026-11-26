# Stream `w2` (second agent) — finish the weighted tail bound and the bootstrap
You continue a stream whose first agent was stopped by a usage limit. Read, in
this order: `notes/push_20261125/AGENT_BRIEF.md`, the original brief
`notes/push_20261125/briefs/w2.md`, and the predecessor's notes
`notes/push_20261125/w2.md` (they contain the exact mathematical reading of tex
465-508, the fixed target signatures including `Bw`, and what is proved).
Prefix `PeakWeighted` (existing files are built and read-only; add new files).
Keep the same notes file and append to it.

Built so far (read the files for exact statements): `PeakWeightedIdentity`,
`PeakWeightedDilation`, `PeakWeightedRegions`, `PeakWeightedIntegrals`,
`PeakWeightedEnergy` (item 1 done), `PeakWeightedParts`, `PeakWeightedGramCoeff`,
`PeakWeightedVCoeff`. Stream `w1` is complete enough to use: see
`notes/push_20261125/w1.md` and `PeakRadialPairing.lean`, `PeakRadialSeries.lean`,
`PeakRadialBessel.lean`, `PeakRadialBound.lean`, `PeakRadialExclusions.lean`.

Yours, in this order:
2. the Gram row-sum estimates and the bound `B_w(Y,c)` of equation `eq:weighted`
   on the right tail when `D/g ≥ 6`, `E/g ≥ 7`;
4. the weighted-box corollary of tex 531 (`a ≤ .72`, `b ≤ .87`, `u ≤ .08`, `c=.94`),
   as a statement about a peak `LocalKnots` configuration in the coincident case;
3. the bootstrap: in the coincident case `u ≤ 1/46` is impossible (table at tex
   500-507), and by reversal `v ≤ 1/46`.
If item 2 cannot be completed, deliver 4 and 3 with the defining inequality of
`B_w` as ONE explicit, clearly named hypothesis, and say so plainly.
