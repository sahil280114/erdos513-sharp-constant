# Stream `smodels` (second agent) — remaining Table S model inequalities
You continue a stream whose first agent was stopped by a usage limit. Read, in
this order: `notes/push_20261125/AGENT_BRIEF.md`, the original brief
`notes/push_20261125/briefs/smodels.md`, the predecessor's notes
`notes/push_20261125/smodels.md` and `notes/push_20261125/dropsem.md` (the same
agent proved the Table D model inequality; its pattern and its generic gauge
lemmas `DropModelGauge.margin_twist` / `margin_conj` are what you reuse).
Prefixes: `PeakModel` (existing files of that prefix are STABLE; add new files),
notes file: keep `notes/push_20261125/smodels.md` and append.

Built and STABLE already: `SurrogateSModels.lean`, `PeakModelParameters.lean`,
`PeakModelTransport.lean`, `PeakModelThree.lean` (the six three-component
models; read it to see the exact final statements and bring the notes up to
date with them, since the notes stop before it was finished).

Yours, in this order:
1. `PeakModelTwo.lean`: the two coincident integer models (order 2 and order 3,
   classes F and J, anchors `F₀,F₁,J₀,J₂`, phase `ν=exp(iπt)` on `J₂`, tex 518):
   parameters, point in the unit cube, and
   `∀ raw, Two.complexMargin μ raw (point μ K) ≤ 0` for peak configurations with
   `K.gap 0+K.gap 2=K.gap 1`, cyclic cap as an explicit hypothesis.
2. `PeakModelNine.lean`: the same for the ninth model defined in
   `SurrogateS9Model.lean` (built; real exponents `8n` and `8n-8u`, parameters
   `a=(r₀/r₁)^(E/8)`, `b=(r₁/r₂)^(E/8)`, `u=K.gap 0/K.gap 1`, `t`): here the
   model exponents are the actual ones, so there is no attenuation, only the
   identification of real powers with integer powers of the radius ratios.
3. `PeakModelAxioms.lean` with `#print axioms` of every final theorem.
State every final theorem so that the hypotheses about cyclic caps match the
conclusions stream `cyc` is producing (`notes/push_20261125/cyc.md`,
`CyclicPeakCaps.lean`); if they do not match, note the exact mismatch.
