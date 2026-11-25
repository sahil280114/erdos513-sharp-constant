# Stream `dropsem` — Table D model inequality for actual configurations
Prefix: `DropModel`. Notes: `notes/push_20261125/dropsem.md`. Budget: ~4 h.

Paper: Section 10, tex 556-568, with Section 8 (tex 342-360) for transport.
Setting: `K : LocalKnots f`, `hf : Differentiable ℂ f`, `K.gap 0=K.gap 1`
(`=d`), `K.gap 2<K.gap 1` (`E`), `K.Capped (85459/50000)`. Shared definitions
(coordinator-owned): `DropParameters.lean`. Models: `SurrogateDModels.lean`
(`columns m`, modes: component 0 has frequencies `h(n-1)`, component 1 has
`h(n-1)+r-h`, n=-9..9 ↔ `v.2.val`=0..18; known anchors `(0,9),(0,10),(0,11),(1,12)`;
only `(0,11)` carries the phase `exp(iπt)`).

Deliver

    theorem drop_margin_nonpos ... : ∀ raw : Fin 3 → SurrogateDModels.Index → ℂ,
        DropParameters.complexMargin (DropParameters.model K) raw (DropParameters.point K) ≤ 0

together with `∀ i, DropParameters.point K i ∈ Set.Icc (0:ℝ) 1`.
Route: stream `localdual` is delivering (within ~1.5 h)
`LocalKnotsDuality.attenuated_margin_nonpos`; its exact signature is in
`notes/push_20261125/briefs/localdual.md`. Program against it now.
- Cyclic modulus `D := d = K.gap 1`; residues: component 0 (class F) base
  frequency `-10d` relative to `K.index 1`, component 1 (class J) `-10d+E-d`.
- Model factors `g`: `SurrogateMonomialRows.factors (columns m v) a b` with
  `a=a K`, `b=b K`; attenuation of component 1 by
  `((r₁/r₂)^{(d·r/h - E)})`-type factors that are 1 at the last knot (the paper's
  forward attenuation about the last knot, using `E/d ≤ r/h`); component 0 is
  not attenuated. Check `hmodel` of the duality theorem carefully.
- Cyclic caps: `SurrogateNormsCyclicCaps` (`euclidean_cap` for order 2,
  `two_fifth_cap` for orders 3-5, `two_extra_cap` for order ≥6); prove the
  order facts from `DropParameters.order`.
- Gauge: the model has anchor phases `1,1,exp(iπt),1`; actual anchors have
  phases `phase f (K.index i)`. Twist the raw row by unit factors
  `c_i·exp(i·n·θ₀)` (a rotation plus one unit constant per component), under
  which `value F` and the numerator are invariant, and use conjugation
  (`θ ↦ -θ`, conjugated coefficients) when `(xi K).im<0`. Prove the needed
  invariance lemmas of `SurrogateCoefficientMean.value`.
- Cap constant: `complexMargin` uses `85459/50000` and `K` is capped by it.
The energy/known-test prunes are stream `dropprune`; do not do them.
