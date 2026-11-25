# Stream `dropprune` — energy and known-test prunes of Section 10
Prefix: `DropPrune`. Notes: `notes/push_20261125/dropprune.md`. Budget: ~3 h.

Paper: tex 570-575. Setting: `K : LocalKnots f` with `K.gap 0=K.gap 1`
(`=d`), `K.gap 2<K.gap 1` (`E=K.gap 2`), `K.Capped (85459/50000)`. Shared
definitions (coordinator-owned, read-only): `DropParameters.lean`
(`order`, `model`, `xi`, `t`, `a`, `b`, `point`). With `h=height (model K)`,
`r=ceiling (model K)`: `a^h=(r₀/r₁)^d` is the magnitude at the middle knot of
the first tied coefficient, and `(r₁/r₂)^E ≥ b^r` that of the last.

Deliver:
1. Energy: `(a K)^(2*h)+(b K)^(2*r) ≤ (85459/50000)^2-2` (four-coefficient
   Parseval/Bessel at the middle knot; find the Bessel/Parseval lemma used by
   the plateau and mixed modules, e.g. in `PlateauFourier`, `MixedFourier`,
   `PlateauTailEnergy`).
2. Known test: for all reals `0≤X≤(a K)^h`, `0≤Y≤(b K)^r`, with `N=2+X²+Y²`,
   `M=(2+X)²+Y²`, `V=2(1+2X²+2X cos(π·t K))`, and `η=0, 1/5, 1/4` for the
   three models: `N ≤ (85459/50000)·(√N - V/(2√N(√M+√N)²) - η(2+X²)Y²/M^{3/2})`.
   The test vector is `X+z+ξz², Yz³` on the four tied coefficients at the
   middle knot; its mean is bounded through the two-residue surrogate norm of
   the model (`SurrogateDModels.sampleNorm`, caps in `SurrogateNormsCyclicCaps`)
   and the square-root tangent identity. Note `cos(π·t K) = (xi K).re`.
3. Rational, kernel-checkable prune tests for a box `[a_lo,a_hi]×[b_lo,b_hi]×
   [t_lo,t_hi]` (`energyPrune`, `knownPrune : ... → Bool` using upward roots and
   a lower cosine at the upper phase endpoint, as in tex 575 and in
   `audit/arithmetic_gaps/verify_sd_geometry_prunes.py`) with soundness: if the
   test accepts, no configuration `K` of that model has `point K` in the box.
