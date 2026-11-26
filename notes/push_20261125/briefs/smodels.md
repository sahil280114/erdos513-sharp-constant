# Stream `smodels` — Table S models and their model inequalities (Sections 9.2-9.3)
Prefixes: `SurrogateSModels`, `PeakModel`. Notes: `notes/push_20261125/smodels.md`.
This is the Section 9 analogue of what `dropsem` did for Section 10.

Paper: tex 510-549 (models, table of nine models at 535-548), with tex 342-360
for transport. Ground truth for every convention (frequencies, which columns are
known, which carry a phase, order of the JSON weights, real versus complex
weights, degree): `references/original/source/anc/S-peaks.json` together with
the audit code `audit/analytic_reduction/check_s_peaks_exact.py`,
`audit/certificates/generate_s_surrogate_lean.py`,
`audit/certificates/directed_quadrature.py`. One All-pairs corner was proved the
old way in `SurrogateNormsSCorner*.lean`; it shows that model's conventions.

## Part A (do first; the numerics wait on it)

`lean/Erdos513/SurrogateSModels.lean`, mirroring `SurrogateDModels.lean`, for
the EIGHT integer-exponent models (everything except coincident order ≥4):

- three-component models (classes F, H, G; frequencies `m = hn, hn-r, hn+h+s₁`):
  Euclidean `(h,r,s₁)=(9,8,8)`, AP middle F `(1,1,1)`, AP middle H `(1,1,1)`,
  all pairs `(1,1,1)`, two edges at F `(1,1,1)`, two edges at G `(3,2,3)`;
- two-component models (classes F, J; `m = hn, h(n-u)`): coincident order 2
  `(2,1,1)` and order 3 `(3,1,2)`, with the phase `exp(iπt)` on `J₂`.

For each: `height`, ceilings, `mode`, `columns : Index → SurrogateMonomialRows.Column`
(pivot, powers, known, phase), `sampleNorm` as a `MagnitudeNorm`, and
`complexMargin` with cap `C₁ = 171/100`. Use the SAME 19-mode index as Table D
(`Fin 19`, `n = v.2.val - 9`) even though the table degree is 7 or 6: the
certificate generator supplies zero raw weights outside the table degree, so
the definitions only need to be total. Norms: Euclidean; AP (`apMagnitudeNorm`,
coordinate 0 is the AP middle); complete graph with weight 21/125; star graph
with weight 1/5 centred at F or at G; two-component Euclidean; two-component
complete graph 1/5.
Write into your notes, for every model, the exact map from the JSON `weights`
list index to (knot, component, mode index) and whether entries are real or
complex. Mark the file STABLE the moment it builds.

## Part B

For each of the eight models, the analogue of `drop_margin_nonpos`: parameters
read off `K : LocalKnots f` (`a = (r₀/r₁)^(E/h)`, `b = (r₁/r₂)^(E/h)` with
`E = K.gap 1`, plus `t` for the coincident models), membership of the point in
the model's box, and

    ∀ raw, complexMargin μ raw (point μ K) ≤ 0

for peak configurations (`K.gap 0<K.gap 1`, `K.gap 2<K.gap 1`, `K.Capped C`,
`C<85459/50000`; note `C<171/100`), under the model's applicability hypotheses,
which you take as explicit hypotheses:
- the cyclic cap `CyclicCap (D:=K.gap 1) (sampleNorm μ) r` for the model's
  residues (stream `cyc` proves when each holds; see `notes/push_20261125/cyc.md`),
- the ceiling conditions `K.gap 0·h ≤ r·K.gap 1` and `K.gap 2·h ≤ s₁·K.gap 1`,
- for the coincident models `K.gap 0+K.gap 2=K.gap 1` and the order.
Attenuation (tex 512): class H by a factor equal to 1 at the first knot, class
G by a factor equal to 1 at the last knot. Anchors: `F₀,F₁,H₀,G₀` (tex 512) or
`F₀,F₁,J₀,J₂` (tex 518). Reuse `LocalKnotsDuality.attenuated_margin_nonpos` and
your generic gauge lemmas (`margin_twist`, `margin_conj`).
The coincident order ≥4 model (h = 8, real exponents `8u`) is not in this task.
