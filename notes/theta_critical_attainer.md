# Entire-function consequences of a critical theta triple

`ThetaCriticalAttainer.lean` composes the proved angular-shape certificate
with the existing He–Tang family analysis. For any actual triple satisfying
`Target.parameterBox` and `Target.criticalEquations`, it proves:

\[
\operatorname{bilateralNorm}(q,t)=\operatorname{activeNorm}(q,t),
\]

\[
\liminf_{r\to\infty}
\frac{\operatorname{maxTerm}(\Theta_{q,t},r)}
{\operatorname{maxModulus}(\Theta_{q,t},r)}
=\operatorname{activeNorm}(q,t)^{-1},
\]

and that the actual function `Theta.entire q t` is transcendental entire.
Consequently its reciprocal active norm is a lower bound for `Mt51a.B`.
The proved period-one comparison also gives the strict upper numerical
enclosure `activeNorm q t < 1.70917143`.

The bundle is `critical_entire_consequences`; the individual conclusions are
available as named theorems. No angular maximum is assumed: that fact comes
from the checked actual angular derivative signs and the critical equations.

Existence of such a triple is not asserted by this component. The actual
validated-root theorem must supply it. The opposite inequality for the global
constant `Mt51a.B` and the strict lower numerical norm enclosure remain
separate obligations.

The source mathematics is credited to Howe–Huffman–Kohlmeyer–Kruer,
Hexagon2611.00583v1. This composition was prepared with AI assistance. All six
named theorems compile and use only `propext`, `Classical.choice`, and
`Quot.sound`. Audit output is in `notes/theta_critical_attainer_axioms.txt`;
the source hash is in `notes/theta_critical_attainer_source_manifest.json`.
