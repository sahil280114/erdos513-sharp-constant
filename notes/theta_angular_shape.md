# Actual theta angular shape and critical-triple uniqueness

## Verified result

`ThetaAngularShape.lean` proves the analytic consequence of the seven source
derivative signs. `ThetaAngularShapeActual.lean` instantiates those hypotheses
with the actual infinite theta series and the checked derivative certificates.

For every

\[
q\in[0.28010,0.28040],\qquad
t\in[0.43450,0.43472],
\]

put `f(y) = Theta.squaredValue q t y`. The actual function has exactly two
critical points on `[0,1]`:

- A unique peak `Y` in `(0.633,0.643)`.
- A unique later valley `M` in `(0.86,0.90)`.

It is strictly increasing on `[0,Y]`, strictly decreasing on `[Y,M]`, and
strictly increasing on `[M,1]`. In particular,

\[
f(x)\leq\max\{f(1),f(Y)\}\quad(0\leq x\leq1).
\]

The derivative is injective on the entire closed bracket
`[0.633,0.643]`. If a point in that bracket satisfies `f′(Y)=0` and
`f(1)=f(Y)`, then `f(x)≤f(1)` throughout `[0,1]`.

## Analytic argument

The generic `SignPattern f` contains continuity of `f` and of its actual
derivative on `[0,1]`, and these seven signs:

| Region or point | Sign |
|---|---|
| `[0,0.62]` | `f′ > 0` |
| `[0.62,0.66]` | `f″ < 0` |
| `[0.66,0.86]` | `f′ < 0` |
| `[0.86,0.90]` | `f″ > 0` |
| `[0.90,1]` | `f′ > 0` |
| `0.633` | `f′ > 0` |
| `0.643` | `f′ < 0` |

The mean value theorem makes `f′` strictly decreasing on the central
interval and strictly increasing on the later turning interval. The
intermediate value theorem supplies the two actual zeros, with uniqueness
from those strict monotonicity statements. The original first-derivative
signs then extend the strict increase/decrease/increase pattern over the
whole interval.

The global upper bound is also proved directly: the initial part is bounded
by the first peak; an increasing derivative on the later turning interval
forces every value there below the larger endpoint value; and the final
interval is bounded by `f(1)`. No global maximizer is assumed.

## Actual source specialization

The numeric signs used in `actual_signPattern` are exactly the seven actual
derivative inequalities from
`Erdos513.Certificates.ThetaAngularInfinite`. Their tail variables have been
instantiated with the remainders of the genuine differentiated infinite
theta series. Ordinary continuity follows from
`Theta.differentiableAt_squaredValue_y`; derivative continuity follows from
`ThetaAngularJets.squaredValue_deriv_hasDerivAt`.

The key interfaces in namespace `Erdos513.ThetaAngularShape` are:

```lean
actual_signPattern
actual_derivative_injective_bracket
actual_existsUnique_peak_root
actual_complete_shape
actual_angularMaximumAtOne
actual_critical_triples_unique
```

The endpoint `actual_angularMaximumAtOne` requires only
`Target.parameterBox q t y` and `Target.criticalEquations q t y`.

Combining this with the separately proved periodic rigidity yields:

```lean
theorem actual_critical_triples_unique
    {q t y q' t' y' : ℝ}
    (hbox : Target.parameterBox q t y)
    (hcritical : Target.criticalEquations q t y)
    (hbox' : Target.parameterBox q' t' y')
    (hcritical' : Target.criticalEquations q' t' y') :
    q = q' ∧ t = t' ∧ y = y'
```

There is no remaining angular-maximum or derivative-injectivity premise in
this uniqueness theorem. It is an **at-most-one** statement for full critical
triples. Existence of a triple satisfying all three critical equations is a
separate task. The existence proved here for every fixed `(q,t)` is the
existence of its angular peak and valley.

## Verification and attribution

The full build completed successfully:

```text
python run_lake.py build Erdos513.ThetaAngularShapeActual
Build completed successfully (3741 jobs).
```

`ThetaAngularShape.lean` has 21 explicit theorems and
`ThetaAngularShapeActual.lean` has six. The 27-theorem audit in
`ThetaAngularShapeAxioms.lean` completed with Lean exit code zero and reports
only `propext`, `Classical.choice`, and `Quot.sound`. Its output is saved in
`notes/theta_angular_shape_axioms.txt`.

The source is Section 4 of the Howe–Huffman–Kohlmeyer–Kruer manuscript
`Hexagon2611.00583v1`. The new Lean formalization and its connection to the
periodic-rigidity uniqueness argument were prepared with AI assistance at
the user's request in November 2026. Attribution to the source authors is
retained.
