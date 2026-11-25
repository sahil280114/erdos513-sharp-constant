# Validated numerical certificate for the theta critical root

The complete numerical side of a Newton contraction argument is proved by
`Erdos513.Certificates.ThetaNewtonInfinite`. Its normal build passed, including
both exact arithmetic leaves and the semantic bridge to the actual infinite
theta jets. The selected axiom audit contains only Lean's standard logical
axioms. No floating point result is used as a proof premise.

The certificate is intended for the critical system

\[
F(q,t,y)=\left(
R_y(q,t,y),\;
R(q,t,1)-R(q,t,y),\;
R_q(q,t,1)R_t(q,t,y)-R_t(q,t,1)R_q(q,t,y)
\right).
\]

`ThetaNewtonFormulas` supplies hand-written formulas in terms of six genuine
infinite jets. The analytic derivative identification and the final Banach
root assembly are supplied in the separate `ThetaNewtonAnalytic` and
`ThetaRoot` development. This numerical certificate alone is not the
complete Erdős 513 proof.

## Exact constants and conclusions

The center is the exact rational vector

\[
c=(0.280254492427389197,\;
0.434601754699965735,\;
0.638040014212835629).
\]

The closed coordinate box has radius `r=10^-10` in the sup norm. The residual
allowance is `η=10^-17`, and the contraction constant is `κ=10^-4`. The
rational preconditioner is

\[
J=10^{-12}
\begin{pmatrix}
-71318821972&97451463726&-8094121308\\
-38656117231&275936830247&-4387163073\\
6681384328&-36843213117&22408387748
\end{pmatrix}.
\]

The exported numerical theorems in namespace
`Erdos513.Certificates.ThetaNewton` are:

* `actual_residual_bound`: every coordinate of `J *ᵥ actualResidual center`
  has absolute value at most `η`.
* `actual_jacobian_bound`: at every point of the full closed box, every entry
  of `I-J*actualJacobian x` has absolute value at most `κ/3`. The row-sum
  estimate therefore gives an induced sup operator norm at most `κ`.
* `actual_squared_value_bounds`: throughout the full closed box,
  `1.70917142² < Theta.squaredValue q t 1 < 1.70917143²`.

All these statements instantiate every raw error with the true infinite
remainder. They have no independent numerical error hypotheses. The elementary
inequalities `0<r`, `κ<1`, and `η+κr≤r` are proved in
`ThetaNewtonConstants.lean`. The final inequality has ample slack:
`η+κr=1.001·10^-14 < 10^-10`.

## Actual infinite jets and tails

The six raw jets are `S`, `Sw`, `Sy`, `Sww`, `Swy`, and `Syy`, at angular
parameters `1` and `y`. Each is the actual infinite series with coefficients
obtained by differentiating the original odd-cosine recurrence and the powers
`w^Tn`. The curvature coefficients are `1`, `Tn`, and `Tn(Tn-1)`;
zero low-index coefficients are included exactly.

The finite sums contain `n=0,...,11`, so the largest retained exponent is 66.
The first omitted exponent is 78. The entire closed parameter box has
`|w|≤281/1000` and `0≤y≤1`. `ThetaJointTail` proves the common majorant

\[
m_n=2(n+1)^4 11^n(281/1000)^{T_n-2}
\]

for each raw term. For `n≥12`, the ratio is at most `1/2`, and
`2*m_12 < 10^-24` by exact rational arithmetic. Consequently every complex
raw remainder has norm strictly below `10^-24`, and both of its coordinates
fit the corresponding independent error input.

The polynomial derivative bounds are Cauchy estimates already proved in
`ThetaAngularJets`; the curvature coefficient bound
`curvatureCoeff kind n ≤ (n+1)^4` is proved for every kind and index.
This establishes actual summability and the full infinite tail, including
the second curvature derivative and the mixed curvature/angular derivative.

## Mathematical interpretation of the graph

`ThetaNewtonFormulas.lean` defines the six-component complex jet, the ten
real partial-derivative formulas, the three-component residual, and the
3×3 Jacobian. None of these definitions refers to a certificate graph.
The parameter chain uses the rational arc and its explicit first two
derivatives, with the chain and product rules for `R=4y|S|²`.

`ThetaNewtonIdentity.lean` proves exact identities for the graph's complex
powers, the two sets of odd-cosine polynomial jets, the 24 finite raw
coordinates, all 20 real partial formulas, every residual and Jacobian entry,
the preconditioner multiplication, and all certificate outputs.
`ThetaNewtonInfinite.lean` then supplies the actual errors and proves the
exported infinite-series inequalities.

The graph has 2,524 instructions, 27 inputs, and 11 reciprocal witnesses.
It is checked twice:

| Leaf | Parameter domain | Required positive tests |
|---|---|---:|
| Center | Exact rational point `c` | Six signed residual bounds |
| Box | Full closed sup ball of radius `10^-10` | Eighteen signed Jacobian-entry bounds and two active-value bounds |

The two leaves check 5,048 node transitions, 22 reciprocal witnesses, 54
input enclosures, and 26 positive outputs. Input-range proofs connect these
integer enclosures to the complete closed domain; no sample-only inference
is made. The fixed-point scale is `2^120`.

The smallest generated lower margins were about `9.59678·10^-18` at the
center and `1.55078·10^-8` in the box. These approximations summarize the
exact integer certificate; Lean uses the exact inequalities.

## Reproduction and trust

From `lean/`:

```sh
python run_lake.py build Erdos513.Certificates.ThetaNewtonInfinite
python run_lake.py env lean Erdos513/Certificates/ThetaNewtonAxioms.lean
```

The untrusted producer is
`scripts/certificates/generate_theta_newton.py`. It uses high precision
floating arithmetic only to select a rational preconditioner. It then
generates both complete interval calculations with integer arithmetic.
`scripts/certificates/emit_theta_newton.py` emits ordinary Lean data and
proofs. The final checks use `decide +kernel`, with no `native_decide`,
custom axioms, `sorry`, or skipped kernel checks.

Data are in `data/theta_newton/{graph,cover}.json`. Relevant logs are
`logs/theta_newton_generation.log`, `logs/theta_newton_finite_build.log`,
`logs/theta_newton_infinite_build.log`, and `logs/theta_newton_axioms.log`.
The companion manifest records the source and data hashes.

## Attribution and scope

The original theta family, critical equations, source parameter box, and
claimed norm enclosure are from Howe–Huffman–Kohlmeyer–Kruer,
*The sharp maximum-term problem for entire functions*, Hexagon 2611.00583v1,
Sections 2–4, supplied under CC BY 4.0. The rational preconditioner, this
validated local-root certificate, and the stronger range-12 tail estimate
are new AI-assisted formalization work prepared at the user's request.
The sources follow the project's Apache 2.0 license and retain the imported
infrastructure's attribution. This route supplies a local existence proof
through contraction; it does not claim that the paper's global minimax
subdivision or implicit-function proof has been replayed in Lean.
