# Section 6: actual maximum-term knots

## Verified production result

Entry import: `Erdos513.PlateauActualKnots`.

The theorem `Erdos513.PlateauActualKnots.plateau_bound` proves the quantitative first assertion of Section 6 of the source manuscript. Let

\[
\mu_f(r)=\max_{j\ge0}|a_j|r^j,
\qquad M_f(r)=\max_{|z|=r}|f(z)|,
\qquad C_0=\frac{85459}{50000}.
\]

For any entire function `f : ℂ → ℂ`, positive radii \(0<t<r<s\), and natural numbers \(N,d,E\) with \(0<E<d\), assume:

- \(N\) is a maximum-term index at both \(t\) and \(r\).
- \(N+d\) is a maximum-term index at both \(r\) and \(s\).
- \(N+d+E\) is a maximum-term index at \(s\).
- \(M_f(r)\le C_0\mu_f(r)\) and \(M_f(s)\le C_0\mu_f(s)\).

Then

\[
\boxed{\left(\frac tr\right)^d>\frac1{2500}.}
\]

The theorem assumes actual maximum-term statements (`Mt51a.IsMax`) and actual maximum-modulus bounds. It does not ask its caller to provide a projected profile, transport equations, a Schur condition, a Fourier norm bound, a matrix condition, or the result of a numerical search. Those conclusions are established inside its proof and its checked dependencies.

The statement allows other maximum-term ties at the same radii. No exposed-index uniqueness assumption is used.

## Analytic construction

The proof projects each normalized actual boundary function onto the two residue classes \(N\) and \(N+E\) modulo \(d\). Finite cyclic orthogonality bounds the sum of the two squared component norms by the squared original cap.

At both radii the normalizing scalar is the positive size of the term with index \(N+d\). Two component phases and one common angular rotation normalize three tied coefficients. Averaging a profile with its conjugate reflection makes every retained Fourier coefficient real. These operations preserve the pointwise vector norm cap and commute with positive radial coefficient transport.

The first component is truncated below degree zero; the second is truncated below degree \(-1\). The coefficient of degree \(-1\) in the second component is intentionally retained. It corresponds to index \(N+E-d\), whose distance before \(N\) need not be at least \(d\).

The earlier maximum-term condition at \(t\) proves geometric decay for every deleted coefficient. With \(q=(t/r)^d\), the total vector deletion cost at either radius is at most \(2q/(1-q)\). If \(q\le1/2500\), this cost fits within the exact rational slack between \(C_0\) and \(C_1=171/100\). The resulting continuous periodic profiles therefore satisfy the actual pointwise cap \(C_1\).

Let \(x=(r/s)^d\) and \(\beta=(r/s)^E\). The same phases and truncations at the two radii give exact coefficient transport, with \(0<x<\beta<1\). Before shifting both components up by one degree, the first profile has initial coefficients \(1,1,c,u\); at the second radius these become \(x,1,c/x,u/x^2\). The other component has coefficients \(g,a,\beta,e\), which transport to \(x^2g/\beta,xa/\beta,1,e/(x\beta)\).

Every retained scalar coefficient has magnitude at most one, directly from its status as a normalized Taylor coefficient. Taking real parts can only decrease that magnitude.

## Exclusion of the constructed profiles

The previously verified scalar Fourier and Toeplitz arguments prove the required Schur bounds, the weighted tail estimate, and \(x>.41\). The scalar numerical check is a complete exact rational covering certificate. The energy and Schur bounds also give \(x<.91\), \(\beta<.97\), and the required interval for \(c\).

Multiplication by each actual vector profile is then compressed from input degrees \(0,1,2\) to output degrees \(0,1,2,3\). Integration of its pointwise norm bound and finite Fourier projection prove the actual operator inequalities for the two displayed coefficient rows. The complete exact matrix exclusion certificate applies to these inequalities and the derived parameter bounds. Thus the profiles cannot exist, ruling out \(q\le1/2500\).

The matrix certificate uses rational quadratic witnesses and a complete finite subdivision tree. Its 18,382 nodes are a separate verified implementation of the source's matrix incompatibility, not a claim to have reproduced the source's original tree or its node counts.

## New modules and responsibilities

| Module | Main responsibility |
| --- | --- |
| `PlateauBoundaryOperations` | Fourier coefficients under phases, rotation, conjugate reflection, real averaging, and finite deletion |
| `PlateauDeletion` | Geometric deletion cost and exact cap slack |
| `PlateauCoefficientDecay` | Decay of actual coefficients from the earlier maximum-term knot |
| `PlateauGauges` | Simultaneous normalization of three ties and commutation with real transport |
| `PlateauTruncatedResidues` | Actual projected, normalized, averaged, and truncated boundary functions |
| `PlateauRadialTransport` | Exact radial transport for every retained coefficient |
| `PlateauProfileExclusion` | Scalar and matrix certificates assembled for the constructed profiles |
| `PlateauActualKnots` | Production theorem in terms of the entire function, radii, knots, and caps |

These eight modules add 72 named theorem endpoints. Their first-wave dependencies are documented separately in `notes/plateau_analytic.md`. They also import the independently verified matrix certificate through `PlateauProfileExclusion`.

## Validation and reproducibility

The normal command

```text
cd lean
python run_lake.py build Erdos513.PlateauActualKnots
```

completed successfully across the 3,724 jobs in its dependency graph. Existing deprecation and style warnings do not affect the successful result.

`lean/Erdos513/PlateauActualKnotsAxioms.lean` prints the axiom dependencies of all 72 new theorem endpoints. Its captured output is `notes/plateau_actual_knots_axioms.txt`. `notes/plateau_actual_knots_source_manifest.json` records the SHA-256 hash of every new production source file.

The audit permits only Lean's standard foundational axioms `propext`, `Classical.choice`, and `Quot.sound`. There are no unfinished proof placeholders, custom axioms, native decision procedures, or unverified numerical certificate assumptions in these modules or the production endpoint's axiom closure.

## Attribution and scope

The mathematical theorem, its constants, its analytic strategy, and the parameter exclusions are attributed to Will Howe, Grant Huffman, Jensen Kohlmeyer, and Liam Kruer, *The sharp constant in the Erdős maximum-term problem*, November 17, 2026, Hexagon2611.00583v1, Section 6. The source is preserved under `references/original/source/main.tex`.

This work supplies an AI-assisted Lean formalization, including explicit boundary-function and coefficient transport bridges. The Toeplitz determinant route to the scalar Schur inequalities and the compact rational quadratic-witness matrix certificates are implementation choices in the formalization. They do not transfer authorship of the original theorem or proof strategy.

The additional qualitative assertion in the source for every fixed cap strictly below \(1.71\) is not separately formalized here. The quantitative \(C_0\) theorem needed for the current global proof is fully proved. This Section 6 result by itself does not complete the universal sharp bound for Erdős 513 or establish prize eligibility.
