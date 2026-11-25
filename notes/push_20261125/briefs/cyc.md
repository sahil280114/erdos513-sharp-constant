# Stream `cyc` — residue classification and the cyclic caps of the peak models
Prefixes: `ResidueClass`, `CyclicPeak`. Notes: `notes/push_20261125/cyc.md`. Budget: ~4 h.

Paper: Section 8.1 (tex 362-405: cyclic mean estimates) and Section 9.2
(tex 510-523: which estimate applies to which residue configuration; note the
corrected `(1,2)` same-sign case). Existing Lean: `SurrogateNormsCyclicCaps.lean`
(`euclidean_cap`, `two_fifth_cap`, `two_quarter_cap`, `two_extra_cap`, `ap_cap`,
`sparse_all_pairs_cap`, `corrected_all_pairs_cap`), `Cyclic*.lean`,
`Correction.lean`, and the interface `SurrogateFourierDuality.CyclicCap`.

Deliver:
1. Any cyclic estimate of Section 8.1 not yet in Lean. Check first; believed
   missing: (a) the relation-free all-pairs bound for three residues `0,u,v`
   with no relation `m u+n v=0`, `max(|m|,|n|,|m+n|)≤3` (loss `21(AB+AC+BC)/125`,
   norm `complexSurrogate completeKernel (21/125)`); (b) the two-edge bound
   (`starKernel`, weight `1/5`) for samples `p₀+(p₁+δp₂)χ`, δ over roots of
   order 2 or 3, χ conditionally of order ≥4 (tex 397-405).
2. The classification of Section 9.2 as ONE theorem about a modulus `E` and the
   two exterior residues (`-d` and `D` mod `E`, with the middle residue 0),
   whose conclusion is a disjunction over the peak models, each disjunct giving
   the `CyclicCap` statement for that model's norm together with exactly the
   order/ratio facts the model needs (its ceilings). Models (tex 514-523, table
   at tex 535-548): Euclidean `(h,r,s₁)=(9,8,8)`; midpoint F; midpoint H (G by
   reversal); all pairs; two edges at F; two edges at G `(3,2,3)`; and for
   `d+D=E` the coincident two-component cases of order 2, 3, ≥4 with
   `Ψ⁽²⁾` weights `(0,0)`, `(1/5,0)`, `(1/4,0)`.
   State component index conventions explicitly (which `Fin 3`/`Fin 2`
   coordinate is F, H, G or F, J) and write the statement into your notes
   within 30 minutes so the peak-model stream can use it.
Symmetry by reversal (exchanging the roles of `d` and `D`) may be used as a
hypothesis-free case split: state both orientations rather than assuming one.
