# Stream `cyc` — residue classification and cyclic caps of the peak models

Owner prefixes: `ResidueClass`, `CyclicPeak`. Last update: 2026-11-25 19:50 CET
(statements only, nothing compiled yet; see "Status" at the bottom).

## What already exists in Lean (checked, read-only)

`SurrogateNormsCyclicCaps.lean` (`namespace Erdos513.SurrogateCyclicCaps`):
`euclidean_cap` (any injective residue family), `two_fifth_cap` (order ≥3, η=1/5),
`two_quarter_cap` (order ≥4, η=1/4), `two_extra_cap` (order ≥6),
`ap_cap` (translated AP, step order ≥7; coordinate 0 is the AP middle),
`sparse_all_pairs_cap` (`{0,r,3r}`, order ≥10), `corrected_all_pairs_cap`
(`u+2v=0`). Underlying: `CyclicLoss` (Jensen/tangent loss), `CyclicMoments`,
`CyclicTwoBounds`, `CyclicAPMoments`, `CyclicSparseMoments`, `CyclicComparisons`.

NOT in Lean before this stream (confirmed by grep):
- (a) relation-free all-pairs bound for residues `0,u,v` (tex 388);
- (b) two-edge (`starKernel`, 1/5) bound for `p₀+(p₁+δp₂)χ` (tex 397-405);
- the Section 9.2 classification (only the `u+2v=0` correction lemmas exist in
  `Correction.lean`).

## Component index conventions (FIXED — program against these)

Modulus `E = n₂-n₁` (middle gap), `d = n₁-n₀` (left gap), `D = n₃-n₂` (right gap).

Three-component models (`d+D ≠ E`), `Fin 3`:
- coordinate `0` = **F**: residue class of `n₁,n₂` (residue `0` relative to `n₁`);
- coordinate `1` = **H**: residue class of `n₀` (residue `-d`);
- coordinate `2` = **G**: residue class of `n₃` (residue `+D`, i.e. `E+D`).

Two-component coincident models (`d+D = E`), `Fin 2`:
- coordinate `0` = **F** (residue `0`); coordinate `1` = **J** (residue `-d ≡ D`).

Residues enter only through congruences of the consumer's integer base
frequencies `r : Fin 3 → ℤ`: `r 1 ≡ r 0 - d [ZMOD E]`, `r 2 ≡ r 0 + D [ZMOD E]`
(any representatives, any common translation).

## Intended deliverable 2 (namespace `Erdos513.ResidueClass`)

```lean
inductive Model3 | euclidean | midpointF | midpointH | allPairs | twoEdgesF | twoEdgesG
inductive Model2 | order2 | order3 | order4up

def Model3.height    : Model3 → ℕ  -- h : 9,1,1,1,1,3
def Model3.ceilLeft  : Model3 → ℕ  -- r : 8,1,1,1,1,2   (ceiling r/h ≥ d/E)
def Model3.ceilRight : Model3 → ℕ  -- s₁: 8,1,1,1,1,3   (ceiling s₁/h ≥ D/E)

noncomputable def Model3.norm : Model3 → MagnitudeNorm (Fin 3)
  | .euclidean => graphMagnitudeNorm admissible_completeKernel (η := 0)      -- = euclidean
  | .midpointF => apMagnitudeNorm                                            -- AP middle = coord 0 (F)
  | .midpointH => apNormAt 1        -- AP middle = coord 1 (H): complex z = complexAP ![z 1, z 0, z 2]
  | .allPairs  => graphMagnitudeNorm admissible_completeKernel (η := 21/125)
  | .twoEdgesF => graphMagnitudeNorm admissible_starKernel (η := 1/5)        -- star centre coord 0 (F)
  | .twoEdgesG => graphMagnitudeNorm (admissible_starKernelAt 2) (η := 1/5)  -- star centre coord 2 (G)

noncomputable def Model2.norm : Model2 → MagnitudeNorm (Fin 2)
  | .order2   => graphMagnitudeNorm admissible_completeKernel (η := 0)
  | .order3   => graphMagnitudeNorm admissible_completeKernel (η := 1/5)
  | .order4up => graphMagnitudeNorm admissible_completeKernel (η := 1/4)

def Model2.Ratio : Model2 → ℕ → ℕ → Prop          -- arguments E d
  | .order2, E, d => 2*d = E | .order3, E, d => 3*d = E | .order4up, E, d => 2*d < E

structure Holds3 (m : Model3) (E d D : ℕ) [NeZero E] : Prop where
  ne : d+D ≠ E
  ceil_left  : m.height*d ≤ m.ceilLeft*E
  ceil_right : m.height*D ≤ m.ceilRight*E
  cap : ∀ r : Fin 3 → ℤ, r 1 ≡ r 0-d [ZMOD E] → r 2 ≡ r 0+D [ZMOD E] →
    SurrogateFourierDuality.CyclicCap (D:=E) m.norm r

structure Holds2 (m : Model2) (E d D : ℕ) [NeZero E] : Prop where
  sum : d+D = E
  ratio : m.Ratio E d
  cap : ∀ r : Fin 2 → ℤ, r 1 ≡ r 0-d [ZMOD E] →
    SurrogateFourierDuality.CyclicCap (D:=E) m.norm r

/-- Section 9.2 as one theorem. Both orientations are stated: the second and
fourth disjuncts are the first and third for the reversed configuration
(gaps `D,E,d`), to be reached by `LocalKnots.exists_reversed`. -/
theorem peak_classification {E d D : ℕ} [NeZero E]
    (hd : 0<d) (hdE : d<E) (hD : 0<D) (hDE : D<E) :
    (∃ m, Holds3 m E d D) ∨ (∃ m, Holds3 m E D d) ∨
    (∃ m, Holds2 m E d D) ∨ (∃ m, Holds2 m E D d)

/-- Symmetric models hold in both orientations (needed for the reflection
boxes `a ≤ b` of Table S). Planned; lower priority than the theorem above. -/
theorem Holds3.swap (hm : m = .euclidean ∨ m = .midpointF ∨ m = .allPairs ∨ m = .twoEdgesF)
    (h : Holds3 m E d D) : Holds3 m E D d
```

Which residue configuration selects which model (orders are additive orders in
`ZMod E`; `a = ord(d) = E/gcd(E,d)`, `b = ord(D) = E/gcd(E,D)`):
- `a ≤ 9 ∧ b ≤ 9` → `euclidean` (ceilings `9d ≤ 8E`, `9D ≤ 8E`);
- `a ∈ {2,3} ∧ b ≥ 10` → `twoEdgesG` for `(E,d,D)` (ceilings `3d ≤ 2E`, `D ≤ E`);
  `b ∈ {2,3} ∧ a ≥ 10` → `twoEdgesG` for the reversed `(E,D,d)`;
- otherwise `a,b ≥ 4`, `max a b ≥ 10`, and:
  `ord(d+D) ∈ {2,3}` → `twoEdgesF`; `d = D` → `midpointF`;
  `2d+D ≡ 0` → `midpointH` for `(E,d,D)`; `d+2D ≡ 0` → `midpointH` for `(E,D,d)`;
  every other relation `m(-d)+nD ≡ 0`, `max(|m|,|n|,|m+n|) ≤ 3`, and the
  relation-free case → `allPairs`.

## Intended deliverable 1 (new Section 8.1 estimates)

```lean
namespace Erdos513.CyclicPeakRelationFree   -- (a)
theorem cyclic_relation_free_residue_bound {N : ℕ} [NeZero N] (u v : ZMod N)
    (hfree : ∀ m n : ℤ, (m ≠ 0 ∨ n ≠ 0) → |m| ≤ 3 → |n| ≤ 3 → |m+n| ≤ 3 → m • u + n • v ≠ 0)
    (p q t : ℂ) :
    let A := Real.sqrt (normSq p+normSq q+normSq t)
    (∑ j : ZMod N, (N:ℝ)⁻¹*‖p+q*ZMod.stdAddChar (u*j)+t*ZMod.stdAddChar (v*j)‖) ≤
      A-(21/125:ℝ)*(normSq p*normSq q+normSq p*normSq t+normSq q*normSq t)/A^3

namespace Erdos513.CyclicPeakTwoEdge        -- (b)
/-- Centre residue `r0`; `δ = χ_{r2-r1}` has order `o ∈ {2,3}`; conditionally on
`δ` the character `χ_{r1-r0}` has order `addOrderOf (o • (r1-r0)) ≥ 4`. -/
theorem cyclic_two_edge_residue_bound {N : ℕ} [NeZero N] (r0 r1 r2 : ZMod N) (o : ℕ)
    (ho : o = 2 ∨ o = 3) (hδ : addOrderOf (r2-r1) = o)
    (hχ : 4 ≤ addOrderOf (o • (r1-r0))) (p q t : ℂ) :
    let A := Real.sqrt (normSq p+normSq q+normSq t)
    (∑ j : ZMod N, (N:ℝ)⁻¹*
      ‖p*ZMod.stdAddChar (r0*j)+q*ZMod.stdAddChar (r1*j)+t*ZMod.stdAddChar (r2*j)‖) ≤
      A-(1/5:ℝ)*(normSq p*normSq q+normSq p*normSq t)/A^3
```
plus `complexSurrogate completeKernel (21/125)` / `complexSurrogate starKernel (1/5)`
cap forms in `CyclicPeakCaps` (same shape as `SurrogateCyclicCaps.*_cap`).

## Status

- 19:50 statements written; proofs not started; nothing built yet.
