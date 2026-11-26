# Stream `cyc` — residue classification and cyclic caps of the peak models

Owner prefixes: `ResidueClass`, `CyclicPeak`. Last update: 2026-11-26 07:40 CET (second agent).

## Status at a glance (updated 2026-11-26 07:40 CET by the second agent)

| file | state | VM build |
|---|---|---|
| `lean/Erdos513/CyclicPeakBasic.lean` (131 lines) | **STABLE** | `[remote] exit=0 log=/home/ubuntu/buildlogs/20261125-210710-31290.log lines=5` |
| `CyclicPeakEstimates.lean` (88) | **STABLE** (statements of the two open estimates) | exit=0 (dependency of the builds below) |
| `CyclicPeakCaps.lean` (256) | **STABLE** | exit=0 (dependency of the builds below) |
| `ResidueClassOrders.lean` (100) | **STABLE** | exit=0 (dependency of the builds below) |
| `ResidueClassCaps.lean` (207) | **STABLE** | `[remote] exit=0 log=/home/ubuntu/buildlogs/20261126-073123-70673.log lines=707` |
| `ResidueClassPeak.lean` (246) | **STABLE** | `[remote] exit=0 log=/home/ubuntu/buildlogs/20261126-073230-71435.log lines=762` |
| `ResidueClassGap.lean` (146) | **STABLE** — final theorem `gap_classification` | `[remote] exit=0 log=/home/ubuntu/buildlogs/20261126-073802-75151.log lines=829` |
| `CyclicPeakRelationFree.lean`, `CyclicPeakTwoEdge*.lean` | NOT WRITTEN: the two Section 8.1 estimates are still hypotheses | — |

DONE: the Section 9.2 classification (non-coincident: `ResidueClassGap.gap_classification`
for `PeakCover.GapClass3`; coincident: `ResidueClassPeak.coincident_classification`).
OPEN: `CyclicPeakEstimates.RelationFreeEstimate` and `CyclicPeakEstimates.TwoEdgeEstimate`
(explicit hypotheses `hrf`, `hte` of the classification). Signatures are at the end of this
file. The sections between here and "Second agent" are the first agent's notes (history).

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

## Built: `CyclicPeakBasic.lean` (STABLE), `namespace Erdos513.CyclicPeakBasic`

```lean
theorem homogenize_three {ι : Type*} [Fintype ι] (w : ι → ℝ) (α β γ : ι → ℂ)
    (Q : ℝ → ℝ → ℝ → ℝ)
    (hQ : ∀ s X Y Z : ℝ, Q (X/s) (Y/s) (Z/s) = Q X Y Z/s^2)
    (h : ∀ p q t : ℂ, normSq p+normSq q+normSq t = 1 →
      (∑ j, w j*‖p*α j+q*β j+t*γ j‖) ≤ 1-Q (normSq p) (normSq q) (normSq t))
    (p q t : ℂ) :
    (∑ j, w j*‖p*α j+q*β j+t*γ j‖) ≤
      Real.sqrt (normSq p+normSq q+normSq t)-
        Q (normSq p) (normSq q) (normSq t)/(Real.sqrt (normSq p+normSq q+normSq t))^3
-- for {N : ℕ} [NeZero N]:
theorem sum_stdAddChar_mul_eq_zero (r : ZMod N) (hr : r ≠ 0) :
    ∑ j : ZMod N, ZMod.stdAddChar (r*j) = 0
theorem norm_stdAddChar (x : ZMod N) : ‖ZMod.stdAddChar x‖ = 1
theorem conj_stdAddChar (x : ZMod N) :
    (starRingEnd ℂ) (ZMod.stdAddChar x) = ZMod.stdAddChar (-x)
theorem stdAddChar_pow_mul_pow (u v j : ZMod N) (k l : ℕ) :
    (ZMod.stdAddChar (u*j))^k*(ZMod.stdAddChar (v*j))^l =
      ZMod.stdAddChar (((k:ZMod N)*u+(l:ZMod N)*v)*j)
theorem conj_stdAddChar_pow_mul_pow (u v j : ZMod N) (k l : ℕ) :
    ((starRingEnd ℂ) (ZMod.stdAddChar (u*j)))^k*(ZMod.stdAddChar (v*j))^l =
      ZMod.stdAddChar ((-(k:ZMod N)*u+(l:ZMod N)*v)*j)
theorem norm_translated_three (r0 u v j : ZMod N) (p q t : ℂ) :
    ‖p*ZMod.stdAddChar (r0*j)+q*ZMod.stdAddChar ((r0+u)*j)+t*ZMod.stdAddChar ((r0+v)*j)‖ =
      ‖p+q*ZMod.stdAddChar (u*j)+t*ZMod.stdAddChar (v*j)‖
```

## Conventions (agreed with coordinator 21:23; to be aligned with `smodels`)

Modulus `E = n₂-n₁ = K.gap 1`, `d = n₁-n₀ = K.gap 0`, `D = n₃-n₂ = K.gap 2`.
Residue classes relative to an arbitrary integer base `ρ` (the residue of `n₁`):
**F** ≡ `ρ` (class of `n₁,n₂`), **H** ≡ `ρ-d` (class of `n₀`), **G** ≡ `ρ+D`
(class of `n₃`). In the coincident case `d+D=E`: **F** ≡ `ρ`, **J** ≡ `ρ-d`.

Norms are the EXISTING ones, with the distinguished component at coordinate 0:
`apMagnitudeNorm` (coordinate 0 = AP middle), `graphMagnitudeNorm
admissible_starKernel (1/5)` (coordinate 0 = star centre),
`graphMagnitudeNorm admissible_completeKernel η` (η = 0 Euclidean, 21/125 all
pairs; on `Fin 2`: η = 0, 1/5, 1/4). The component order of each model is
therefore (coordinate 0, 1, 2):

| model | norm | coordinates | ceilings `(h,r,s₁)` |
|---|---|---|---|
| euclidean | complete η=0 | F,H,G | (9,8,8) |
| midpointF | AP | F,H,G | (1,1,1) |
| midpointH | AP | H,F,G | (1,1,1) |
| allPairs | complete η=21/125 | F,H,G | (1,1,1) |
| twoEdgesF | star η=1/5 | F,H,G | (1,1,1) |
| twoEdgesG | star η=1/5 | G,F,H | (3,2,3) |
| coincident order 2 / 3 / ≥4 | complete(Fin 2) η=0 / 1/5 / 1/4 | F,J | (2,1,1) / (3,1,2) / (8,8u,8(1-u)) |

The caps are stated for every `r : Fin 3 → ℤ` listing those classes in that
order OR with coordinates 1 and 2 exchanged (all four norms are invariant
under that exchange), for an arbitrary base `ρ`.

## Intended deliverable 2 (namespace `Erdos513.ResidueClass`) — NOT YET BUILT

```lean
inductive Model3 | euclidean | midpointF | midpointH | allPairs | twoEdgesF | twoEdgesG
inductive Model2 | order2 | order3 | order4up
def Model3.height / ceilLeft / ceilRight : Model3 → ℕ   -- (h, r, s₁) as in the table
noncomputable def Model3.norm : Model3 → MagnitudeNorm (Fin 3)
noncomputable def Model2.norm : Model2 → MagnitudeNorm (Fin 2)
/-- `r` lists classes ≡ x,y,z (mod E) in this order, or with the last two exchanged. -/
def Lists (E : ℕ) (r : Fin 3 → ℤ) (x y z : ℤ) : Prop
def Model3.Arranged (m : Model3) (E d D : ℕ) (r : Fin 3 → ℤ) : Prop  -- ∃ ρ, Lists … per table

structure Holds3 (m : Model3) (E d D : ℕ) [NeZero E] : Prop where
  ne : d+D ≠ E
  ceil_left  : m.height*d ≤ m.ceilLeft*E      -- h·d ≤ r·E
  ceil_right : m.height*D ≤ m.ceilRight*E     -- h·D ≤ s₁·E
  cap : ∀ r : Fin 3 → ℤ, m.Arranged E d D r →
    SurrogateFourierDuality.CyclicCap (D:=E) m.norm r

structure Holds2 (m : Model2) (E d D : ℕ) [NeZero E] : Prop where
  sum : d+D = E
  ratio : m.Ratio E d           -- 2d=E | 3d=E | 2d<E
  cap : ∀ r : Fin 2 → ℤ, (r 1-r 0 ≡ -d [ZMOD E] ∨ r 1-r 0 ≡ d [ZMOD E]) →
    SurrogateFourierDuality.CyclicCap (D:=E) m.norm r

/-- Section 9.2 as one theorem; both orientations stated (second and fourth
disjunct = first and third for the reversed configuration `D,E,d`). -/
theorem peak_classification {E d D : ℕ} [NeZero E]
    (hd : 0<d) (hdE : d<E) (hD : 0<D) (hDE : D<E) :
    (∃ m, Holds3 m E d D) ∨ (∃ m, Holds3 m E D d) ∨
    (∃ m, Holds2 m E d D) ∨ (∃ m, Holds2 m E D d)
```
First version will carry `(hrf : RelationFreeEstimate) (hte : TwoEdgeEstimate)`
as explicit hypotheses (definitions in `CyclicPeakCaps.lean`), removed once the
two estimates are proved.

Which residue configuration selects which model (`a = ord(d) = E/gcd(E,d)`,
`b = ord(D) = E/gcd(E,D)` in `ZMod E`):
- `a ≤ 9 ∧ b ≤ 9` → `euclidean` (ceilings `9d ≤ 8E`, `9D ≤ 8E`);
- `a ∈ {2,3} ∧ b ≥ 10` → `twoEdgesG` for `(E,d,D)` (ceilings `3d ≤ 2E`, `D ≤ E`);
  `b ∈ {2,3} ∧ a ≥ 10` → `twoEdgesG` for the reversed `(E,D,d)`;
- otherwise `a,b ≥ 4`, `max a b ≥ 10`, and:
  `ord(d+D) ∈ {2,3}` → `twoEdgesF`; `d = D` → `midpointF`;
  `2d+D ≡ 0` → `midpointH` for `(E,d,D)`; `d+2D ≡ 0` → `midpointH` for `(E,D,d)`;
  every other relation `m(-d)+nD ≡ 0`, `max(|m|,|n|,|m+n|) ≤ 3`, and the
  relation-free case → `allPairs`.

## Intended deliverable 1 (new Section 8.1 estimates) — NOT YET BUILT

```lean
-- (a) relation-free all pairs, tex 388
def RelationFree {N : ℕ} (u v : ZMod N) : Prop :=
  ∀ m n : ℤ, (m ≠ 0 ∨ n ≠ 0) → -3 ≤ m → m ≤ 3 → -3 ≤ n → n ≤ 3 → -3 ≤ m+n → m+n ≤ 3 →
    (m:ZMod N)*u+(n:ZMod N)*v ≠ 0
theorem cyclic_relation_free_residue_bound {N : ℕ} [NeZero N] (u v : ZMod N)
    (hfree : RelationFree u v) (p q t : ℂ) :
    (∑ j : ZMod N, (N:ℝ)⁻¹*‖p+q*ZMod.stdAddChar (u*j)+t*ZMod.stdAddChar (v*j)‖) ≤
      Real.sqrt (normSq p+normSq q+normSq t)-
        (21/125:ℝ)*(normSq p*normSq q+normSq p*normSq t+normSq q*normSq t)/
          (Real.sqrt (normSq p+normSq q+normSq t))^3
-- (b) two edges, tex 397-405: centre residue r0; δ = χ_{r2-r1} has order o∈{2,3};
-- conditionally on δ the character χ_{r1-r0} has order addOrderOf (o • (r1-r0)) ≥ 4
theorem cyclic_two_edge_residue_bound {N : ℕ} [NeZero N] (r0 r1 r2 : ZMod N) (o : ℕ)
    (ho : o = 2 ∨ o = 3) (hδ : addOrderOf (r2-r1) = o)
    (hχ : 4 ≤ addOrderOf (o • (r1-r0))) (p q t : ℂ) :
    (∑ j : ZMod N, (N:ℝ)⁻¹*
      ‖p*ZMod.stdAddChar (r0*j)+q*ZMod.stdAddChar (r1*j)+t*ZMod.stdAddChar (r2*j)‖) ≤
      Real.sqrt (normSq p+normSq q+normSq t)-
        (1/5:ℝ)*(normSq p*normSq q+normSq p*normSq t)/
          (Real.sqrt (normSq p+normSq q+normSq t))^3
```

Proof plans (worked out on paper, identities checked numerically):
- (a): `Z = 2Re(a x + b y + c x̄ y)`, explicit positive-frequency expansions of
  `Z²`, `Z³` (generated; 9 and 18 monomials), `v₂ = 2(AB+AC+BC)`, `m₃ = 12ABC ≤
  (17/16) v₂`, then `CyclicComparisons.weighted_loss_of_sparse_moment_bound`.
- (b): `Z = Δ(δ) + 2Re(Q(δ)χ)`, conditional vanishing of `χ, χ², χ³` moments
  proved by the shift `j ↦ j+o`; order 3 via the cubic tangent loss and
  `A(1-A)/20+BC(3-11A)/16 ≥ 0`; order 2 via Jensen, `H(ρ) ≥ 2/(4+ρ)²` and
  `X⁵-X⁴J-2X³J²+53X²J³+64XJ⁴+20J⁵ ≥ 0`.

---

# Second agent (brief `briefs/cyc_b.md`), started 2026-11-26

## Notes brought up to date (files built by the first agent after its last update)

All three are read-only now (treated as STABLE; `PeakModelCycBridge.lean` of stream
`smodels` imports `CyclicPeakCaps`).

- `CyclicPeakEstimates.lean` (88 lines), `namespace Erdos513.CyclicPeakEstimates`:
  `def RelationFree {N} (u v : ZMod N) : Prop`, `def RelationFreeEstimate : Prop`,
  `def TwoEdgeEstimate : Prop` (the two Section 8.1 estimates as PROPOSITIONS, exactly the
  statements listed above under "Intended deliverable 1"; they are NOT proved), and
  `theorem relationFree_of_ne` (relation-freeness from the eighteen relations up to sign).
- `CyclicPeakCaps.lean` (256 lines), `namespace Erdos513.CyclicPeakCaps`:
  `def Cap3 (F : MagnitudeNorm (Fin 3)) (x y w : ZMod N) : Prop`, `def Cap2`,
  `cyclicCap_of_cap3`, `cyclicCap_of_cap2`, `Cap3.of_eq`, `Cap2.of_eq`, `Cap3.swap12`,
  `Cap3.swap01`, norm symmetries `euclidean_swap12/01`, `complete_swap12/01`, `star_swap12`,
  `ap_swap12`, and the caps `cap3_euclidean`, `cap3_ap` (middle `s+step` at coordinate 0),
  `cap3_sparse` (`s, s+step, s+3•step`), `cap3_relationFree (hest : RelationFreeEstimate)`,
  `cap3_star (hest : TwoEdgeEstimate)`, `cap2_euclidean`, `cap2_fifth`, `cap2_quarter`.
- `ResidueClassOrders.lean` (100 lines), `namespace Erdos513.ResidueClass`:
  `natCast_ne_zero`, `natCast_add_ne_zero`, `natCast_add_eq_zero`, `two_le_addOrderOf`,
  `ceiling_of_order`, `four_le_addOrderOf_nsmul`, `addOrderOf_le_of_eq_nsmul`,
  `natCast_mul_ne_zero`.

The coincident caps are already discharged by stream `smodels` (`PeakModelCaps.lean`:
`order2_margin_nonpos`, `order3_margin_nonpos`, `order4up_margin_nonpos`, `four_le_order`),
so this stream only adds the order split for that case.

## DELIVERED by the second agent — classification (BUILT, STABLE)

| file | lines | VM build |
|---|---|---|
| `lean/Erdos513/ResidueClassCaps.lean` | 207 | `[remote] exit=0 log=/home/ubuntu/buildlogs/20261126-073123-70673.log lines=707` |
| `lean/Erdos513/ResidueClassPeak.lean` | 246 | `[remote] exit=0 log=/home/ubuntu/buildlogs/20261126-073230-71435.log lines=762` |

Both STABLE (do not edit; add new files). `#print axioms` of `peak_classification` and
`coincident_classification`: `[propext, Classical.choice, Quot.sound]`.
(The same build compiled the predecessor's `ResidueClassOrders.lean`, `CyclicPeakCaps.lean`,
`CyclicPeakEstimates.lean` as dependencies: all exit=0.)

### `ResidueClassPeak.lean` — what the final assembly uses

    namespace Erdos513.ResidueClassPeak     -- opens SurrogateSModels, CyclicPeakEstimates
    /-- Exactly the arithmetic hypotheses `hcyc`, `hH`, `hG` of
    `PeakModelExclusion.three_excludes` / `PeakModelThree.peak_margin_nonpos`. -/
    structure Fits (μ : Three.Model) (K : LocalKnots f) : Prop where
      cyc : CyclicCap (D:=K.gap 1) (Three.sampleNorm μ) (PeakModelThree.residues μ K)
      ceilH : K.gap 0*Three.height μ≤Three.ceilingH μ*K.gap 1
      ceilG : K.gap 2*Three.height μ≤Three.ceilingG μ*K.gap 1

    theorem Fits.excludes {μ : Three.Model} {K : LocalKnots f} (h : Fits μ K)
        (S : Set (Fin 3 → ℝ))
        (hS : ∀ p ∈ S, ∃ raw : Fin 3 → Three.Index → ℂ, 0<Three.complexMargin μ raw p)
        (hf : Differentiable ℂ f) (hcap : K.Capped (171/100)) :
        PeakModelParameters.pointThree μ K∉S        -- = PeakModelExclusion.three_excludes

    /-- Section 9.2, non-coincident case. The last two disjuncts are the reversed
    orientation ("reverse if needed"): they hold for EVERY configuration `K'` whose gaps
    are those of `K` reversed, in particular for the one produced by
    `LocalKnots.exists_reversed_gaps`. -/
    theorem peak_classification (hrf : RelationFreeEstimate) (hte : TwoEdgeEstimate)
        (K : LocalKnots f) (h0 : K.gap 0<K.gap 1) (h2 : K.gap 2<K.gap 1)
        (hne : K.gap 0+K.gap 2≠K.gap 1) :
        Fits .euclidean K ∨ Fits .apMiddleF K ∨ Fits .apMiddleH K ∨ Fits .allPairs K ∨
        Fits .twoEdgesF K ∨ Fits .twoEdgesG K ∨
        (∀ (g : ℂ → ℂ) (K' : LocalKnots g), K'.gap 0=K.gap 2 → K'.gap 1=K.gap 1 →
          K'.gap 2=K.gap 0 → Fits .apMiddleH K') ∨
        (∀ (g : ℂ → ℂ) (K' : LocalKnots g), K'.gap 0=K.gap 2 → K'.gap 1=K.gap 1 →
          K'.gap 2=K.gap 0 → Fits .twoEdgesG K')

    /-- Section 9.2, coincident case: the order split in the shape of the hypotheses of
    `PeakModelExclusion.order2_excludes`, `order3_excludes`, `order4up_excludes`; the third
    and fifth disjuncts are for the reversed configuration (gaps `D,E,d`). -/
    theorem coincident_classification (K : LocalKnots f) (hsum : K.gap 0+K.gap 2=K.gap 1) :
        K.gap 0*2=K.gap 1 ∨ K.gap 0*3=K.gap 1 ∨ K.gap 2*3=K.gap 1 ∨
        (2*K.gap 0<K.gap 1 ∧ 4≤addOrderOf ((K.gap 0:ℕ):ZMod (K.gap 1))) ∨
        (2*K.gap 2<K.gap 1 ∧ ∀ (g : ℂ → ℂ) (K' : LocalKnots g), K'.gap 0=K.gap 2 →
          K'.gap 1=K.gap 1 → 4≤addOrderOf ((K'.gap 0:ℕ):ZMod (K'.gap 1)))

`hrf`, `hte` are the two Section 8.1 estimates NOT yet proved in Lean (relation-free all
pairs: used only by the `allPairs` disjunct; two-edge: used only by `twoEdgesF`/`twoEdgesG`).
They are the ONLY hypotheses beyond the gap inequalities; no model, ceiling or relation is
assumed. The coincident theorem has no estimate hypothesis.

Which configuration gives which disjunct (`a`, `b` = additive orders of `d`, `D` mod `E`):
`a,b≤9` → euclidean; `a≤3`, `b≥10` → twoEdgesG; `b≤3`, `a≥10` → twoEdgesG reversed;
otherwise (`a,b≥4`, one `≥10`): order of `d+D` ≤3 → twoEdgesF; `d≡D` → apMiddleF;
`2d+D≡0` → apMiddleH; `d+2D≡0` → apMiddleH reversed; everything else → allPairs
(the six sparse relations `d≡2D`, `D≡2d`, `d+3D≡0`, `3d+D≡0`, `2d+3D≡0`, `3d+2D≡0` via the
existing `corrected_all_pairs_cap` / `sparse_all_pairs_cap`; the rest via `hrf`).

Also in the file (gap triples as natural numbers, used for the reversal transport):
`def cz (d E D : ℕ) (c : Fin 3) : ZMod E`, `cz_F`, `cz_H`, `cz_G`,
`structure Holds (μ : Three.Model) (d E D : ℕ) [NeZero E] : Prop` (fields `cap`, `ceilH`, `ceilG`),

    theorem classification (hrf : RelationFreeEstimate) (hte : TwoEdgeEstimate) {d E D : ℕ}
        [NeZero E] (hd : 0<d) (hdE : d<E) (hD : 0<D) (hDE : D<E) (hne : d+D≠E) :
        Holds .euclidean d E D ∨ Holds .apMiddleF d E D ∨ Holds .apMiddleH d E D ∨
        Holds .allPairs d E D ∨ Holds .twoEdgesF d E D ∨ Holds .twoEdgesG d E D ∨
        Holds .apMiddleH D E d ∨ Holds .twoEdgesG D E d
    theorem fits_of_holds (μ : Three.Model) (K : LocalKnots f) {d E D : ℕ} [NeZero E]
        (h0 : K.gap 0=d) (h1 : K.gap 1=E) (h2 : K.gap 2=D) (h : Holds μ d E D) : Fits μ K

### `ResidueClassCaps.lean` (`namespace Erdos513.ResidueClass`, `x y : ZMod N`)

    theorem cap_euclidean (he0 : (0:ℝ) ≤ 0) (he1 : (0:ℝ) ≤ 1/4) (x y : ZMod N)
        (hx : x ≠ 0) (hy : y ≠ 0) (hxy : x+y ≠ 0) :
        Cap3 (graphMagnitudeNorm admissible_completeKernel he0 he1) 0 (-x) y
    theorem cap_apMiddleF (x : ZMod N) (hx : 7 ≤ addOrderOf x) : Cap3 apMagnitudeNorm 0 (-x) x
    theorem cap_apMiddleH (x y : ZMod N) (hrel : 2*x+y = 0) (hx : 7 ≤ addOrderOf x) :
        Cap3 apMagnitudeNorm (-x) 0 y
    theorem cap_twoEdgesF (hte : TwoEdgeEstimate) (he0 : (0:ℝ) ≤ 1/5) (he1 : (1/5:ℝ) ≤ 1/4)
        (x y : ZMod N) (hxy : x+y ≠ 0) (hs : addOrderOf (x+y) ≤ 3)
        (hmax : 10 ≤ addOrderOf x ∨ 10 ≤ addOrderOf y) :
        Cap3 (graphMagnitudeNorm admissible_starKernel he0 he1) 0 (-x) y
    theorem cap_twoEdgesG (hte : TwoEdgeEstimate) (he0 : (0:ℝ) ≤ 1/5) (he1 : (1/5:ℝ) ≤ 1/4)
        (x y : ZMod N) (hx0 : x ≠ 0) (hx : addOrderOf x ≤ 3) (hy : 10 ≤ addOrderOf y) :
        Cap3 (graphMagnitudeNorm admissible_starKernel he0 he1) y (-x) 0
    theorem cap_allPairs (hrf : RelationFreeEstimate) (he0 : (0:ℝ) ≤ 21/125)
        (he1 : (21/125:ℝ) ≤ 1/4) (x y : ZMod N)
        (hx : 4 ≤ addOrderOf x) (hy : 4 ≤ addOrderOf y)
        (hmax : 10 ≤ addOrderOf x ∨ 10 ≤ addOrderOf y) (hs : 4 ≤ addOrderOf (x+y))
        (hF : x ≠ y) (hH : 2*x+y ≠ 0) (hG : x+2*y ≠ 0) :
        Cap3 (graphMagnitudeNorm admissible_completeKernel he0 he1) 0 (-x) y

plus helpers `two_nsmul_eq_mul`, `three_nsmul_eq_mul`, `small_multiples_ne`, `cap3_of_base`,
`complete_cap_swap12`, `complete_cap_swap01`, `star_cap_swap12`.

## FINAL THEOREM FOR THE ASSEMBLY — `ResidueClassGap.lean` (BUILT, STABLE)

`lean/Erdos513/ResidueClassGap.lean` (146 lines, no warnings):
`[remote] exit=0 log=/home/ubuntu/buildlogs/20261126-073802-75151.log lines=829`;
`#print axioms gap_classification` / `gap_classification_exists`:
`[propext, Classical.choice, Quot.sound]`.

It targets exactly `PeakCover.GapClass3 μ E d D` (argument order `E d D`; fields `ne`, `cyc`,
`ceilH`, `ceilG`), so no bridge is needed: `PeakCover.Class3 μ K` is
`GapClass3 μ (K.gap 1) (K.gap 0) (K.gap 2)` by definition.

    namespace Erdos513.ResidueClassGap    -- opens CyclicPeakEstimates, SurrogateSModels, PeakCover
    /-- Section 9.2, non-coincident case, on a gap triple (left, middle, right gap `d,E,D`).
    A reversal-invariant model applies in BOTH orientations; midpoint `H` and two edges at
    `G` apply in the orientation `d,E,D` or in the reversed orientation `D,E,d`. -/
    theorem gap_classification (hrf : RelationFreeEstimate) (hte : TwoEdgeEstimate)
        {E d D : ℕ} [NeZero E] (hd : 0<d) (hdE : d<E) (hD : 0<D) (hDE : D<E) (hne : d+D≠E) :
        (GapClass3 .euclidean E d D ∧ GapClass3 .euclidean E D d) ∨
        (GapClass3 .apMiddleF E d D ∧ GapClass3 .apMiddleF E D d) ∨
        (GapClass3 .allPairs E d D ∧ GapClass3 .allPairs E D d) ∨
        (GapClass3 .twoEdgesF E d D ∧ GapClass3 .twoEdgesF E D d) ∨
        GapClass3 .apMiddleH E d D ∨ GapClass3 .apMiddleH E D d ∨
        GapClass3 .twoEdgesG E d D ∨ GapClass3 .twoEdgesG E D d

    /-- Same content with one witness model. -/
    theorem gap_classification_exists (hrf : RelationFreeEstimate) (hte : TwoEdgeEstimate)
        {E d D : ℕ} [NeZero E] (hd : 0<d) (hdE : d<E) (hD : 0<D) (hDE : D<E) (hne : d+D≠E) :
        ∃ μ : Three.Model, (GapClass3 μ E d D ∨ GapClass3 μ E D d) ∧
          (PeakCover.symmetric μ=true → GapClass3 μ E d D ∧ GapClass3 μ E D d)

    /-- Transport along gap equalities, e.g. to a reversed configuration `K'`
    (`E'=K'.gap 1`, `d'=K'.gap 0`, `D'=K'.gap 2`, with `K'.gap 1=K.gap 1`, `K'.gap 0=K.gap 2`,
    `K'.gap 2=K.gap 0` from `LocalKnots.exists_reversed_gaps`). -/
    theorem gapClass3_congr {μ : Three.Model} {E d D E' d' D' : ℕ} [NeZero E] [NeZero E']
        (hE : E'=E) (hd : d'=d) (hD : D'=D) (h : GapClass3 μ E d D) : GapClass3 μ E' d' D'

Usage for a peak `K` with `K.gap 0+K.gap 2≠K.gap 1`:
`gap_classification hrf hte (K.gap_pos 0) hP.left (K.gap_pos 2) hP.right hne` has type the
disjunction with `E=K.gap 1`, `d=K.gap 0`, `D=K.gap 2`; `GapClass3 μ (K.gap 1) (K.gap 0) (K.gap 2)`
IS `Class3 μ K`, and `gapClass3_congr e1 e0 e2 h : GapClass3 μ (K'.gap 1) (K'.gap 0) (K'.gap 2)`
(= `Class3 μ K'`) for `h : GapClass3 μ (K.gap 1) (K.gap 2) (K.gap 0)`.

Other lemmas of the file: `cap3_neg` (`Cap3 F x y w → Cap3 F (-x) (-y) (-w)`), `cap_reverse`
(`Cap3 F 0 (-x) y → Cap3 F 0 (-y) x` for a norm symmetric in its last two coordinates),
`gapResidues_cast`, `gapClass3_of_holds`, `holds_reverse`.

The coincident case needs nothing more from this stream: `PeakCover.Class2`/`Class9` are plain
gap conditions and `PeakModelCaps` discharges their cyclic caps; the order split is
`ResidueClassPeak.coincident_classification` (above), whose disjuncts are `2d=E`, `3d=E`,
`3D=E`, `2d<E ∧ order≥4`, `2D<E ∧ (order≥4 for the reversed configuration)`.

## NOT DONE (stated plainly)

The two Section 8.1 estimates `CyclicPeakEstimates.RelationFreeEstimate` (tex 388) and
`CyclicPeakEstimates.TwoEdgeEstimate` (tex 397-405) are still unproved PROPOSITIONS; they
enter `peak_classification` as the explicit hypotheses `hrf`, `hte`. Proof plans are in the
first agent's section above. They are the only open items of this stream (see the end of this file).

## Plan for the two open estimates (for whoever proves them; nothing below is built)

Statements to prove (already in `CyclicPeakEstimates.lean`, do not restate):
`theorem relationFreeEstimate : RelationFreeEstimate` and `theorem twoEdgeEstimate :
TwoEdgeEstimate`; then `gap_classification relationFreeEstimate twoEdgeEstimate` is
hypothesis-free.

(a) Relation-free (tex 388), closest existing model: `CyclicSparseMoments.lean`.
1. For unit `X,Y`: `normSq (p+q*X+t*Y) = A+B+C+2*(a*X+b*Y+c*conj X*Y).re` with `a=conj p*q`,
   `b=conj p*t`, `c=conj q*t` (pattern: `normSq_sparse_test`).
2. `Z=2*(a*X+b*Y+c*conj X*Y).re`: exact expansions `Z^2=2(|a|²+|b|²+|c|²)+2 Re P₂`,
   `Z^3=12 Re(a*c*conj b)+2 Re P₃` with `P₂,P₃` sums of monomials `coef*X^k*Y^l` or
   `coef*(conj X)^k*Y^l` of nonzero frequency `(±k,l)` (pattern: `three_harmonic_square`,
   `three_harmonic_cube`, proved by `rw [conj = inv]; field_simp; ring`).
3. Each monomial has zero mean: `CyclicPeakBasic.stdAddChar_pow_mul_pow`,
   `conj_stdAddChar_pow_mul_pow`, `sum_stdAddChar_mul_eq_zero`, with the frequency nonzero by
   `RelationFree u v` (all frequencies have `max(|m|,|n|,|m+n|)≤3`).
4. `12 Re(a c conj b)=12ABC≤(17/16)·2(AB+AC+BC)` at `A+B+C=1`, from
   `(AB+BC+CA)(A+B+C)-9ABC=A(B-C)²+B(A-C)²+C(A-B)²`; then
   `CyclicComparisons.weighted_loss_of_sparse_moment_bound` gives loss `≥(21/250)·v₂`
   `=(21/125)(AB+AC+BC)`; homogenize with `CyclicPeakBasic.homogenize_three`.

(b) Two edges (tex 397-405): after `norm_translated_three`-style translation the test is
`p+(q+t*δ_j)*χ_j` with `δ=χ_{r2-r1}` of order `o∈{2,3}` and `χ=χ_{r1-r0}`; the shift
`j↦j+o•k` fixes `δ` and rotates `χ` by a root of order `addOrderOf (o•(r1-r0))≥4`, which kills
the conditional first, second and third moments of the `χ` harmonic. Order 3: tangent bound
(`CyclicLoss.weighted_cubic_loss`) and `A(1-A)/20+BC(3-11A)/16≥0`. Order 2: Jensen
(`CyclicLoss.weighted_jensen_loss`), `m₃/v₂≤6t/((1+t)(1+2t))` and
`1-t-2t²+53t³+64t⁴+20t⁵≥0` for `t≥0`.

