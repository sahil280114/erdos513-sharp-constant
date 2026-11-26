# Stream `cyc` — residue classification and cyclic caps of the peak models

Owner prefixes: `ResidueClass`, `CyclicPeak`. Last update: 2026-11-25 21:30 CET.

## Status at a glance

| file | state | VM build |
|---|---|---|
| `lean/Erdos513/CyclicPeakBasic.lean` (131 lines) | **STABLE** | `[remote] exit=0 log=/home/ubuntu/buildlogs/20261125-210710-31290.log lines=5` |
| `CyclicPeakCaps.lean` | being written (next) | — |
| `ResidueClassOrders.lean`, `ResidueClassPeak.lean` | planned (classification) | — |
| `CyclicPeakRelationFree.lean`, `CyclicPeakTwoEdge*.lean` | planned (new estimates) | — |

Work order (coordinator priority): (a) classification theorem with `CyclicCap`
conclusions, taking the two missing Section 8.1 estimates as explicit named
hypotheses `RelationFreeEstimate`, `TwoEdgeEstimate`; (b) prove those two
estimates; (c) hypothesis-free corollary.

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
