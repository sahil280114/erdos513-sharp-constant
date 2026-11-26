# Stream `peakfinal` — Table S covers and the assembly of `PeakExclusion`

Prefixes `PeakCover`, `PeakExclusion`, `Certificates/SurrogateSBoxes*`, `Certificates/SurrogateSCover*`,
`scripts/certificates/generate_s_cover.py`. Brief: `notes/push_20261125/briefs/peakfinal.md`.
Last update: 2026-11-26 07:39 CET.

## Status at a glance (final, 2026-11-26 12:27 CET) — DONE up to three named hypotheses

**Built: `Erdos513.peakExclusion_of` and `Erdos513.sharp_of_three`.**

    theorem peakExclusion_of (hrf : CyclicPeakEstimates.RelationFreeEstimate)
        (hte : CyclicPeakEstimates.TwoEdgeEstimate) (hW : PeakWeighted.WeightedTailBound) :
        PeakExclusion                                           -- PeakExclusionProof.lean
    theorem sharp_of_three (hrf : CyclicPeakEstimates.RelationFreeEstimate)
        (hte : CyclicPeakEstimates.TwoEdgeEstimate) (hW : PeakWeighted.WeightedTailBound) :
        Target.SharpMaximumTermTheorem :=
      FinalAssembly.sharp_of_peakExclusion (peakExclusion_of hrf hte hW)   -- PeakExclusionFinal.lean

One build checks everything: `scripts/remote/build Erdos513.PeakExclusionAxioms` —
`[remote] exit=0 log=/home/ubuntu/buildlogs/20261126-122424-28044.log lines=12508`
(9,456 jobs, 0 errors). `#print axioms` of `peakExclusion_of`, `sharp_of_three`,
`PeakCover.cover_three`, `PeakCover.cover_two`, `cover_nine`, `PeakCover.nineAmbient`:
`[propext, Classical.choice, Quot.sound]`. No `sorry`, `native_decide`, new axiom.

**Open hypotheses of the final theorem, exactly three** (all owned by other streams):
1. `CyclicPeakEstimates.RelationFreeEstimate` (Section 8.1, tex 388; stream `estrf`);
2. `CyclicPeakEstimates.TwoEdgeEstimate` (Section 8.1, tex 397-405; stream `estte`);
3. `PeakWeighted.WeightedTailBound` (eq. `eq:weighted`, Section 9.1; stream `w2`). It is used
   three times: the four weighted two-point boxes 1141-1144 of the ninth table, the bootstrap
   `u>1/46`, nothing else.
NOT written: the one-line `theorem peakExclusion : PeakExclusion :=
peakExclusion_of relationFreeEstimate twoEdgeEstimate weightedTailBound` (the three theorems do
not exist yet; add it in a new file `PeakExclusionUnconditional.lean` or similar when they do).

Everything else of Section 9 is proved here: all nine tables covered (2,289 comparison boxes
= 1,073 + 1,216, 509 prune boxes through `PeakPrune.Box.*`, 225 reflection boxes, 3,014 split
nodes = 1,387 + 1,627, all kernel-checked), reflection boxes removed by reversal, the coincident
split, the ambient box of the ninth model, and the classification wired from `ResidueClassGap`.

| File | Lines | State | VM build |
|---|---|---|---|
| `lean/Erdos513/PeakCover.lean` | 217 | **STABLE** | `[remote] exit=0 log=/home/ubuntu/buildlogs/20261126-073032-70048.log lines=797` |
| `lean/Erdos513/PeakCoverModels.lean` | 173 | **STABLE** | `[remote] exit=0 log=/home/ubuntu/buildlogs/20261126-074005-76445.log lines=799` |
| `lean/Erdos513/PeakExclusionAssembly.lean` | 46 | **STABLE** | same log |
| `lean/Erdos513/PeakCoverPrune.lean` | 66 | **STABLE** | `[remote] exit=0 log=/home/ubuntu/buildlogs/20261126-074012-76563.log lines=797` |
| `lean/Erdos513/PeakCoverEight.lean` (generated) | 157 | **STABLE** | `[remote] exit=0 log=/home/ubuntu/buildlogs/20261126-074058-77379.log lines=4022` |
| `lean/Erdos513/PeakCoverNine.lean` | 79 | **STABLE** | `[remote] exit=0 log=/home/ubuntu/buildlogs/20261126-122344-27652.log lines=890` |
| `lean/Erdos513/PeakExclusionProof.lean` | 52 | **STABLE** | `[remote] exit=0 log=/home/ubuntu/buildlogs/20261126-122424-28044.log lines=12508` |
| `lean/Erdos513/PeakExclusionFinal.lean` | 21 | **STABLE** | same log |
| `lean/Erdos513/PeakExclusionAxioms.lean` | 19 | **STABLE** | same log |
| `scripts/certificates/generate_s_cover.py` | 427 | done | – |
| `Certificates/SurrogateSBoxes_<tag>_<nnnn>.lean` (146 generated) | – | all built (coordinator batches; they are dependencies of the last log) | |
| `Certificates/SurrogateSCover_<tag>.lean` (9 generated) | – | all built | |

Samples built by this stream before the batches: `SurrogateSCover_allPairs`
(`…073244-71635.log`), `SurrogateSBoxes_order2_0000` (`…073312-72004.log`),
`SurrogateSBoxes_coincident4_0000` (`…074341-79390.log`), all exit=0.

## Module lists of the two batches (both passed)

Eight integer models: `Erdos513.Certificates.SurrogateSCover_<tag>`, tag in `euclidean,
apMiddleF, apMiddleH, allPairs, twoEdgesF, twoEdgesG, order2, order3`; each imports its box modules
`Erdos513.Certificates.SurrogateSBoxes_<tag>_<nnnn>` (`nnnn` from `0000`; 7, 6, 5, 3, 3, 5, 21, 20
modules, 16 comparison boxes each, 1,073 boxes). Ninth model:
`Erdos513.Certificates.SurrogateSCover_coincident4`, importing
`Erdos513.Certificates.SurrogateSBoxes_coincident4_0000 … _0075` (1,216 boxes).

## `PeakCover.lean` — exact interface (`namespace Erdos513.PeakCover`)

    structure Peak {f : ℂ → ℂ} (K : LocalKnots f) : Prop where
      cap : ∃ C : ℝ,C<85459/50000 ∧ K.Capped C
      left : K.gap 0<K.gap 1
      right : K.gap 2<K.gap 1
    theorem Peak.capped0 (h : Peak K) (hf : Differentiable ℂ f) : K.Capped (85459/50000)
    theorem Peak.capped1 (h : Peak K) (hf : Differentiable ℂ f) : K.Capped (171/100)

    def gapResidues (μ : Three.Model) (E d D : ℕ) (i : Fin 3) : ℤ :=
      if Three.cls μ i=0 then -9*(E:ℤ) else if Three.cls μ i=1 then -9*(E:ℤ)-(d:ℤ)
      else -9*(E:ℤ)+(E:ℤ)+(D:ℤ)
    theorem residues_eq (μ) (K : LocalKnots f) :
        PeakModelThree.residues μ K=gapResidues μ (K.gap 1) (K.gap 0) (K.gap 2)      -- rfl
    structure GapClass3 (μ : Three.Model) (E d D : ℕ) [NeZero E] : Prop where
      ne : d+D≠E
      cyc : CyclicCap (D:=E) (Three.sampleNorm μ) (gapResidues μ E d D)
      ceilH : d*Three.height μ≤Three.ceilingH μ*E
      ceilG : D*Three.height μ≤Three.ceilingG μ*E
    def Class3 (μ : Three.Model) (K : LocalKnots f) : Prop := GapClass3 μ (K.gap 1) (K.gap 0) (K.gap 2)
    def Class2 (μ : Two.Model) (K : LocalKnots f) : Prop :=
      K.gap 0+K.gap 2=K.gap 1 ∧ K.gap 0*Two.height μ=K.gap 1
    def Class9 (K : LocalKnots f) : Prop :=
      K.gap 0+K.gap 2=K.gap 1 ∧ 2*K.gap 0<K.gap 1 ∧ 3*K.gap 0≠K.gap 1

    def point3 (μ : Three.Model) (K : LocalKnots f) : Fin 2 → ℝ := ![a K (Three.height μ),b K (Three.height μ)]
    def Excluded3 (μ : Three.Model) (x : Fin 2 → ℝ) : Prop :=
      ∀ {f : ℂ → ℂ},Differentiable ℂ f → ∀ K : LocalKnots f,Peak K → Class3 μ K → point3 μ K≠x
    def Excluded2 (μ : Two.Model) (x : Fin 3 → ℝ) : Prop :=
      ∀ {f : ℂ → ℂ},Differentiable ℂ f → ∀ K : LocalKnots f,Peak K → Class2 μ K → pointTwo μ K≠x
    def Excluded9 (x : Fin 4 → ℝ) : Prop :=
      ∀ {f : ℂ → ℂ},Differentiable ℂ f → ∀ K : LocalKnots f,Peak K → Class9 K → PeakModelNine.point K≠x
    def symmetric : Three.Model → Bool      -- true for euclidean, apMiddleF, allPairs, twoEdgesF
    def Tree3 (μ : Three.Model) (x : Fin 2 → ℝ) : Prop := Excluded3 μ x ∨ (symmetric μ=true ∧ x 1<x 0)
    def Tree2 (μ : Two.Model) (x : Fin 3 → ℝ) : Prop := Excluded2 μ x ∨ (μ=.order2 ∧ x 1<x 0)
    def box {n : ℕ} (lo hi : Fin n → ℚ) : Box n := ⟨lo,hi⟩
    def unitBox (n : ℕ) : Box n := ⟨fun _ => 0,fun _ => 1⟩
    def nineBox : Box 4 := ⟨![3/8,3/8,1/46,0],![199/200,199/200,1/2,1]⟩

Leaves (comparison boxes take exactly the conclusions of `SurrogateSBox.Three.boxCheck_sound4`,
`SurrogateSBox.Two.boxCheck_sound8` and the planned `SurrogateSBox9.boxCheck_sound16`):

    theorem tree3_of_margin (μ : Three.Model) (lo hi : Fin 2 → ℚ)
        (h : ∀ p : Fin 3 → ℝ,(lo 0:ℝ)≤p 0 → p 0≤(hi 0:ℝ) → (lo 1:ℝ)≤p 1 → p 1≤(hi 1:ℝ) →
          ∃ raw : Fin 3 → Three.Index → ℂ,0<Three.complexMargin μ raw p) :
        ∀ x,(box lo hi).Contains x → Tree3 μ x
    theorem excluded3_of_prune (μ : Three.Model) (lo hi : Fin 2 → ℚ)
        (h : ∀ {f : ℂ → ℂ},Differentiable ℂ f → ∀ K : LocalKnots f,Peak K → Class3 μ K →
          ¬(∀ i,(lo i:ℝ)≤point3 μ K i ∧ point3 μ K i≤(hi i:ℝ))) :
        ∀ x,(box lo hi).Contains x → Excluded3 μ x
    theorem tree3_of_excluded (μ) (lo hi : Fin 2 → ℚ) (h : ∀ x,(box lo hi).Contains x → Excluded3 μ x) :
        ∀ x,(box lo hi).Contains x → Tree3 μ x
    theorem tree3_of_reflection (μ) (lo hi : Fin 2 → ℚ) (hs : symmetric μ=true) (h : hi 1<lo 0) :
        ∀ x,(box lo hi).Contains x → Tree3 μ x
    theorem tree2_of_margin (μ : Two.Model) (lo hi : Fin 3 → ℚ)
        (h : ∀ p : Fin 3 → ℝ,(∀ i,(lo i:ℝ)≤p i ∧ p i≤(hi i:ℝ)) →
          ∃ raw : Fin 3 → Two.Index → ℂ,0<Two.complexMargin μ raw p) :
        ∀ x,(box lo hi).Contains x → Tree2 μ x
    theorem excluded2_of_prune (μ : Two.Model) (lo hi : Fin 3 → ℚ)
        (h : ∀ {f},Differentiable ℂ f → ∀ K : LocalKnots f,Peak K → Class2 μ K →
          ¬(∀ i,(lo i:ℝ)≤pointTwo μ K i ∧ pointTwo μ K i≤(hi i:ℝ))) :
        ∀ x,(box lo hi).Contains x → Excluded2 μ x
    theorem tree2_of_excluded, theorem tree2_of_reflection (lo hi : Fin 3 → ℚ) (h : hi 1<lo 0) :
        ∀ x,(box lo hi).Contains x → Tree2 .order2 x
    theorem excluded9_of_margin (lo hi : Fin 4 → ℚ)
        (h : ∀ p : Fin 4 → ℝ,(∀ i,(lo i:ℝ)≤p i ∧ p i≤(hi i:ℝ)) →
          ∃ raw : Fin 3 → SurrogateS9Model.Index → ℂ,0<SurrogateS9Model.complexMargin9 raw p) :
        ∀ x,(box lo hi).Contains x → Excluded9 x
    theorem excluded9_of_prune (lo hi : Fin 4 → ℚ)
        (h : ∀ {f},Differentiable ℂ f → ∀ K : LocalKnots f,Peak K → Class9 K →
          ¬(∀ i,(lo i:ℝ)≤PeakModelNine.point K i ∧ PeakModelNine.point K i≤(hi i:ℝ))) :
        ∀ x,(box lo hi).Contains x → Excluded9 x

Tree nodes, generic in the dimension and the statement:

    theorem split {n : ℕ} {P : (Fin n → ℝ) → Prop} (b bl bu : Box n) (i : Fin n) (cut : ℚ)
        (hl : subsetCheck (lowerBox b i cut) bl=true) (hu : subsetCheck (upperBox b i cut) bu=true)
        (el : ∀ x,bl.Contains x → P x) (eu : ∀ x,bu.Contains x → P x) : ∀ x,b.Contains x → P x
    theorem of_subset {n : ℕ} {P : (Fin n → ℝ) → Prop} (a b : Box n) (h : subsetCheck a b=true)
        (hb : ∀ x,b.Contains x → P x) : ∀ x,a.Contains x → P x

## Generated modules (`python3 -u scripts/certificates/generate_s_cover.py`, 4 s, stdlib only)

Inputs: `references/original/source/anc/S-peaks.json`, manifests `data/s_corners/<tag>.json`. A box
names its raw row by `id`, not by list position (Euclidean and the coincident tables have gaps).
The generator asserts corner order/points against the manifest, that the boxes have total volume 1
and form a recursive binary partition, and (default pre-check, the exact mirror `allowance` of
`SurrogateSBox_test_box.py`) that every box check will pass: least slack per model euclidean
1.2e-4 (box 99), apMiddleF 1.09e-5 (63), apMiddleH 3.4e-4 (44), allPairs 1.9e-3 (77), twoEdgesF
4.6e-3 (77), twoEdgesG 1.2e-3 (24), order2 1.2e-3 (233), order3 3.6e-3 (295).

- `SurrogateSBoxes_<tag>_<nnnn>.lean`, namespace `Erdos513.Certificates.SurrogateSBoxes.<tag>`:
  `theorem box<b:05d> : ∀ x,(PeakCover.box lo hi).Contains x → Tree3 .<tag> x` (`Tree2` for
  order2/order3), `b` = position in the table's `boxes` list.
- `SurrogateSCover_<tag>.lean`, namespace `Erdos513.Certificates.SurrogateSCover.<tag>`:

      structure Prunes : Prop where        -- one field per ENERGY box
        prune<b:05d> : ∀ x,(PeakCover.box lo hi).Contains x → Excluded3 .<tag> x     -- Excluded2 for order2/3
      theorem refl<b:05d> : …Tree… (reflection boxes, proved here)
      theorem node<k:05d> (hp : Prunes) : …
      theorem cover (hp : Prunes) : ∀ x,(unitBox 2).Contains x → Tree3 .<tag> x      -- unitBox 3 / Tree2

  Energy boxes per model: euclidean 1, apMiddleF 8, apMiddleH 6, allPairs 6, twoEdgesF 6,
  twoEdgesG 2, order2 44, order3 24. Reflection boxes: 45, 53, 0, 27, 27, 0, 73, 0.

## `PeakCoverModels.lean` and `PeakExclusionAssembly.lean` (`namespace Erdos513.PeakCover`)

    theorem Peak.reversed (hf : Differentiable ℂ f) {K : LocalKnots f} (hP : Peak K) :
        ∃ (g : ℂ → ℂ) (_ : Differentiable ℂ g) (K' : LocalKnots g),Peak K' ∧
          (K'.gap 0=K.gap 2 ∧ K'.gap 1=K.gap 1 ∧ K'.gap 2=K.gap 0) ∧ ∀ h : ℕ,a K' h=b K h ∧ b K' h=a K h
    theorem GapClass3.congr [NeZero E] [NeZero E'] (h : GapClass3 μ E d D) (hE : E'=E) (hd : d'=d) (hD : D'=D) :
        GapClass3 μ E' d' D'
    theorem no_peak3 (μ : Three.Model) (hc : ∀ x,(unitBox 2).Contains x → Tree3 μ x)
        (hf : Differentiable ℂ f) (K : LocalKnots f) (hP : Peak K) (hC : Class3 μ K)
        (hrev : symmetric μ=true → GapClass3 μ (K.gap 1) (K.gap 2) (K.gap 0)) : False
    theorem no_peak2 (μ : Two.Model) (hc : ∀ x,(unitBox 3).Contains x → Tree2 μ x)
        (hf : Differentiable ℂ f) (K : LocalKnots f) (hP : Peak K) (hC : Class2 μ K) : False
    def NineAmbient : Prop :=
      ∀ {f : ℂ → ℂ},Differentiable ℂ f → ∀ K : LocalKnots f,Peak K → Class9 K →
        ((3/8:ℝ)≤a K 8 ∧ a K 8≤199/200) ∧ ((3/8:ℝ)≤b K 8 ∧ b K 8≤199/200) ∧ (1/46:ℝ)≤PeakModelNine.u K
    theorem no_peak9 (hc : ∀ x,nineBox.Contains x → Excluded9 x) (hamb : NineAmbient)
        (hf : Differentiable ℂ f) (K : LocalKnots f) (hP : Peak K) (hC : Class9 K) : False
    theorem no_coincident_peak (h2 : ∀ μ : Two.Model,∀ x,(unitBox 3).Contains x → Tree2 μ x)
        (h9 : ∀ x,nineBox.Contains x → Excluded9 x) (hamb : NineAmbient) (hf : Differentiable ℂ f)
        (K : LocalKnots f) (hP : Peak K) (hsum : K.gap 0+K.gap 2=K.gap 1) : False
        -- the coincident classification (2d=E | 3d=E | order ≥4 after orienting 2d≤E) is done here

    def ThreeClassification : Prop :=            -- = ResidueClassGap.gap_classification_exists hrf hte
      ∀ (E d D : ℕ) [NeZero E],0<d → d<E → 0<D → D<E → d+D≠E →
        ∃ μ : Three.Model,(GapClass3 μ E d D ∨ GapClass3 μ E D d) ∧
          (symmetric μ=true → GapClass3 μ E d D ∧ GapClass3 μ E D d)
    theorem peakExclusion_of_covers (hclass : ThreeClassification)
        (h3 : ∀ μ : Three.Model,∀ x,(unitBox 2).Contains x → Tree3 μ x)
        (h2 : ∀ μ : Two.Model,∀ x,(unitBox 3).Contains x → Tree2 μ x)
        (h9 : ∀ x,nineBox.Contains x → Excluded9 x) (hamb : NineAmbient) : PeakExclusion

## `PeakCoverPrune.lean`, `PeakCoverEight.lean`, `PeakCoverNine.lean` (`namespace Erdos513.PeakCover`)

Adapters whose hypotheses are literally the generated shapes of `PeakPrune.Box.prune_<model>_<NNNNN>`:

    theorem excluded3_of_energy (μ : Three.Model) (lo hi : Fin 2 → ℚ) (h : <sprune three-energy shape>) :
        ∀ x,(box lo hi).Contains x → Excluded3 μ x
    theorem excluded2_of_energy (μ : Two.Model) (lo hi : Fin 3 → ℚ) (h : <sprune two-energy shape>) :
        ∀ x,(box lo hi).Contains x → Excluded2 μ x
    theorem excluded9_of_test (lo hi : Fin 4 → ℚ) (h : <sprune ninth-model shape>) :
        ∀ x,(box lo hi).Contains x → Excluded9 x
    theorem excluded9_of_weighted (W : ∀ {f : ℂ → ℂ},LocalKnots f → Prop) (lo hi : Fin 4 → ℚ)
        (hW : ∀ {f : ℂ → ℂ},Differentiable ℂ f → ∀ K : LocalKnots f,Peak K → Class9 K → W K)
        (h : <sprune weighted shape with `W K` as extra hypothesis>) : ∀ x,(box lo hi).Contains x → Excluded9 x

Generated `PeakCoverEight.lean`: `theorem prunes_<tag> : SurrogateSCover.<tag>.Prunes` (97 energy
boxes) and, hypothesis-free,

    theorem cover_three (μ : Three.Model) : ∀ x,(unitBox 2).Contains x → Tree3 μ x
    theorem cover_two (μ : Two.Model) : ∀ x,(unitBox 3).Contains x → Tree2 μ x

`PeakCoverNine.lean`:

    theorem weightedExclusion (hW : PeakWeighted.WeightedTailBound) (hf : Differentiable ℂ f)
        (K : LocalKnots f) (hP : Peak K) (hC : Class9 K) : PeakPrune.WeightedExclusion K
    theorem three_eighths_le {x : ℝ} (hx : 0≤x) (h : 1/2500<x^8) : (3/8:ℝ)≤x
    theorem nineAmbient (hW : PeakWeighted.WeightedTailBound) : NineAmbient

`nineAmbient`: `a,b≥3/8` from `PeakRadial.y_gt`, `β_gt` (`y,β>1/2500`, `(3/8)^8<1/2500`);
`a≤199/200` from `y≤(r₀/r₁)^{2d}≤C_0²-2<(199/200)^8` (uses `2d<E`); `b≤199/200` from
`β²≤(r₁/r₂)^{2D}≤C_0²-2<(199/200)^16` (uses `D<E`; margin 1.6e-3 — the cap `C_0`, not `C_1`, is
needed here, which is why `Peak` carries the strict cap); both via `PeakPrune.middle_energy`;
`u≥1/46` from `PeakWeighted.bootstrap`.

## `PeakExclusionProof.lean` (`namespace Erdos513`)

    theorem peakExclusion_of_estimates_and_ninth (hrf) (hte)
        (h9 : ∀ x,nineBox.Contains x → Excluded9 x) (hamb : NineAmbient) : PeakExclusion
    theorem nineWeighted (hW : PeakWeighted.WeightedTailBound) : Certificates.SurrogateSCover.coincident4.Weighted
    theorem cover_nine (hW : PeakWeighted.WeightedTailBound) : ∀ x,nineBox.Contains x → Excluded9 x
    theorem peakExclusion_of (hrf) (hte) (hW) : PeakExclusion

## Ninth model, generated modules (`python3 -u scripts/certificates/generate_s_cover.py --nine`)

- `SurrogateSBoxes_coincident4_<nnnn>.lean`: `theorem box<b:05d> : ∀ x,(PeakCover.box lo hi).Contains x →
  Excluded9 x` by `excluded9_of_margin` and `SurrogateSBox9.boxCheck_sound16` with the sixteen corner
  certificates of `data/s9_corners/coincident4.json` (corner order `8*v0+4*v1+2*v2+v3`).
- `SurrogateSCover_coincident4.lean`: `def Weighted : Prop` (the weighted exclusion for every peak
  configuration of the ninth class), 408 prune leaves by `excluded9_of_test`, 4 by
  `excluded9_of_weighted`, 1,627 split nodes, and
  `theorem cover (hw : Weighted) : ∀ x,nineBox.Contains x → Excluded9 x`.

## Decisions and things a successor should know

- Stream `sprune` also published `PeakPrune.Cover.prunes_<tag>` / `prune_coincident4_<b>`; they are
  NOT used here (this stream adapts `PeakPrune.Box.*` directly in `PeakCoverEight` and in the ninth
  cover). Either route is fine; do not mix them in one module.
- A table box names its raw row by `id`, not by list position.
- The generated cover modules of the eight integer models keep a `structure Prunes` parameter
  (discharged in `PeakCoverEight`); warnings "Variable name `hp` is not explicitly referenced" in
  node theorems whose subtree has no energy box are harmless.
- Regenerating is deterministic: `python3 -u scripts/certificates/generate_s_cover.py` rewrites the
  78 modules of the eight integer models and `PeakCoverEight.lean` byte-identically (4 s);
  `--nine` rewrites the 77 modules of the ninth model.
