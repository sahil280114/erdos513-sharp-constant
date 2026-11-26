# Stream `snum` — kernel-checked corner certificates for Table S

Brief: `notes/push_20261125/briefs/snum.md`. Prefixes: `SurrogateSNat` (Lean),
`scripts/certificates/generate_s_corners_nat.py`, `data/s_corners/`.
Last update: 2026-11-25 21:37 CET. Status: item 1 built and STABLE; item 2 in progress.
Nothing below is proved until its module is listed under "Built on the VM".

## Naming decision (deviation from the brief, on purpose)

The brief names item 2 `Certificates/SurrogateSCornerNat.lean`, but the
ownership rule only lets this stream create files starting with
`SurrogateSNat`. I therefore use `Certificates/SurrogateSNatCorner.lean`.

## Built on the VM

### 1. `lean/Erdos513/SurrogateSNatBounds.lean` — STABLE (do not edit)

`[remote] exit=0 log=/home/ubuntu/buildlogs/20261125-213444-48856.log lines=729`
(`✔ [3803/3803] Built Erdos513.SurrogateSNatBounds (2.5s)`, no warnings, no
`sorry`, no axioms beyond the imports). Imports `SurrogateNatBounds` and
`SurrogateSModels`. Namespace `Erdos513.SurrogateSNatBounds`; `E i` is the
component energy `energyNat (z i)`; coordinate 0 is the AP middle / star centre.

    theorem totalEnergy_three (z : Fin 3 → GI) :
        totalEnergy z=((energyNat (z 0)+energyNat (z 1)+energyNat (z 2):ℕ):ℤ)
    theorem graphSum_complete (z : Fin 3 → GI) :
        graphSum SurrogateSModels.Three.mask z=
          ((2*(energyNat (z 0)*energyNat (z 1)+energyNat (z 0)*energyNat (z 2)+
            energyNat (z 1)*energyNat (z 2)):ℕ):ℤ)
    theorem graphSum_star (z : Fin 3 → GI) :
        graphSum SurrogateSModels.Three.starMask z=
          ((2*(energyNat (z 0)*(energyNat (z 1)+energyNat (z 2))):ℕ):ℤ)

    -- Euclidean, three components
    theorem euclidean_le_of_sq3 (z : Fin 3 → GI) (R : ℕ)
        (h : energyNat (z 0)+energyNat (z 1)+energyNat (z 2)≤R*R) :
        euclidean (fun i => (z i).toC)≤(R:ℝ)
    def rootNat3 (E : Fin 3 → ℕ) : ℕ := sqrtFast (E 0+E 1+E 2)
    theorem euclidean_le_rootNat3 (z : Fin 3 → GI) :
        euclidean (fun i => (z i).toC)≤((rootNat3 (fun i => energyNat (z i)):ℕ):ℝ)

    -- AP, coordinate 0 the middle (mirror of `apBound` / `apCheck_sound`)
    theorem cast_tsub_max (a b u : ℕ) : ((a+b-2*u:ℕ):ℤ)=max 0 ((a:ℤ)+(b:ℤ)-2*(u:ℤ))
    def apNat (E : Fin 3 → ℕ) : ℕ :=
      let S := E 0+E 1+E 2
      let P := E 1*E 2
      let R := sqrtFast S
      let U := sqrtFast P
      let F := 16*S^2
      let L := 4*P+E 0*(E 1+E 2-2*U)
      let B := (R*(F-L)+F-1)/F
      if 0<F ∧ L≤F ∧ S≤R^2 ∧ P≤U^2 ∧ R*(F-L)≤F*B then B else R
    theorem apCheck_of_nat (z : Fin 3 → GI) (R L U F B : ℕ) ... :
        apCheck z (R:ℤ) (L:ℤ) (U:ℤ) (F:ℤ) (B:ℤ)=true
    theorem apNat_sound (z : Fin 3 → GI) :
        complexAP (fun i => (z i).toC)≤((apNat (fun i => energyNat (z i)):ℕ):ℝ)

    -- graph norms, three components (mirror of `graphBound` / `graphCheck_sound`)
    def correctedNat (num den S G : ℕ) : ℕ :=
      let R := sqrtFast S
      let F := 2*den*S^2
      let L := num*G
      let B := (R*(F-L)+F-1)/F
      if 0<den ∧ 0<F ∧ L≤F ∧ S≤R^2 ∧ R*(F-L)≤F*B then B else R
    theorem graphCheck_of_nat3 (mask : Fin 3 → Fin 3 → Bool) (z : Fin 3 → GI)
        (num den G R L F B : ℕ) (hG : graphSum mask z=((G:ℕ):ℤ)) ... :
        graphCheck mask (num:ℤ) (den:ℤ) z (R:ℤ) (L:ℤ) (F:ℤ) (B:ℤ)=true
    theorem correctedNat_sound (mask : Fin 3 → Fin 3 → Bool) (num den G : ℕ) (z : Fin 3 → GI)
        (hk : admissible (kernel mask)) (hG : graphSum mask z=((G:ℕ):ℤ)) :
        complexSurrogate (kernel mask) ((num:ℝ)/(den:ℝ)) (fun i => (z i).toC)≤
          ((correctedNat num den (energyNat (z 0)+energyNat (z 1)+energyNat (z 2)) G:ℕ):ℝ)
    def completeNat3 (num den : ℕ) (E : Fin 3 → ℕ) : ℕ :=
      correctedNat num den (E 0+E 1+E 2) (2*(E 0*E 1+E 0*E 2+E 1*E 2))
    theorem completeNat3_sound (num den : ℕ) (z : Fin 3 → GI) :
        complexSurrogate completeKernel ((num:ℝ)/(den:ℝ)) (fun i => (z i).toC)≤
          ((completeNat3 num den (fun i => energyNat (z i)):ℕ):ℝ)
    def starNat (num den : ℕ) (E : Fin 3 → ℕ) : ℕ :=
      correctedNat num den (E 0+E 1+E 2) (2*(E 0*(E 1+E 2)))
    theorem starNat_sound (num den : ℕ) (z : Fin 3 → GI) :
        complexSurrogate starKernel ((num:ℝ)/(den:ℝ)) (fun i => (z i).toC)≤
          ((starNat num den (fun i => energyNat (z i)):ℕ):ℝ)

    -- model level
    def Three.natBound : SurrogateSModels.Three.Model → (Fin 3 → ℕ) → ℕ
      | .euclidean => rootNat3 | .apMiddleF => apNat | .apMiddleH => apNat
      | .allPairs => completeNat3 21 125 | .twoEdgesF => starNat 1 5 | .twoEdgesG => starNat 1 5
    theorem Three.natBound_sound (m : SurrogateSModels.Three.Model) (z : Fin 3 → GI) :
        (SurrogateSModels.Three.sampleNorm m).complex (fun i => (z i).toC)≤
          ((Three.natBound m (fun i => energyNat (z i)):ℕ):ℝ)
    def Two.natBound (m : SurrogateSModels.Two.Model) : (Fin 2 → ℕ) → ℕ :=
      SurrogateNatBounds.natBound (SurrogateSModels.Two.normModel m)
    theorem Two.natBound_sound (m : SurrogateSModels.Two.Model) (z : Fin 2 → GI) :
        (SurrogateSModels.Two.sampleNorm m).complex (fun i => (z i).toC)≤
          ((Two.natBound m (fun i => energyNat (z i)):ℕ):ℝ)

Two components, norm level: nothing new was needed. `SurrogateNatBounds.rootNat`
/ `euclidean_le_rootNat` (Euclidean) and `SurrogateNatBounds.graphNat num den` /
`graphNat_sound num den z` (complete graph, any weight, in particular 1/5 and
1/4) already cover them.

## Planned (not built yet)

### 2. `lean/Erdos513/Certificates/SurrogateSNatCorner.lean`

`NatData` analogue, one structure per shape, cap `171/100`, grid 512, 19 modes:

    structure Three.NatData (m : Three.Model) (raw : Three.Raw) (p : Fin 3 → ℚ)
    def Three.NatData.lower : ℚ
    theorem Three.NatData.margin_lower (d : Three.NatData m raw p) :
        (d.lower:ℝ)≤Three.margin m raw (fun i => (p i:ℝ))
    structure Two.NatData (m : Two.Model) (raw : Two.Raw) (p : Fin 3 → ℚ)
    theorem Two.NatData.margin_lower (d : Two.NatData m raw p) :
        (d.lower:ℝ)≤Two.margin m raw (fun i => (p i:ℝ))

Three-component certificates use `p = ![a,b,0]` (the third coordinate is
ignored by those models: `SurrogateSModels.Three.margin_congr`).

### 3. Generator and manifests

`scripts/certificates/generate_s_corners_nat.py`; manifests
`data/s_corners/<tag>.json`; certificate modules
`Certificates/SurrogateSNat_<tag>_<nnnnn>.lean` (eight certificates each);
import lists `Certificates/SurrogateSNatAll_<tag>.lean`.
Tags: `euclidean, apMiddleF, apMiddleH, allPairs, twoEdgesF, twoEdgesG,
order2, order3`.

## Not done / open

Items 2, 3, 4.
