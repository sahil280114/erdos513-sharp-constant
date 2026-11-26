"""Mirror of the Lean prune tests of Table S (Section 9.3) and generator of their data.

Stdlib only.  Run from the repository root:

    python3 -u scripts/certificates/PeakPrune_generate.py            # check only
    python3 -u scripts/certificates/PeakPrune_generate.py --emit     # also write files

The functions below reproduce, in exact rational arithmetic, the Boolean tests
of `lean/Erdos513/PeakPruneTests.lean` (`energyTest`, `centralTest`,
`radialTest`, `twoPointTest`, `weightedTest`, the reflection comparison) and
`SurrogateS9Powers.powerCheck`.  Every prune box of Table S
(`references/original/source/anc/S-peaks.json`, field `prune`) must be accepted
by the test named in the table; the script stops otherwise.

With `--emit` it writes
  * `lean/Erdos513/PeakPruneBox<Model>Part<k>.lean`: one theorem per prune box,
    `Erdos513.PeakPrune.Box.prune_<model>_<index>`, proved by `decide +kernel`;
  * `lean/Erdos513/PeakPruneBoxes.lean`: imports all of them;
  * `data/s_prunes/<model>.json`: box index -> Lean module, theorem name, kind.

Box index: the 0-based position of the box in the model's `boxes` list.
`<model>`: `euclidean`, `apMiddleF`, `apMiddleH`, `allPairs`, `twoEdgesF`,
`twoEdgesG` (constructors of `SurrogateSModels.Three.Model`), `order2`, `order3`
(`SurrogateSModels.Two.Model`), `coincident4` (the ninth model).
Two sets of per-box theorems are written (same tests, same indices):
  * `PeakPruneBox<Model>Part<k>.lean`, `Erdos513.PeakPrune.Box.prune_<model>_<index>`:
    hypotheses of the model inequalities (`PeakModelExclusion`), all prune kinds;
  * `PeakPruneCover<Model>Part<k>.lean`, `Erdos513.PeakPrune.Cover.prune_<model>_<index>`:
    the interface of `PeakCover.excluded3_of_prune` / `excluded2_of_prune` /
    `excluded9_of_prune` (`Peak K → Class… K → ¬ box`), every kind except
    `reflection` (the cover needs nothing for those); umbrella
    `PeakPruneCovers.lean`;
  * `PeakPrunePrunes.lean`: `Erdos513.PeakPrune.Cover.prunes_<model>`, the
    hypothesis `Certificates.SurrogateSCover.<model>.Prunes` of the cover module
    of each of the eight integer models.
For a `central-energy` box the certified lower bounds `va`, `vb` of
`a_lo^(16 u_hi)`, `b_lo^(16(1-u_lo))` are the largest multiples of `2^-42` with
`va^k <= a_lo^j` (`16 u_hi = j/k` in lowest terms), as in the audit
`audit/arithmetic_gaps/verify_sd_geometry_prunes.py` (`pow_lower`).
Prepared with AI assistance.
"""
from fractions import Fraction as Q
from pathlib import Path
import json
import sys

ROOT = Path(__file__).resolve().parents[2]
SRC = ROOT / "references/original/source/anc/S-peaks.json"
LEAN = ROOT / "lean/Erdos513"
MANIFEST = ROOT / "data/s_prunes"

C1 = Q(171, 100)
T = C1 * C1 - 2
SCALE = 2 ** 42
PART = 60  # theorems per generated module

MODELS = {  # table name -> (Lean name, family, r, s)
    "Euclidean": ("euclidean", "three", 8, 8),
    "AP-middle-F": ("apMiddleF", "three", 1, 1),
    "AP-middle-H": ("apMiddleH", "three", 1, 1),
    "All-pairs": ("allPairs", "three", 1, 1),
    "Two-edges-F": ("twoEdgesF", "three", 1, 1),
    "Two-edges-G": ("twoEdgesG", "three", 2, 3),
    "Coincident-2": ("order2", "two", 1, 1),
    "Coincident-3": ("order3", "two", 1, 2),
    "Coincident-4": ("coincident4", "nine", None, None),
}
SYMMETRIC = {"Euclidean", "AP-middle-F", "All-pairs", "Two-edges-F", "Coincident-2"}
KINDS = {"three": ("energy", "reflection"), "two": ("energy", "reflection"),
         "nine": ("central-energy", "radial", "two-point", "weighted-two-point")}


# ---- mirrors of the Lean tests ------------------------------------------------

def energy_test(r, s, alo, blo):
    """`PeakPrune.energyTest r s alo blo`."""
    return 0 <= alo and 0 <= blo and T < alo ** (2 * r) + blo ** (2 * s)


def pow_q(x, j):
    """`SurrogateS9Powers.powQ`."""
    return x ** j if j >= 0 else 1 / (x ** (-j))


def power_check(x, r, lo, hi):
    """`SurrogateS9Powers.powerCheck x r lo hi`."""
    return (0 <= lo and 0 <= hi and lo ** r.denominator <= pow_q(x, r.numerator)
            and pow_q(x, r.numerator) <= hi ** r.denominator)


def pow_lower(x, p):
    """Largest multiple `v` of 2^-42 with `v^den <= x^num`, `p = num/den`."""
    assert 0 <= x <= 1 and p >= 0
    y = x ** p.numerator
    den = p.denominator
    lo, hi = 0, SCALE + 1
    while hi - lo > 1:
        mid = (lo + hi) // 2
        if mid ** den * y.denominator <= y.numerator * SCALE ** den:
            lo = mid
        else:
            hi = mid
    return Q(lo, SCALE)


def central_test(lo, hi, va, vb):
    """`PeakPrune.centralTest lo hi va vb`."""
    return (power_check(lo[0], 16 * hi[2], va, Q(1))
            and power_check(lo[1], 16 * (1 - lo[2]), vb, Q(1))
            and 0 < lo[0] and 0 < lo[1] and 0 <= hi[2] and lo[2] <= 1 and T < va + vb)


def radial_test(hi):
    """`PeakPrune.radialTest hi`."""
    y, beta = hi[0] ** 8, hi[1] ** 8
    return ((y <= Q(19, 100) and beta <= Q(19, 100)) or (y <= Q(3, 20) and beta <= Q(23, 100))
            or (y <= Q(23, 100) and beta <= Q(3, 20)))


def two_point_test(hi):
    """`PeakPrune.twoPointTest hi`."""
    return hi[0] <= Q(65, 100) and hi[1] <= Q(87, 100)


def weighted_test(hi):
    """`PeakPrune.weightedTest hi`."""
    return hi[0] <= Q(72, 100) and hi[1] <= Q(87, 100) and hi[2] <= Q(2, 25)


# ---- Lean text ----------------------------------------------------------------

def lean_q(x):
    return str(x.numerator) if x.denominator == 1 else f"{x.numerator}/{x.denominator}"


def lean_vec(v):
    return "![" + ",".join(lean_q(x) for x in v) + "]"


HEADER = """/- GENERATED by scripts/certificates/PeakPrune_generate.py; do not edit.
Prune boxes of the supplementary Table S, model `{ctor}`, part {part}: one
theorem per box that the table marks with a `prune` kind ({kinds}).
`prune_{ctor}_NNNNN` is the box with 0-based index `NNNNN` in the model's
`boxes` list; its corners are copied from the JSON `box` field
`{boxdoc}`. Each Boolean test is evaluated by the kernel.
Original mathematics: Will Howe, Grant Huffman, Jensen Kohlmeyer, Liam Kruer,
Hexagon 2611.00583v1, Section 9.3 and supplementary Table S.
Prepared with AI assistance. -/
import Erdos513.PeakPruneTests

namespace Erdos513.PeakPrune.Box
open SurrogateSModels PeakModelParameters

"""

THREE_ENERGY = """theorem {name} : ∀ {{f : ℂ → ℂ}}, Differentiable ℂ f → ∀ K : LocalKnots f,
    K.gap 0*Three.height Three.Model.{ctor}≤Three.ceilingH Three.Model.{ctor}*K.gap 1 →
    K.gap 2*Three.height Three.Model.{ctor}≤Three.ceilingG Three.Model.{ctor}*K.gap 1 →
    K.Capped (171/100) →
    ¬((({alo}:ℚ):ℝ)≤pointThree Three.Model.{ctor} K 0 ∧
      pointThree Three.Model.{ctor} K 0≤(({ahi}:ℚ):ℝ) ∧
      (({blo}:ℚ):ℝ)≤pointThree Three.Model.{ctor} K 1 ∧
      pointThree Three.Model.{ctor} K 1≤(({bhi}:ℚ):ℝ)) :=
  three_energy Three.Model.{ctor} ({alo}) ({ahi}) ({blo}) ({bhi}) (by decide +kernel)

"""

THREE_REFLECTION = """theorem {name} : ∀ p : Fin 3 → ℝ,(({alo}:ℚ):ℝ)≤p 0 → p 0≤(({ahi}:ℚ):ℝ) →
    (({blo}:ℚ):ℝ)≤p 1 → p 1≤(({bhi}:ℚ):ℝ) → p 1<p 0 :=
  reflection2 ({alo}) ({ahi}) ({blo}) ({bhi}) (by decide +kernel)

"""

TWO_ENERGY = """theorem {name} : ∀ {{f : ℂ → ℂ}}, Differentiable ℂ f → ∀ K : LocalKnots f,
    K.gap 0*Two.height Two.Model.{ctor}=Two.ceiling Two.Model.{ctor}*K.gap 1 →
    K.gap 0+K.gap 2=K.gap 1 → K.Capped (171/100) →
    ¬(∀ i,(({lo} i:ℚ):ℝ)≤pointTwo Two.Model.{ctor} K i ∧
      pointTwo Two.Model.{ctor} K i≤(({hi} i:ℚ):ℝ)) :=
  two_energy Two.Model.{ctor} {lo} {hi} (by decide +kernel)

"""

TWO_REFLECTION = """theorem {name} : ∀ p : Fin 3 → ℝ,
    (∀ i,(({lo} i:ℚ):ℝ)≤p i ∧ p i≤(({hi} i:ℚ):ℝ)) → p 1<p 0 :=
  reflection3 {lo} {hi} (by decide +kernel)

"""

NINE = """theorem {name} : ∀ {{f : ℂ → ℂ}}, Differentiable ℂ f → ∀ K : LocalKnots f,
    K.gap 0+K.gap 2=K.gap 1 → K.Capped (171/100) →{extra}
    ¬(∀ i,(({lo} i:ℚ):ℝ)≤PeakModelNine.point K i ∧
      PeakModelNine.point K i≤(({hi} i:ℚ):ℝ)) :=
  {helper} {lo} {hi}{cert} (by decide +kernel)

"""

SHAPES = {
    ("three", "energy"):
        "∀ {f : ℂ → ℂ}, Differentiable ℂ f → ∀ K : LocalKnots f, "
        "K.gap 0*Three.height μ≤Three.ceilingH μ*K.gap 1 → "
        "K.gap 2*Three.height μ≤Three.ceilingG μ*K.gap 1 → K.Capped (171/100) → "
        "¬(((a_lo:ℚ):ℝ)≤pointThree μ K 0 ∧ pointThree μ K 0≤((a_hi:ℚ):ℝ) ∧ "
        "((b_lo:ℚ):ℝ)≤pointThree μ K 1 ∧ pointThree μ K 1≤((b_hi:ℚ):ℝ))",
    ("three", "reflection"):
        "∀ p : Fin 3 → ℝ,((a_lo:ℚ):ℝ)≤p 0 → p 0≤((a_hi:ℚ):ℝ) → ((b_lo:ℚ):ℝ)≤p 1 → "
        "p 1≤((b_hi:ℚ):ℝ) → p 1<p 0",
    ("two", "energy"):
        "∀ {f : ℂ → ℂ}, Differentiable ℂ f → ∀ K : LocalKnots f, "
        "K.gap 0*Two.height μ=Two.ceiling μ*K.gap 1 → K.gap 0+K.gap 2=K.gap 1 → "
        "K.Capped (171/100) → "
        "¬(∀ i,((lo i:ℚ):ℝ)≤pointTwo μ K i ∧ pointTwo μ K i≤((hi i:ℚ):ℝ))",
    ("two", "reflection"):
        "∀ p : Fin 3 → ℝ,(∀ i,((lo i:ℚ):ℝ)≤p i ∧ p i≤((hi i:ℚ):ℝ)) → p 1<p 0",
    ("nine", "central-energy"):
        "∀ {f : ℂ → ℂ}, Differentiable ℂ f → ∀ K : LocalKnots f, "
        "K.gap 0+K.gap 2=K.gap 1 → K.Capped (171/100) → "
        "¬(∀ i,((lo i:ℚ):ℝ)≤PeakModelNine.point K i ∧ PeakModelNine.point K i≤((hi i:ℚ):ℝ))",
    ("nine", "weighted-two-point"):
        "∀ {f : ℂ → ℂ}, Differentiable ℂ f → ∀ K : LocalKnots f, "
        "K.gap 0+K.gap 2=K.gap 1 → K.Capped (171/100) → PeakPrune.WeightedExclusion K → "
        "¬(∀ i,((lo i:ℚ):ℝ)≤PeakModelNine.point K i ∧ PeakModelNine.point K i≤((hi i:ℚ):ℝ))",
}
SHAPES[("nine", "radial")] = SHAPES[("nine", "central-energy")]
SHAPES[("nine", "two-point")] = SHAPES[("nine", "central-energy")]
BOXDOC = {"three": "[a_lo,a_hi,b_lo,b_hi]", "two": "[a_lo,a_hi,b_lo,b_hi,t_lo,t_hi]",
          "nine": "[a_lo,a_hi,b_lo,b_hi,u_lo,u_hi,t_lo,t_hi]"}
LEAN_MODEL = {"three": "Erdos513.SurrogateSModels.Three.Model.{}",
              "two": "Erdos513.SurrogateSModels.Two.Model.{}",
              "nine": "ninth model (Erdos513.SurrogateS9Model / Erdos513.PeakModelNine)"}


def module_name(ctor, part):
    return f"PeakPruneBox{ctor[0].upper() + ctor[1:]}Part{part}"


def theorem_text(family, ctor, name, why, lo, hi, cert):
    if family == "three":
        args = dict(name=name, ctor=ctor, alo=lean_q(lo[0]), ahi=lean_q(hi[0]),
                    blo=lean_q(lo[1]), bhi=lean_q(hi[1]))
        return (THREE_ENERGY if why == "energy" else THREE_REFLECTION).format(**args)
    if family == "two":
        args = dict(name=name, ctor=ctor, lo=lean_vec(lo), hi=lean_vec(hi))
        return (TWO_ENERGY if why == "energy" else TWO_REFLECTION).format(**args)
    helper = {"central-energy": "central", "radial": "radial", "two-point": "twoPoint",
              "weighted-two-point": "weighted"}[why]
    extra = " WeightedExclusion K →" if why == "weighted-two-point" else ""
    certtxt = f" ({lean_q(cert[0])}) ({lean_q(cert[1])})" if cert else ""
    return NINE.format(name=name, lo=lean_vec(lo), hi=lean_vec(hi), helper=helper,
                       extra=extra, cert=certtxt)


def emit_model(table_name, ctor, family, entries, total, counts, cover_names):
    manifest = {
        "table_model": table_name,
        "lean_model": LEAN_MODEL[family].format(ctor),
        "index": "0-based position in the model's `boxes` list of S-peaks.json",
        "box_field": BOXDOC[family],
        "boxes_total": total,
        "prune_boxes": len(entries),
        "counts": counts,
        "umbrella_module": "Erdos513.PeakPruneBoxes",
        "statement_by_kind": {k: SHAPES[(family, k)] for k in KINDS[family] if counts.get(k)},
        "cover_umbrella_module": "Erdos513.PeakPruneCovers",
        "cover_statement": COVER_SHAPES[family],
        "cover_naming": "Erdos513.PeakPrune.Cover.prune_<model>_<index:05d> for every prune box "
                        "that is not a reflection box; feed it to PeakCover." + CONV[family],
        "entries": {},
    }
    if family != "nine":
        manifest["prunes_theorem"] = f"Erdos513.PeakPrune.Cover.prunes_{ctor}"
        manifest["prunes_module"] = "Erdos513.PeakPrunePrunes"
    modules = []
    kinds = ", ".join(f"`{k}`" for k in KINDS[family] if counts.get(k))
    for part, start in enumerate(range(0, len(entries), PART)):
        module = module_name(ctor, part)
        modules.append(module)
        lines = [HEADER.format(ctor=ctor, part=part, kinds=kinds, boxdoc=BOXDOC[family])]
        for index, why, lo, hi, cert, box in entries[start:start + PART]:
            name = f"prune_{ctor}_{index:05d}"
            lines.append(theorem_text(family, ctor, name, why, lo, hi, cert))
            entry = {"prune": why, "module": f"Erdos513.{module}",
                     "theorem": f"Erdos513.PeakPrune.Box.{name}", "box": box,
                     "lo": lean_vec(lo), "hi": lean_vec(hi)}
            if cert:
                entry["va"], entry["vb"] = lean_q(cert[0]), lean_q(cert[1])
            if index in cover_names:
                entry["cover_module"], entry["cover_theorem"] = cover_names[index]
            manifest["entries"][str(index)] = entry
        lines.append("end Erdos513.PeakPrune.Box\n")
        (LEAN / f"{module}.lean").write_text("".join(lines))
    MANIFEST.mkdir(parents=True, exist_ok=True)
    (MANIFEST / f"{ctor}.json").write_text(
        json.dumps(manifest, indent=1, ensure_ascii=False) + "\n")
    return modules


COVER_HEADER = """/- GENERATED by scripts/certificates/PeakPrune_generate.py; do not edit.
Prune boxes of the supplementary Table S, model `{ctor}`, part {part}, in the
interface of the Section 9 cover (`PeakCover.{conv}`): one theorem
per box that the table marks {kinds} (reflection boxes need none).
`prune_{ctor}_NNNNN` is the box with 0-based index `NNNNN` in the model's
`boxes` list; its corners are copied from the JSON `box` field
`{boxdoc}`. Each Boolean test is evaluated by the kernel.
Original mathematics: Will Howe, Grant Huffman, Jensen Kohlmeyer, Liam Kruer,
Hexagon 2611.00583v1, Section 9.3 and supplementary Table S.
Prepared with AI assistance. -/
import Erdos513.PeakPruneCover

namespace Erdos513.PeakPrune.Cover
open SurrogateSModels PeakModelParameters

"""

COVER_THREE = """theorem {name} : ∀ {{f : ℂ → ℂ}},Differentiable ℂ f → ∀ K : LocalKnots f,
    PeakCover.Peak K → PeakCover.Class3 Three.Model.{ctor} K →
    ¬(∀ i,(({lo} i:ℚ):ℝ)≤PeakCover.point3 Three.Model.{ctor} K i ∧
      PeakCover.point3 Three.Model.{ctor} K i≤(({hi} i:ℚ):ℝ)) :=
  three_cover Three.Model.{ctor} {lo} {hi} (by decide +kernel)

"""

COVER_TWO = """theorem {name} : ∀ {{f : ℂ → ℂ}},Differentiable ℂ f → ∀ K : LocalKnots f,
    PeakCover.Peak K → PeakCover.Class2 Two.Model.{ctor} K →
    ¬(∀ i,(({lo} i:ℚ):ℝ)≤pointTwo Two.Model.{ctor} K i ∧
      pointTwo Two.Model.{ctor} K i≤(({hi} i:ℚ):ℝ)) :=
  two_cover Two.Model.{ctor} {lo} {hi} (by decide +kernel)

"""

COVER_NINE = """theorem {name}{hw} : ∀ {{f : ℂ → ℂ}},Differentiable ℂ f → ∀ K : LocalKnots f,
    PeakCover.Peak K → PeakCover.Class9 K →
    ¬(∀ i,(({lo} i:ℚ):ℝ)≤PeakModelNine.point K i ∧
      PeakModelNine.point K i≤(({hi} i:ℚ):ℝ)) :=
  {helper} {lo} {hi}{cert} (by decide +kernel)

"""

COVER_SHAPES = {
    "three": "∀ {f : ℂ → ℂ},Differentiable ℂ f → ∀ K : LocalKnots f,PeakCover.Peak K → "
             "PeakCover.Class3 μ K → "
             "¬(∀ i,((lo i:ℚ):ℝ)≤PeakCover.point3 μ K i ∧ PeakCover.point3 μ K i≤((hi i:ℚ):ℝ))"
             "   -- lo hi : Fin 2 → ℚ = ![a_lo,b_lo], ![a_hi,b_hi]",
    "two": "∀ {f : ℂ → ℂ},Differentiable ℂ f → ∀ K : LocalKnots f,PeakCover.Peak K → "
           "PeakCover.Class2 μ K → "
           "¬(∀ i,((lo i:ℚ):ℝ)≤pointTwo μ K i ∧ pointTwo μ K i≤((hi i:ℚ):ℝ))",
    "nine": "∀ {f : ℂ → ℂ},Differentiable ℂ f → ∀ K : LocalKnots f,PeakCover.Peak K → "
            "PeakCover.Class9 K → "
            "¬(∀ i,((lo i:ℚ):ℝ)≤PeakModelNine.point K i ∧ PeakModelNine.point K i≤((hi i:ℚ):ℝ))"
            "   -- weighted-two-point boxes take the extra first argument "
            "(hW : PeakWeighted.WeightedTailBound)",
}
CONV = {"three": "excluded3_of_prune", "two": "excluded2_of_prune", "nine": "excluded9_of_prune"}


def cover_module_name(ctor, part):
    return f"PeakPruneCover{ctor[0].upper() + ctor[1:]}Part{part}"


def cover_theorem_text(family, ctor, name, why, lo, hi, cert):
    if family == "three":
        return COVER_THREE.format(name=name, ctor=ctor, lo=lean_vec(lo[:2]), hi=lean_vec(hi[:2]))
    if family == "two":
        return COVER_TWO.format(name=name, ctor=ctor, lo=lean_vec(lo), hi=lean_vec(hi))
    helper = {"central-energy": "central_cover", "radial": "radial_cover",
              "two-point": "twoPoint_cover", "weighted-two-point": "weighted_cover hW"}[why]
    hw = " (hW : PeakWeighted.WeightedTailBound)" if why == "weighted-two-point" else ""
    certtxt = f" ({lean_q(cert[0])}) ({lean_q(cert[1])})" if cert else ""
    return COVER_NINE.format(name=name, lo=lean_vec(lo), hi=lean_vec(hi), helper=helper,
                             hw=hw, cert=certtxt)


def emit_cover_model(ctor, family, entries, counts):
    """Cover-interface theorems for every prune box that is not a reflection box.
    Returns (modules, {index: (module, theorem)})."""
    todo = [e for e in entries if e[1] != "reflection"]
    kinds = ", ".join(f"`{k}`" for k in KINDS[family] if counts.get(k) and k != "reflection")
    modules, names = [], {}
    for part, start in enumerate(range(0, len(todo), PART)):
        module = cover_module_name(ctor, part)
        modules.append(module)
        lines = [COVER_HEADER.format(ctor=ctor, part=part, kinds=kinds, conv=CONV[family],
                                     boxdoc=BOXDOC[family])]
        for index, why, lo, hi, cert, _box in todo[start:start + PART]:
            name = f"prune_{ctor}_{index:05d}"
            lines.append(cover_theorem_text(family, ctor, name, why, lo, hi, cert))
            names[index] = (f"Erdos513.{module}", f"Erdos513.PeakPrune.Cover.{name}")
        lines.append("end Erdos513.PeakPrune.Cover\n")
        (LEAN / f"{module}.lean").write_text("".join(lines))
    return modules, names


PRUNES_HEADER = """/- GENERATED by scripts/certificates/PeakPrune_generate.py; do not edit.
The hypothesis `Prunes` of the cover module of each of the eight integer models
of Table S (`Certificates.SurrogateSCover.<model>.Prunes`, one field
`prune<index>` per energy box): `Erdos513.PeakPrune.Cover.prunes_<model>`.
Prepared with AI assistance. -/
{imports}

namespace Erdos513.PeakPrune.Cover

"""


def emit_prunes(per_model):
    """per_model: list of (ctor, family, cover modules, energy indices)."""
    imports = []
    body = []
    for ctor, family, modules, indices in per_model:
        imports += [f"import Erdos513.{m}" for m in modules]
        imports.append(f"import Erdos513.Certificates.SurrogateSCover_{ctor}")
        fields = ",\n    ".join(
            f"prune{b:05d} := PeakCover.{CONV[family]} _ _ _ @prune_{ctor}_{b:05d}"
            for b in indices)
        body.append(
            f"/-- The {len(indices)} energy prune boxes of Table S model `{ctor}`. -/\n"
            f"theorem prunes_{ctor} : Certificates.SurrogateSCover.{ctor}.Prunes :=\n"
            f"  {{ {fields} }}\n\n")
    (LEAN / "PeakPrunePrunes.lean").write_text(
        PRUNES_HEADER.format(imports="\n".join(imports)) + "".join(body)
        + "end Erdos513.PeakPrune.Cover\n")


COVERS_UMBRELLA = """/- GENERATED by scripts/certificates/PeakPrune_generate.py; do not edit.
All {count} non-reflection prune boxes of the supplementary Table S in the
interface of the Section 9 cover: `Erdos513.PeakPrune.Cover.prune_<model>_<index>`.
Prepared with AI assistance. -/
{imports}
"""

UMBRELLA = """/- GENERATED by scripts/certificates/PeakPrune_generate.py; do not edit.
All {count} prune boxes of the supplementary Table S (Section 9.3): one theorem
`Erdos513.PeakPrune.Box.prune_<model>_<index>` per box. The manifests
`data/s_prunes/<model>.json` map box indices to modules, theorem names and kinds.
Prepared with AI assistance. -/
{imports}
"""


def main():
    do_emit = "--emit" in sys.argv[1:]
    tables = json.loads(SRC.read_text())
    assert list(tables) == list(MODELS), list(tables)
    total = 0
    cover_total = 0
    all_modules = []
    all_cover_modules = []
    per_model = []
    for name, (ctor, family, r, s) in MODELS.items():
        boxes = tables[name]["boxes"]
        entries = []
        counts = {}
        worst = {}
        maxden = 0
        for index, box in enumerate(boxes):
            if "prune" not in box:
                continue
            why = box["prune"]
            assert why in KINDS[family], (name, index, why)
            b = tuple(map(Q, box["box"]))
            lo, hi = b[0::2], b[1::2]
            cert = None
            if why == "reflection":
                assert name in SYMMETRIC, (name, index)
                ok, margin = hi[1] < lo[0], lo[0] - hi[1]
            elif why == "energy":
                ok = energy_test(r, s, lo[0], lo[1])
                margin = lo[0] ** (2 * r) + lo[1] ** (2 * s) - T
            elif why == "central-energy":
                pa, pb = 16 * hi[2], 16 * (1 - lo[2])
                maxden = max(maxden, pa.denominator, pb.denominator)
                cert = (pow_lower(lo[0], pa), pow_lower(lo[1], pb))
                ok, margin = central_test(lo, hi, *cert), cert[0] + cert[1] - T
            elif why == "radial":
                ok, margin = radial_test(hi), Q(1)
            elif why == "two-point":
                ok, margin = two_point_test(hi), Q(1)
            else:
                ok, margin = weighted_test(hi), Q(1)
            assert ok, (name, index, box, float(margin))
            counts[why] = counts.get(why, 0) + 1
            worst[why] = min(worst.get(why, margin), margin)
            entries.append((index, why, lo, hi, cert, box["box"]))
        for why in KINDS[family]:
            if counts.get(why):
                print(name, why, counts[why], "accepted; least margin", float(worst[why]),
                      flush=True)
        if maxden:
            print("  largest exponent denominator in the central-energy powers:", maxden)
        total += len(entries)
        if do_emit:
            cover_modules, cover_names = emit_cover_model(ctor, family, entries, counts)
            all_cover_modules += cover_modules
            cover_total += len(cover_names)
            if family != "nine":
                per_model.append((ctor, family, cover_modules, sorted(cover_names)))
            modules = emit_model(name, ctor, family, entries, len(boxes), counts, cover_names)
            all_modules += modules
            print("  wrote", ", ".join(modules + cover_modules), "and",
                  f"data/s_prunes/{ctor}.json", flush=True)
    if do_emit:
        imports = "\n".join(f"import Erdos513.{m}" for m in all_modules)
        (LEAN / "PeakPruneBoxes.lean").write_text(UMBRELLA.format(count=total, imports=imports))
        imports = "\n".join(f"import Erdos513.{m}" for m in all_cover_modules)
        (LEAN / "PeakPruneCovers.lean").write_text(
            COVERS_UMBRELLA.format(count=cover_total, imports=imports))
        emit_prunes(per_model)
        print("  wrote PeakPruneCovers.lean (", cover_total, "boxes ) and PeakPrunePrunes.lean",
              flush=True)
    print("ALL", total, "PRUNE BOXES ACCEPTED BY THE LEAN-MIRROR TESTS", flush=True)


if __name__ == "__main__":
    main()
