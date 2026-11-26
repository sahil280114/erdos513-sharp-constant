#!/usr/bin/env python3
"""Generate the Table D box, cover and final exclusion modules.

For every model this writes
  * box modules: one theorem per comparison box, from eight kernel-checked
    corner certificates and the box interpolation check;
  * one cover module: prune boxes by the Boolean prune tests, and one theorem
    per node of a recursive binary partition of the unit cube;
and finally `DropExclusionProof.lean`. Lean checks everything; this script
only arranges names. Stdlib only; run with python3 -u.
"""
from fractions import Fraction as Q
from pathlib import Path
import argparse
import json
import logging
import sys

sys.stdout.reconfigure(line_buffering=True, write_through=True)
sys.stderr.reconfigure(line_buffering=True, write_through=True)
sys.setrecursionlimit(100000)
ROOT = Path(__file__).resolve().parents[2]
LEAN = ROOT / "lean/Erdos513"
OUT = LEAN / "Certificates"
MODELS = {"Order-2": "order2", "Orders-3-to-5": "orders3to5", "Order-6-and-higher": "order6up"}
BOX_IMPORT = "Erdos513.SurrogateBoxCheck8"
BOX_THEOREM = "SurrogateBox.boxCheck_sound8"


def q(x):
    x = Q(x)
    return f"({x.numerator}:ℚ)" if x.denominator == 1 else f"({x.numerator}/{x.denominator}:ℚ)"


def vec(xs):
    return "![" + ",".join(q(x) for x in xs) + "]"


def load_models():
    models = {}
    for path in sorted((ROOT/"references/original/source/anc").glob("D-equal-gaps-[0-9][0-9].json")):
        for name, m in json.loads(path.read_text()).items():
            if name in models:
                models[name]["rows"].extend(m["rows"])
                models[name]["boxes"].extend(m.get("boxes", []))
            else:
                models[name] = m
    return models


def corners(box):
    lo = [Q(box[0]), Q(box[2]), Q(box[4])]
    hi = [Q(box[1]), Q(box[3]), Q(box[5])]
    return lo, hi


def build_tree(items):
    """items: list of (index, lo, hi). Returns nested tuples.
    ('leaf', index, lo, hi) or ('split', axis, cut, left, right, lo, hi)."""
    if len(items) == 1:
        i, lo, hi = items[0]
        return ("leaf", i, lo, hi)
    lo = [min(it[1][a] for it in items) for a in range(3)]
    hi = [max(it[2][a] for it in items) for a in range(3)]
    best = None
    for axis in range(3):
        for cut in sorted({it[2][axis] for it in items}):
            if cut <= lo[axis] or cut >= hi[axis]:
                continue
            if all(it[2][axis] <= cut or it[1][axis] >= cut for it in items):
                left = [it for it in items if it[2][axis] <= cut]
                score = abs(2*len(left)-len(items))
                if best is None or score < best[0]:
                    best = (score, axis, cut)
    if best is None:
        raise RuntimeError("box set is not a recursive binary partition")
    _, axis, cut = best
    left = [it for it in items if it[2][axis] <= cut]
    right = [it for it in items if it[1][axis] >= cut]
    assert len(left)+len(right) == len(items)
    return ("split", axis, cut, build_tree(left), build_tree(right), lo, hi)


def main():
    logging.basicConfig(level=logging.INFO, format="%(asctime)s %(levelname)s %(message)s")
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--group", type=int, default=16, help="comparison boxes per Lean module")
    parser.add_argument("--models", default=",".join(MODELS))
    parser.add_argument("--limit-boxes", type=int, default=0, help="testing: only this many box theorems")
    args = parser.parse_args()
    models = load_models()
    for name in args.models.split(","):
        tag = MODELS[name]
        model = models[name]
        manifest = json.loads((ROOT/f"data/d_corners/{tag}.json").read_text())["certificates"]
        boxes = model["boxes"]
        compare = [b for b, box in enumerate(boxes) if "prune" not in box]
        if args.limit_boxes:
            compare = compare[:args.limit_boxes]
        box_modules = []
        for start in range(0, len(compare), args.group):
            chunk = compare[start:start+args.group]
            module = f"SurrogateDBox_{tag}_{start//args.group:04d}"
            needed = set()
            body = []
            for b in chunk:
                box = boxes[b]
                lo, hi = corners(box["box"])
                if "vertex_rows" in box:
                    keys = [f"{i:05d}" for i in box["vertex_rows"]]
                else:
                    keys = [f"F{b:05d}c{v}" for v in range(8)]
                for v, key in enumerate(keys):
                    cert = manifest[key]
                    needed.add(cert["module"])
                    expect = [hi[i] if (v >> (2-i)) & 1 else lo[i] for i in range(3)]
                    assert [Q(x) for x in cert["point"]] == expect, (name, b, v)
                floors = [q(manifest[key]["floor"]) for key in keys]
                body.append(
                    f"theorem box{b:05d} : ∀ x,(DropCover.box {vec(lo)} {vec(hi)}).Contains x → "
                    f"Excluded .{tag} x :=\n"
                    f"  excluded_of_margin .{tag} _ _ ({BOX_THEOREM} .{tag} {vec(lo)} {vec(hi)}\n    "
                    + " ".join(f"raw{k}" for k in keys) + "\n    "
                    + " ".join(f"p{k}" for k in keys) + "\n    "
                    + " ".join(floors) + "\n    (by decide +kernel)\n    "
                    + " ".join(f"margin{k}" for k in keys) + ")\n")
            text = (f"/- Table D {name}: comparison boxes {chunk[0]}..{chunk[-1]}.\n"
                    "Generated by generate_d_cover.py; every check is done by Lean's kernel.\n"
                    "Mathematics: Howe--Huffman--Kohlmeyer--Kruer, Hexagon 2611.00583v1. -/\n"
                    f"import {BOX_IMPORT}\nimport Erdos513.DropCover\n"
                    + "".join(f"import Erdos513.Certificates.{m}\n" for m in sorted(needed))
                    + f"\nnamespace Erdos513.Certificates.SurrogateDBox.{tag}\n"
                    "open SurrogateDModels DropParameters DropCover Certificates.RationalBoxCover\n"
                    f"open Certificates.SurrogateDNat.{tag}\n"
                    "set_option maxHeartbeats 0\nset_option maxRecDepth 400000\n\n"
                    + "\n".join(body)
                    + f"\nend Erdos513.Certificates.SurrogateDBox.{tag}\n")
            (OUT/(module+".lean")).write_text(text)
            box_modules.append(module)
        # cover tree over all boxes of the model
        items = [(b,)+corners(box["box"]) for b, box in enumerate(boxes)]
        tree = build_tree(items)
        lines = []
        counter = [0]

        def emit(node):
            if node[0] == "leaf":
                _, b, lo, hi = node
                if "prune" in boxes[b]:
                    ident = f"leaf{b:05d}"
                    lines.append(
                        f"theorem {ident} : ∀ x,(DropCover.box {vec(lo)} {vec(hi)}).Contains x → "
                        f"Excluded .{tag} x :=\n  excluded_of_prune .{tag} {vec(lo)} {vec(hi)} "
                        f"DropPrune.Box.prune_{tag}_{b:05d}\n")
                    return ident, lo, hi
                return f"SurrogateDBox.{tag}.box{b:05d}", lo, hi
            _, axis, cut, left, right, lo, hi = node
            lname, llo, lhi = emit(left)
            rname, rlo, rhi = emit(right)
            counter[0] += 1
            ident = f"node{counter[0]:05d}"
            lines.append(
                f"theorem {ident} : ∀ x,(DropCover.box {vec(lo)} {vec(hi)}).Contains x → "
                f"Excluded .{tag} x :=\n  excluded_split .{tag} _ (DropCover.box {vec(llo)} {vec(lhi)}) "
                f"(DropCover.box {vec(rlo)} {vec(rhi)}) {axis} {q(cut)}\n"
                f"    (by decide +kernel) (by decide +kernel) {lname} {rname}\n")
            return ident, lo, hi

        root, rlo, rhi = emit(tree)
        assert rlo == [0, 0, 0] and rhi == [1, 1, 1], (rlo, rhi)
        text = (f"/- Table D {name}: prune boxes and the recursive cover of the unit cube.\n"
                "Generated by generate_d_cover.py; every check is done by Lean's kernel.\n"
                "Mathematics: Howe--Huffman--Kohlmeyer--Kruer, Hexagon 2611.00583v1. -/\n"
                "import Erdos513.DropCover\nimport Erdos513.DropPruneBoxes\n"
                + "".join(f"import Erdos513.Certificates.{m}\n" for m in box_modules)
                + f"\nnamespace Erdos513.Certificates.SurrogateDCover.{tag}\n"
                "open SurrogateDModels DropParameters DropCover Certificates.RationalBoxCover\n"
                "set_option maxHeartbeats 0\nset_option maxRecDepth 400000\n\n"
                + "\n".join(lines)
                + f"\n/-- Every point of the closed unit cube is excluded for this model. -/\n"
                f"theorem cover : ∀ x,unitBox.Contains x → Excluded .{tag} x :=\n"
                f"  excluded_unit .{tag} {root}\n"
                f"\nend Erdos513.Certificates.SurrogateDCover.{tag}\n")
        (OUT/f"SurrogateDCover_{tag}.lean").write_text(text)
        logging.info("%s: %d comparison boxes in %d modules, %d prune boxes, %d split nodes",
                     name, len(compare), len(box_modules),
                     sum(1 for b in boxes if "prune" in b), counter[0])
    final = '''/- The Section 10 exclusion: two equal gaps are not followed by a smaller one.
Assembled from the three kernel-checked Table D covers.
Howe--Huffman--Kohlmeyer--Kruer, Hexagon 2611.00583v1, Theorem `thm:drop`.
Prepared with AI assistance. -/
import Erdos513.Certificates.SurrogateDCover_order2
import Erdos513.Certificates.SurrogateDCover_orders3to5
import Erdos513.Certificates.SurrogateDCover_order6up

namespace Erdos513

theorem dropExclusion : DropExclusion :=
  DropCover.dropExclusion_of_covers Certificates.SurrogateDCover.order2.cover
    Certificates.SurrogateDCover.orders3to5.cover Certificates.SurrogateDCover.order6up.cover

end Erdos513
'''
    (LEAN/"DropExclusionProof.lean").write_text(final)
    logging.info("DONE")


if __name__ == "__main__":
    main()
