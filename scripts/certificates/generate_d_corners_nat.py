#!/usr/bin/env python3
"""Propose Table D corner certificates in the production NatData format.

Sample totals are checked in Lean by Kronecker-packed natural-number products
(`Certificates.SurrogateDCornerNat.NatData`). Lean is the exclusive acceptance
gate: every number written here is rechecked by `decide +kernel`.
Original mathematics and raw rows: Howe, Huffman, Kohlmeyer and Kruer,
Hexagon 2611.00583v1. Stdlib only; run with python3 -u.

  generate_d_corners_nat.py --model Order-6-and-higher --ids 9
  generate_d_corners_nat.py --model Order-2 --all --group 8 --manifest data/d_corners/order2.json
"""
from fractions import Fraction as Q
from pathlib import Path
import argparse
import json
import logging
import re
import sys

sys.path.insert(0, str(Path(__file__).resolve().parent))
import generate_d_corners_fast as base  # noqa: E402
from generate_d_corners_fast import PARAMS, propose, qstr, vec, lst, gi  # noqa: E402


def sqrt_fast(n):
    """Exact mirror of `SurrogateNatBounds.sqrtFast` (nine unrolled Newton steps)."""
    k = 0
    for step in (128, 64, 32, 16, 8, 4, 2, 1):
        if (1 << (2*(k+step))) <= n:
            k += step
    x = 1 << (k+1)
    for _ in range(9):
        x = (x+(n//x if x else 0))//2
    if n <= x*x:
        return x
    if n <= (x+1)*(x+1):
        return x+1
    return n


base.root = sqrt_fast

sys.stdout.reconfigure(line_buffering=True, write_through=True)
sys.stderr.reconfigure(line_buffering=True, write_through=True)
ROOT = Path(__file__).resolve().parents[2]
OUT = ROOT / "lean/Erdos513/Certificates"
B = 128


def pack(component):
    digits = []
    for re_, im_ in component:
        digits += [max(re_, 0), max(-re_, 0), max(im_, 0), max(-im_, 0)]
    assert all(d <= 2**64 for d in digits), "coefficient digit exceeds 2^64"
    return sum(d << (B*k) for k, d in enumerate(digits))


def vertex_text(tag, key, point, data):
    raw, rounded, ph, shifts, moments, totals, uppers, _margin, floor = data
    raw_expr = vec([vec([vec([gi(z) for z in comp]) for comp in knot]) for knot in raw])
    coeff_expr = vec([vec([lst([gi(z) for z in comp]) for comp in knot]) for knot in rounded])
    for knot in rounded:
        for comp in knot:
            pack(comp)  # asserts the digit bound checked by digits_ok
    return f'''
def rawTensor{key} : Fin 3 → Fin 2 → Fin 19 → IntervalKernel.GI := {raw_expr}
def raw{key} : Raw := fun k v => rawTensor{key} k v.1 v.2
def p{key} : Fin 3 → ℚ := {vec([qstr(Q(x)) for x in point])}
def certificate{key} : NatData .{tag} raw{key} p{key} where
  coeffs := {coeff_expr}
  ph := ({qstr(ph[0])},{qstr(ph[1])})
  shifts := {vec([vec([str(x) for x in s]) for s in shifts])}
  moments := {vec([qstr(x) for x in moments])}
  totals := {vec([str(x) for x in totals])}
  uppers := {vec([qstr(x) for x in uppers])}
  coeffs_ok := by decide +kernel
  digits_ok := by decide +kernel
  phase_degree := by decide +kernel
  phase_exact := by decide +kernel
  phase_error := by decide +kernel
  moment_checks := by decide +kernel
  sum_checks := by decide +kernel
  upper_checks := by decide +kernel

theorem literal{key} : {qstr(floor)}≤certificate{key}.lower := by decide +kernel
theorem margin{key} : ({qstr(floor)}:ℝ)≤margin .{tag} raw{key} (fun i => (p{key} i:ℝ)) :=
  ((Rat.cast_le (K:=ℝ)).mpr literal{key}).trans certificate{key}.margin_lower
'''


def load_models():
    models = {}
    for path in sorted((ROOT/"references/original/source/anc").glob("D-equal-gaps-[0-9][0-9].json")):
        for name, m in json.loads(path.read_text()).items():
            if name in models:
                models[name]["rows"].extend(m["rows"])
            else:
                models[name] = m
    return models


def load_roots():
    src = (OUT/"SurrogateRoots512Data.lean").read_text()
    roots = [tuple(map(int, x)) for x in re.findall(r"\.leaf \(⟨(-?\d+),(-?\d+)⟩\)", src)]
    assert len(roots) == 512
    return roots


def box_corners(box):
    lo = [Q(box[0]), Q(box[2]), Q(box[4])]
    hi = [Q(box[1]), Q(box[3]), Q(box[5])]
    return [[hi[i] if (v >> (2-i)) & 1 else lo[i] for i in range(3)] for v in range(8)]


def main():
    logging.basicConfig(level=logging.INFO, format="%(asctime)s %(levelname)s %(message)s")
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--model", choices=list(PARAMS), default="Order-6-and-higher")
    parser.add_argument("--ids", default="", help="comma-separated vertex row ids")
    parser.add_argument("--limit", type=int, default=1)
    parser.add_argument("--all", action="store_true", help="all vertex rows and fixed-row corners")
    parser.add_argument("--group", type=int, default=1, help="certificates per Lean module")
    parser.add_argument("--manifest", type=Path, default=None)
    parser.add_argument("--prefix", default="SurrogateDNat")
    args = parser.parse_args()
    models = load_models()
    roots = load_roots()
    name = args.model
    model = models[name]
    tag = PARAMS[name][2]
    by_id = {r["id"]: r for r in model["rows"]}
    vertex_ids = sorted({i for box in model["boxes"] for i in box.get("vertex_rows", [])})
    # A job is (key, row, point): vertex rows at their own point, fixed rows at box corners.
    jobs = []
    if args.ids:
        for i in [int(x) for x in args.ids.split(",")]:
            jobs.append((f"{i:05d}", by_id[i], by_id[i]["point"]))
    else:
        chosen = vertex_ids if args.all else vertex_ids[:args.limit]
        for i in chosen:
            jobs.append((f"{i:05d}", by_id[i], by_id[i]["point"]))
        if args.all:
            for b, box in enumerate(model["boxes"]):
                if "row" in box:
                    for v, corner in enumerate(box_corners(box["box"])):
                        jobs.append((f"F{b:05d}c{v}", by_id[box["row"]], [str(x) for x in corner]))
    logging.info("Proposing %d corner certificates in %s", len(jobs), name)
    manifest = {}
    modules = []
    for start in range(0, len(jobs), args.group):
        chunk = jobs[start:start+args.group]
        module = f"{args.prefix}_{tag}_{start//args.group:05d}"
        body = []
        for key, row, point in chunk:
            data = propose(name, dict(row, point=point), roots)
            body.append(vertex_text(tag, key, point, data))
            manifest[key] = {"module": module, "floor": str(data[-1]),
                             "row": row["id"], "point": [str(Q(x)) for x in point]}
        text = f'''/- Original Table D {name}; proposed exact corner witnesses {chunk[0][0]}..{chunk[-1][0]}.
Mathematics and raw weights: Howe--Huffman--Kohlmeyer--Kruer, 2611.00583v1.
Generated by generate_d_corners_nat.py; every acceptance is checked by Lean. -/
import Erdos513.Certificates.SurrogateDCornerNat

namespace Erdos513.Certificates.{args.prefix}.{tag}
open SurrogateDModels SurrogateDCornerNat SurrogateIntegerQuadrature
set_option maxHeartbeats 0
set_option maxRecDepth 400000
set_option Elab.async false
''' + "".join(body) + f'''
end Erdos513.Certificates.{args.prefix}.{tag}
'''
        (OUT/(module+".lean")).write_text(text)
        modules.append(module)
    if args.manifest:
        args.manifest.parent.mkdir(parents=True, exist_ok=True)
        args.manifest.write_text(json.dumps({"model": name, "tag": tag, "prefix": args.prefix,
                                             "modules": modules, "certificates": manifest}, indent=1))
        logging.info("manifest %s", args.manifest)
    logging.info("DONE: %d modules, %d certificates proposed; Lean must still check them",
                 len(modules), len(jobs))


if __name__ == "__main__":
    main()
