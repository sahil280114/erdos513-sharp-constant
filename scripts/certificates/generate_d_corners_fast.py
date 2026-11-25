#!/usr/bin/env python3
"""Propose Table D corner certificates in the list-based FastData format.

Lean is the exclusive acceptance gate: every number written here is rechecked
by `decide +kernel` against `Certificates.SurrogateDCornerFast.FastData`.
Original mathematics and raw rows: Howe, Huffman, Kohlmeyer and Kruer,
Hexagon 2611.00583v1. Original raw weights remain at scale 2^30.

Usage examples (stdlib only, run with python3 -u):
  generate_d_corners_fast.py --model Order-6-and-higher --ids 9
  generate_d_corners_fast.py --model Order-2 --all --group 4 --manifest data/d_corners/order2.json
"""
from fractions import Fraction as Q
from functools import lru_cache
from math import factorial, isqrt
from pathlib import Path
import argparse
import json
import logging
import re
import sys

sys.stdout.reconfigure(line_buffering=True, write_through=True)
sys.stderr.reconfigure(line_buffering=True, write_through=True)
logging.basicConfig(level=logging.DEBUG, format="%(asctime)s %(levelname)s %(message)s")
ROOT = Path(__file__).resolve().parents[2]
OUT = ROOT / "lean/Erdos513/Certificates"
SCALE = 2**40
RAW_SCALE = 2**30
ERROR = Q(1, 2**37)
CAP = Q(85459, 50000)
PI = Q(314159265358979323846, 100000000000000000000)
PARAMS = {"Order-2": (2, 1, "order2"), "Orders-3-to-5": (5, 4, "orders3to5"),
          "Order-6-and-higher": (1, 1, "order6up")}


def root(n):
    k = isqrt(n)
    return k + (k*k < n)


def qstr(q):
    q = Q(q)
    return f"({q.numerator}:ℚ)" if q.denominator == 1 else f"({q.numerator}/{q.denominator}:ℚ)"


def vec(xs):
    return "![" + ",".join(xs) + "]"


def lst(xs):
    return "[" + ",".join(xs) + "]"


def gi(z):
    return f"⟨{z[0]},{z[1]}⟩"


def mul(z, w):
    return z[0]*w[0]-z[1]*w[1], z[0]*w[1]+z[1]*w[0]


@lru_cache(None)
def phase(t):
    x = PI*t
    re_part = sum((-1)**(j//2)*x**j/factorial(j) for j in range(0, 48, 2))
    im_part = sum((-1)**((j-1)//2)*x**j/factorial(j) for j in range(1, 48, 2))
    return Q(re_part*SCALE//1, SCALE), Q(im_part*SCALE//1, SCALE)


def exponents(h, j):
    if j <= 0:
        return 0, [(0, 0), (-j, 0), (-j, h-j)]
    if j <= h:
        return 1, [(j, 0), (0, 0), (0, h-j)]
    return 2, [(j, j-h), (0, j-h), (0, 0)]


def sample_bound(name, z):
    energies = [a*a+b*b for a, b in z]
    s = sum(energies)
    r = root(s)
    if name == "Order-2" or not s:
        return r
    p = energies[0]*energies[1]
    if name == "Orders-3-to-5":
        f, l = 10*s*s, 2*p
    else:
        f, l = 64*s**4, 16*p*s*s+15*p*p
    b = (r*(f-l)+f-1)//f
    assert 0 < f and 0 <= l <= f and 0 <= b and s <= r*r and r*(f-l) <= f*b
    return b


def propose(name, row, roots):
    h, r, _ = PARAMS[name]
    a, b, t = map(Q, row["point"])
    ph = phase(t)
    flat = list(map(int, row["weights"]))
    raw = [[[(flat[2*((k*2+i)*19+n)], flat[2*((k*2+i)*19+n)+1])
             for n in range(19)] for i in range(2)] for k in range(3)]
    rounded = [[[None for _ in range(19)] for _ in range(2)] for _ in range(3)]
    errors = [Q(0)]*3
    numerator = Q(0)
    for i in range(2):
        for ni in range(19):
            n = ni-9
            j = h*(n-1)+(r-h if i else 0)
            pivot, powers = exponents(h, j)
            factors = [a**p*b**q for p, q in powers]
            known = (i == 0 and n in (0, 1, 2)) or (i == 1 and n == 3)
            phased = i == 0 and n == 2
            if known:
                numerator += sum(Q(raw[k][i][ni][0], RAW_SCALE)*factors[k] for k in range(3))
            for k in range(3):
                z = tuple(Q(x, RAW_SCALE) for x in raw[k][i][ni])
                if known:
                    if phased:
                        z = mul(ph, z)
                        errors[k] += Q(sum(abs(x) for x in raw[k][i][ni]), RAW_SCALE)*ERROR
                elif k == pivot:
                    z = tuple(-sum(Q(raw[l][i][ni][s], RAW_SCALE)*factors[l]
                                   for l in range(3) if l != pivot) for s in range(2))
                # Explicit floor after the half-unit translation, including negatives.
                w = tuple(int((x*SCALE+Q(1, 2))//1) for x in z)
                rounded[k][i][ni] = w
                errors[k] += sum(abs(z[s]-Q(w[s], SCALE)) for s in range(2))
    shifts, moments, totals, uppers = [], [], [], []
    for k in range(3):
        energy = [[x*x+y*y for x, y in component] for component in rounded[k]]
        shift = [min(range(19), key=lambda s: sum(energy[i][n]*(n-s)**4 for n in range(19)))
                 for i in range(2)]
        moment = Q(root(sum(energy[i][n]*(n-shift[i])**4 for i in range(2) for n in range(19))), SCALE)
        total = 0
        for j in range(512):
            sample = []
            for i in range(2):
                zz = [mul(rounded[k][i][n], roots[n*j % 512]) for n in range(19)]
                sample.append((sum(z[0] for z in zz), sum(z[1] for z in zz)))
            total += sample_bound(name, sample)
        l1 = sum(abs(x)+abs(y) for component in rounded[k] for x, y in component)
        upper = Q(total, 512*SCALE*SCALE)+ERROR*Q(l1, SCALE)+(Q(44, 7)/512)**2*moment/12
        shifts.append(shift)
        moments.append(moment)
        totals.append(total)
        uppers.append(upper)
    margin = numerator-CAP*sum(u+e for u, e in zip(uppers, errors))
    assert margin > 0, (name, row["id"], margin)
    floor = Q((margin*10**12)//1, 10**12)
    return raw, rounded, ph, shifts, moments, totals, uppers, margin, floor


def vertex_text(tag, row, data):
    raw, rounded, ph, shifts, moments, totals, uppers, _margin, floor = data
    i = row["id"]
    raw_expr = vec([vec([vec([gi(z) for z in comp]) for comp in knot]) for knot in raw])
    coeff_expr = vec([vec([lst([gi(z) for z in comp]) for comp in knot]) for knot in rounded])
    return f'''
def rawTensor{i:05d} : Fin 3 → Fin 2 → Fin 19 → IntervalKernel.GI := {raw_expr}
def raw{i:05d} : Raw := fun k v => rawTensor{i:05d} k v.1 v.2
def p{i:05d} : Fin 3 → ℚ := {vec([qstr(Q(x)) for x in row['point']])}
def certificate{i:05d} : FastData .{tag} raw{i:05d} p{i:05d} where
  coeffs := {coeff_expr}
  ph := ({qstr(ph[0])},{qstr(ph[1])})
  shifts := {vec([vec([str(x) for x in s]) for s in shifts])}
  moments := {vec([qstr(x) for x in moments])}
  totals := {vec([str(x) for x in totals])}
  uppers := {vec([qstr(x) for x in uppers])}
  coeffs_ok := by decide +kernel
  phase_degree := by decide +kernel
  phase_exact := by decide +kernel
  phase_error := by decide +kernel
  moment_checks := by decide +kernel
  sum_checks := by decide +kernel
  upper_checks := by decide +kernel

theorem literal{i:05d} : {qstr(floor)}≤certificate{i:05d}.lower := by decide +kernel
theorem margin{i:05d} : ({qstr(floor)}:ℝ)≤margin .{tag} raw{i:05d} (fun i => (p{i:05d} i:ℝ)) :=
  ((Rat.cast_le (K:=ℝ)).mpr literal{i:05d}).trans certificate{i:05d}.margin_lower
'''


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--model", choices=list(PARAMS), default="Order-6-and-higher")
    parser.add_argument("--ids", default="", help="comma-separated row ids")
    parser.add_argument("--limit", type=int, default=1)
    parser.add_argument("--all", action="store_true", help="every row used by a box")
    parser.add_argument("--group", type=int, default=1, help="vertices per Lean module")
    parser.add_argument("--manifest", type=Path, default=None)
    parser.add_argument("--prefix", default="SurrogateDFast")
    args = parser.parse_args()
    models = {}
    for path in sorted((ROOT/"references/original/source/anc").glob("D-equal-gaps-[0-9][0-9].json")):
        for name, m in json.loads(path.read_text()).items():
            if name in models:
                models[name]["rows"].extend(m["rows"])
            else:
                models[name] = m
    src = (OUT/"SurrogateRoots512Data.lean").read_text()
    roots = [tuple(map(int, x)) for x in re.findall(r"\.leaf \(⟨(-?\d+),(-?\d+)⟩\)", src)]
    assert len(roots) == 512
    name = args.model
    model = models[name]
    tag = PARAMS[name][2]
    by_id = {r["id"]: r for r in model["rows"]}
    needed = sorted({i for box in model["boxes"] for i in box.get("vertex_rows", [])} |
                    {box["row"] for box in model["boxes"] if "row" in box})
    if args.ids:
        ids = [int(x) for x in args.ids.split(",")]
    elif args.all:
        ids = needed
    else:
        ids = needed[:args.limit]
    logging.info("Proposing %d of %d used rows in %s", len(ids), len(needed), name)
    manifest = {}
    modules = []
    for start in range(0, len(ids), args.group):
        chunk = ids[start:start+args.group]
        module = f"{args.prefix}_{tag}_{chunk[0]:05d}"
        body = []
        for i in chunk:
            row = by_id[i]
            if "point" not in row:
                raise SystemExit(f"row {i} has no vertex point; fixed rows need corner points")
            data = propose(name, row, roots)
            body.append(vertex_text(tag, row, data))
            manifest[str(i)] = {"module": module, "floor": str(data[-1]),
                                "point": [str(Q(x)) for x in row["point"]],
                                "vertexFloor": row.get("vertexFloor")}
            logging.debug("row %d floor=%s (source vertex floor %s/1e9)", i, data[-1],
                          row.get("vertexFloor"))
        text = f'''/- Original Table D {name} rows {chunk[0]}..{chunk[-1]}; proposed exact corner witnesses.
Mathematics and raw weights: Howe--Huffman--Kohlmeyer--Kruer, 2611.00583v1.
Generated by generate_d_corners_fast.py; every acceptance is checked by Lean. -/
import Erdos513.Certificates.SurrogateDCornerFast

namespace Erdos513.Certificates.{args.prefix}.{tag}
open SurrogateDModels SurrogateDCornerFast SurrogateIntegerQuadrature
set_option maxHeartbeats 0
set_option maxRecDepth 400000
set_option Elab.async false
''' + "".join(body) + f'''
end Erdos513.Certificates.{args.prefix}.{tag}
'''
        (OUT/(module+".lean")).write_text(text)
        modules.append(module)
        logging.info("wrote %s (%d vertices)", module, len(chunk))
    if args.manifest:
        args.manifest.parent.mkdir(parents=True, exist_ok=True)
        args.manifest.write_text(json.dumps({"model": name, "tag": tag, "modules": modules,
                                             "rows": manifest}, indent=1))
        logging.info("manifest %s", args.manifest)
    logging.info("DONE: %d modules proposed; their Lean build is still required", len(modules))


if __name__ == "__main__":
    main()
