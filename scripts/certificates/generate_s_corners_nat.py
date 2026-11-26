#!/usr/bin/env python3
"""Propose Table S corner certificates in the production NatData format.

For every comparison box (a box with a `row`) of the eight integer-exponent
Table S models this writes one certificate per distinct (row, corner point):
`Certificates.SurrogateSNatCorner.{Three,Two}.NatData`, 512 grid, 19 modes,
cap 171/100, sample totals checked in Lean by Kronecker-packed natural-number
products. Lean is the exclusive acceptance gate: every number written here is
rechecked by `decide +kernel`. Conventions (coordinates, weight indices) are
those of `SurrogateSModels.lean` / `notes/push_20261125/smodels.md`.
Every raw row used by a comparison box is defined once per model, as
`row<id>` in `Certificates/SurrogateSNatRows_<tag>.lean`, so that all corner
certificates of one box state their margin for the same `Raw` constant.
Original mathematics and raw rows: Howe, Huffman, Kohlmeyer and Kruer,
Hexagon 2611.00583v1. Stdlib only; run with python3 -u.

  generate_s_corners_nat.py --model Euclidean --limit 2          # smoke module
  generate_s_corners_nat.py --model Coincident-2 --all           # modules + manifest + import list
"""
from fractions import Fraction as Q
from math import isqrt
from pathlib import Path
import argparse
import json
import logging
import sys

sys.path.insert(0, str(Path(__file__).resolve().parent))
from generate_d_corners_fast import qstr, vec, lst, gi, mul, phase, exponents  # noqa: E402
from generate_d_corners_nat import sqrt_fast, pack, load_roots  # noqa: E402

sys.stdout.reconfigure(line_buffering=True, write_through=True)
sys.stderr.reconfigure(line_buffering=True, write_through=True)
ROOT = Path(__file__).resolve().parents[2]
OUT = ROOT / "lean/Erdos513/Certificates"
SOURCE = ROOT / "references/original/source/anc/S-peaks.json"
SCALE = 2**40
RAW_SCALE = 2**30
ERROR = Q(1, 2**37)
CAP = Q(171, 100)
PREFIX = "SurrogateSNat"

# JSON model -> Lean tag, component count, (h, r, s1), class carried by each
# Lean coordinate (three-component models), and the natural-number sample bound.
MODELS = {
    "Euclidean": dict(tag="euclidean", comps=3, h=9, r=8, s1=8, cls=(0, 1, 2), bound="root"),
    "AP-middle-F": dict(tag="apMiddleF", comps=3, h=1, r=1, s1=1, cls=(0, 1, 2), bound="ap"),
    "AP-middle-H": dict(tag="apMiddleH", comps=3, h=1, r=1, s1=1, cls=(1, 0, 2), bound="ap"),
    "All-pairs": dict(tag="allPairs", comps=3, h=1, r=1, s1=1, cls=(0, 1, 2), bound="complete"),
    "Two-edges-F": dict(tag="twoEdgesF", comps=3, h=1, r=1, s1=1, cls=(0, 1, 2), bound="star"),
    "Two-edges-G": dict(tag="twoEdgesG", comps=3, h=3, r=2, s1=3, cls=(2, 1, 0), bound="star"),
    "Coincident-2": dict(tag="order2", comps=2, h=2, r=1, bound="root"),
    "Coincident-3": dict(tag="order3", comps=2, h=3, r=1, bound="graph2"),
}
# Distinct (row, corner) pairs found by the independent audit.
EXPECTED = {"Euclidean": 316, "AP-middle-F": 232, "AP-middle-H": 228, "All-pairs": 141,
            "Two-edges-F": 141, "Two-edges-G": 247, "Coincident-2": 2232, "Coincident-3": 2078}


def corrected(num, den, s, g):
    """Mirror of `SurrogateSNatBounds.correctedNat` and `SurrogateNatBounds.graphNat`."""
    r = sqrt_fast(s)
    f = 2*den*s*s
    l = num*g
    if den <= 0 or f <= 0 or l > f or s > r*r:
        return r
    bq = (r*(f-l)+f-1)//f
    return bq if r*(f-l) <= f*bq else r


def nat_bound(kind, e):
    """Mirror of `SurrogateSNatBounds.{Three,Two}.natBound` on component energies."""
    if kind == "root":      # rootNat3 / rootNat
        return sqrt_fast(sum(e))
    if kind == "graph2":    # SurrogateNatBounds.graphNat 1 5
        return corrected(1, 5, e[0]+e[1], 2*(e[0]*e[1]))
    if kind == "complete":  # completeNat3 21 125
        return corrected(21, 125, sum(e), 2*(e[0]*e[1]+e[0]*e[2]+e[1]*e[2]))
    if kind == "star":      # starNat 1 5, centre coordinate 0
        return corrected(1, 5, sum(e), 2*(e[0]*(e[1]+e[2])))
    assert kind == "ap"     # apNat, middle coordinate 0
    s = sum(e)
    p = e[1]*e[2]
    r = sqrt_fast(s)
    u = sqrt_fast(p)
    f = 16*s*s
    l = 4*p+e[0]*max(e[1]+e[2]-2*u, 0)
    if f <= 0 or l > f or s > r*r or p > u*u:
        return r
    bq = (r*(f-l)+f-1)//f
    return bq if r*(f-l) <= f*bq else r


def column(cfg, i, ni):
    """(scaled frequency, known, phased) of Lean column (coordinate i, index ni)."""
    n = ni-9
    h = cfg["h"]
    if cfg["comps"] == 3:
        c = cfg["cls"][i]
        offset = 0 if c == 0 else (-cfg["r"] if c == 1 else h+cfg["s1"])
        return h*n+offset, (c == 0 and ni in (9, 10)) or (c != 0 and ni == 9), False
    known = (i == 0 and ni in (9, 10)) or (i == 1 and ni in (9, 11))
    return h*n+(0 if i == 0 else -cfg["r"]), known, (i == 1 and ni == 11)


def raw_tensor(cfg, degree, row):
    """Lean raw tensor raw[k][coordinate][index] of Gaussian integers at scale 2^30."""
    flat = list(map(int, row["weights"]))
    comps = cfg["comps"]
    width = 2*degree+1
    raw = [[[(0, 0)]*19 for _ in range(comps)] for _ in range(3)]
    if comps == 3:
        assert len(flat) == 9*width, (len(flat), width)
        for k in range(3):
            for i in range(3):
                c = cfg["cls"][i]
                for n in range(-degree, degree+1):
                    raw[k][i][n+9] = (flat[(k*3+c)*width+(n+degree)], 0)
    else:
        assert len(flat) == 12*width, (len(flat), width)
        for k in range(3):
            for c in range(2):
                for n in range(-degree, degree+1):
                    idx = ((k*2+c)*width+(n+degree))*2
                    raw[k][c][n+9] = (flat[idx], flat[idx+1])
    return raw


def propose(cfg, raw, point, roots):
    comps, h = cfg["comps"], cfg["h"]
    a, b, t = map(Q, point)
    ph = phase(t)
    rounded = [[[(0, 0)]*19 for _ in range(comps)] for _ in range(3)]
    errors = [Q(0)]*3
    numerator = Q(0)
    for i in range(comps):
        for ni in range(19):
            if not any(x for k in range(3) for x in raw[k][i][ni]):
                continue  # a zero column transports to zero exactly
            mode, known, phased = column(cfg, i, ni)
            pivot, powers = exponents(h, mode)
            factors = [a**p*b**q for p, q in powers]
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
                 for i in range(comps)]
        fourth = sum(energy[i][n]*(n-shift[i])**4 for i in range(comps) for n in range(19))
        moment = Q(isqrt(fourth)+(isqrt(fourth)**2 < fourth), SCALE)
        live = [[(n, z) for n, z in enumerate(component) if z != (0, 0)]
                for component in rounded[k]]
        total = 0
        for j in range(512):
            sample = []
            for component in live:
                re_ = im_ = 0
                for n, (x, y) in component:
                    u, v = roots[n*j % 512]
                    re_ += x*u-y*v
                    im_ += x*v+y*u
                sample.append(re_*re_+im_*im_)
            total += nat_bound(cfg["bound"], sample)
        l1 = sum(abs(x)+abs(y) for component in rounded[k] for x, y in component)
        upper = Q(total, 512*SCALE*SCALE)+ERROR*Q(l1, SCALE)+(Q(44, 7)/512)**2*moment/12
        shifts.append(shift)
        moments.append(moment)
        totals.append(total)
        uppers.append(upper)
    margin = numerator-CAP*sum(u+e for u, e in zip(uppers, errors))
    floor = Q((margin*10**12)//1, 10**12)
    return rounded, ph, shifts, moments, totals, uppers, margin, floor


def rows_text(cfg, name, model, used):
    """The shared module of raw rows: `row<id> : Raw` for every row used by a box."""
    comps, tag = cfg["comps"], cfg["tag"]
    shape = "Three" if comps == 3 else "Two"
    by_id = {r["id"]: r for r in model["rows"]}
    body = []
    for i in used:
        raw = raw_tensor(cfg, model["degree"], by_id[i])
        raw_expr = vec([vec([vec([gi(z) for z in comp]) for comp in knot]) for knot in raw])
        body.append(f"def rowTensor{i:05d} : Fin 3 → Fin {comps} → Fin 19 → IntervalKernel.GI := "
                    f"{raw_expr}\ndef row{i:05d} : Raw := fun k v => rowTensor{i:05d} k v.1 v.2\n")
    return f'''/- Original Table S {name}: the {len(used)} raw rows used by comparison boxes, as
Gaussian integers at scale 2^30 in the coordinates of `SurrogateSModels.{shape}`.
Mathematics and raw weights: Howe--Huffman--Kohlmeyer--Kruer, 2611.00583v1.
Generated by generate_s_corners_nat.py. -/
import Erdos513.SurrogateSModels

namespace Erdos513.Certificates.{PREFIX}.{tag}
open SurrogateSModels.{shape}
set_option maxRecDepth 400000
set_option Elab.async false

''' + "".join(body) + f'''
end Erdos513.Certificates.{PREFIX}.{tag}
'''


def certificate_text(cfg, key, row_id, point, data):
    rounded, ph, shifts, moments, totals, uppers, _margin, floor = data
    tag = cfg["tag"]
    coeff_expr = vec([vec([lst([gi(z) for z in comp]) for comp in knot]) for knot in rounded])
    for knot in rounded:
        for comp in knot:
            pack(comp)  # asserts the digit bound checked by digits_ok
    return f'''
def p{key} : Fin 3 → ℚ := {vec([qstr(Q(x)) for x in point])}
def certificate{key} : NatData .{tag} row{row_id:05d} p{key} where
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
theorem margin{key} : ({qstr(floor)}:ℝ)≤margin .{tag} row{row_id:05d} (fun i => (p{key} i:ℝ)) :=
  ((Rat.cast_le (K:=ℝ)).mpr literal{key}).trans certificate{key}.margin_lower
'''


def box_corners(box):
    """Corner v takes the upper endpoint of coordinate i when bit (dim-1-i) of v is set;
    the result always has three coordinates (a, b, t), with t = 0 for two-parameter boxes."""
    dim = len(box)//2
    lo = [Q(box[2*i]) for i in range(dim)]
    hi = [Q(box[2*i+1]) for i in range(dim)]
    return [[hi[i] if (v >> (dim-1-i)) & 1 else lo[i] for i in range(dim)]+[Q(0)]*(3-dim)
            for v in range(2**dim)]


def collect_jobs(model):
    """Distinct (row, point) jobs in first-use order, and the corner keys of every box."""
    by_id = {r["id"]: r for r in model["rows"]}
    keys, per_row, jobs, boxes = {}, {}, [], {}
    for b, box in enumerate(model["boxes"]):
        if "row" not in box:
            continue
        row = box["row"]
        corner_keys = []
        for corner in box_corners(box["box"]):
            ident = (row, tuple(corner))
            if ident not in keys:
                index = per_row.get(row, 0)
                per_row[row] = index+1
                keys[ident] = f"R{row:05d}c{index:03d}"
                jobs.append((keys[ident], by_id[row], corner))
            corner_keys.append(keys[ident])
        boxes[str(b)] = corner_keys
    return jobs, boxes


def main():
    logging.getLogger().setLevel(logging.INFO)
    parser = argparse.ArgumentParser(description=__doc__,
                                     formatter_class=argparse.RawDescriptionHelpFormatter)
    parser.add_argument("--model", choices=list(MODELS), required=True)
    parser.add_argument("--all", action="store_true",
                        help="every distinct (row, corner); also writes manifest and import list")
    parser.add_argument("--limit", type=int, default=2, help="without --all: first N jobs only")
    parser.add_argument("--group", type=int, default=8, help="certificates per Lean module")
    args = parser.parse_args()
    name = args.model
    cfg = MODELS[name]
    tag, comps = cfg["tag"], cfg["comps"]
    shape = "Three" if comps == 3 else "Two"
    model = json.loads(SOURCE.read_text())[name]
    roots = load_roots()
    jobs, boxes = collect_jobs(model)
    assert len(jobs) == EXPECTED[name], (name, len(jobs), EXPECTED[name])
    used = sorted({row["id"] for _key, row, _point in jobs})
    rows_module = f"{PREFIX}Rows_{tag}"
    (OUT/(rows_module+".lean")).write_text(rows_text(cfg, name, model, used))
    if not args.all:
        jobs = jobs[:args.limit]
    logging.info("%s: proposing %d corner certificates (%d comparison boxes)", name, len(jobs),
                 len(boxes))
    manifest, modules, failures = {}, [], []
    worst = None
    for start in range(0, len(jobs), args.group):
        chunk = jobs[start:start+args.group]
        module = f"{PREFIX}_{tag}_{start//args.group:05d}"
        body = []
        for key, row, point in chunk:
            raw = raw_tensor(cfg, model["degree"], row)
            data = propose(cfg, raw, point, roots)
            margin, floor = data[-2], data[-1]
            if floor <= 0:
                failures.append((key, row["id"], [str(x) for x in point], float(margin)))
                logging.error("NOT CERTIFIABLE %s row %d point %s margin %.3e", key, row["id"],
                              [str(x) for x in point], float(margin))
                continue
            if worst is None or floor < worst[0]:
                worst = (floor, key)
            body.append(certificate_text(cfg, key, row["id"], point, data))
            manifest[key] = {"module": module, "floor": str(floor), "row": row["id"],
                             "point": [str(Q(x)) for x in point],
                             "raw": f"row{row['id']:05d}", "p": f"p{key}",
                             "theorem": f"margin{key}"}
        text = f'''/- Original Table S {name}; proposed exact corner witnesses {chunk[0][0]}..{chunk[-1][0]}.
Mathematics and raw weights: Howe--Huffman--Kohlmeyer--Kruer, 2611.00583v1.
Generated by generate_s_corners_nat.py; every acceptance is checked by Lean. -/
import Erdos513.Certificates.SurrogateSNatCorner
import Erdos513.Certificates.{rows_module}

namespace Erdos513.Certificates.{PREFIX}.{tag}
open SurrogateSModels.{shape} SurrogateSNatCorner.{shape} SurrogateIntegerQuadrature
set_option maxHeartbeats 0
set_option maxRecDepth 400000
set_option Elab.async false
''' + "".join(body) + f'''
end Erdos513.Certificates.{PREFIX}.{tag}
'''
        (OUT/(module+".lean")).write_text(text)
        modules.append(module)
        if (start//args.group) % 25 == 0:
            logging.info("%s: wrote %s (%d of %d certificates)", name, module,
                         min(start+args.group, len(jobs)), len(jobs))
    if args.all:
        listing = f"{PREFIX}All_{tag}"
        (OUT/(listing+".lean")).write_text(
            f"/- All Table S corner certificates of the {name} model.\n"
            "Generated list of imports; see scripts/certificates/generate_s_corners_nat.py. -/\n"
            + "".join(f"import Erdos513.Certificates.{m}\n" for m in modules))
        path = ROOT/"data/s_corners"/f"{tag}.json"
        path.parent.mkdir(parents=True, exist_ok=True)
        path.write_text(json.dumps({
            "model": name, "tag": tag, "prefix": PREFIX, "shape": shape,
            "namespace": f"Erdos513.Certificates.{PREFIX}.{tag}", "import_list": listing,
            "rows_module": rows_module, "rows": used,
            "modules": modules, "certificates": manifest, "boxes": boxes,
            "failures": [list(f) for f in failures]}, indent=1))
        logging.info("%s: manifest %s, import list %s", name, path, listing)
    logging.info("%s DONE: %d modules, %d certificates proposed, %d not certifiable, "
                 "smallest floor %s (%s); Lean must still check them", name, len(modules),
                 len(manifest), len(failures), worst[0] if worst else None,
                 worst[1] if worst else None)
    if failures:
        raise SystemExit(1)


if __name__ == "__main__":
    main()
