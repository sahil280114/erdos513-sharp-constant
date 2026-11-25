#!/usr/bin/env python3
"""Propose exact interval K witnesses; only Lean checks establish validity."""
from fractions import Fraction as Q
from itertools import product
from pathlib import Path
import argparse
import importlib.util
import json
import logging
import os
import sys

ROOT = Path(__file__).resolve().parents[2]
spec = importlib.util.spec_from_file_location(
    'a9plus', Path(__file__).with_name('prototype_arithmetic_a9plus.py'))
p = importlib.util.module_from_spec(spec)
spec.loader.exec_module(p)
a, b = p.a, p.b
R, M, CAP = Q(77, 250), Q(57, 250), Q(85459, 50000)
TL, TH = Q(633, 1000), Q(87, 125)
TAIL = 2*R**15/(1-R**6)
EPS = Q(1, 10**9)
CORNERS = list(product((False, True), repeat=4))
CONFIG = R, M, TL, TH, 4
RAYS, INNER, DIRECTIONS = p.geometry(CONFIG)


def log_setup():
    sys.stdout.reconfigure(line_buffering=True, write_through=True)
    sys.stderr.reconfigure(line_buffering=True, write_through=True)
    os.environ['PYTHONUNBUFFERED'] = '1'
    logging.basicConfig(level=logging.DEBUG, stream=sys.stdout,
                        format='%(asctime)s %(levelname)s %(message)s')


def scaled(q, z):
    return a.smul(a.rational(q), z)


def csum(zs):
    z = a.CZ
    for w in zs:
        z = a.cadd(z, w)
    return z


def depth(g):
    return min(g-1, 2) if g <= 4 else min(g-5, 2)


def coefficients(mm, sigma):
    base = a.cadd(a.cadd(mm[0, 0], mm[0, 1]), csum(
        scaled(R**p.degree(depth(g)), mm[g, 0 if g <= 4 else 1])
        if g else a.CZ for g in range(9)))
    base = a.cadd(base, (a.rational(CAP*(sigma[4]+sigma[8])), a.rat(0)))
    x = csum(scaled(R**(p.degree(depth(g))+depth(g)), mm[g, 1])
             if 1 <= g <= 4 else a.CZ for g in range(9))
    y = csum(scaled(R**(p.degree(depth(g))+depth(g)), mm[g, 0])
             if 5 <= g <= 8 else a.CZ for g in range(9))
    sides = []
    for side in (False, True):
        terms = []
        for n in range(1, 8):
            j = n+1 if side else -n
            same = range(5, 9) if side else range(1, 5)
            opposite = range(1, 5) if side else range(5, 9)
            aa = csum(scaled(R**(p.degree(depth(g))+p.degree(n-1)-depth(g)*n), mm[g, j])
                      if g in same else a.CZ for g in range(9))
            bb = scaled(R**p.degree(n-1), mm[0, j])
            dd = csum(scaled(R**(p.degree(depth(g))+p.degree(n-1)+depth(g)*(n+1)), mm[g, j])
                      if g in opposite else a.CZ for g in range(9))
            ee = a.CZ
            if n == 2:
                ee = scaled(CAP*sigma[8 if side else 4], tuple(a.rational(v) for v in DIRECTIONS[2]))
                ee = tuple(a.neg(v) for v in ee)
            terms.append((aa, bb, dd, ee))
        sides.append(terms)
    return base, x, y, sides


def poly(coeff, n, x, y):
    aa, bb, dd, _ = coeff
    return a.cadd(aa, scaled(x**n, a.cadd(bb, scaled(y**(n+1), dd))))


def factor(coeff, n, x, y, t):
    phase = tuple(a.rational(v) for v in b.zpow(a.chiq(t), 2*n))
    return a.cadd(a.cmul(phase, poly(coeff, n, x, y)), coeff[3])


def bounds(coeff, box):
    roots = []
    error = Q(0)
    for side in (False, True):
        xb, yb, tb = (box[2], box[0], box[3]) if side else (box[0], box[2], box[1])
        sr = []
        for n, c in enumerate(coeff[3][side], 1):
            aa, bb, dd, _ = c
            mid = max(a.sqrt_witness(a.nsq(a.cadd(bb, scaled(y**(n+1), dd)))) for y in yb)
            far = a.sqrt_witness(a.nsq(dd))
            whole = max(a.sqrt_witness(a.nsq(poly(c, n, x, y))) for x, y in product(xb, yb))
            sr.append((mid, far, whole))
            ex = (xb[1]-xb[0])**2*n*(n-1)*xb[1]**max(n-2, 0)*Q(mid, a.S)/8
            ey = (yb[1]-yb[0])**2*n*(n+1)*xb[1]**n*yb[1]**(n-1)*Q(far, a.S)/8
            et = (tb[1]-tb[0])**2*(n*n*(4/(1+tb[0]**2))**2+3*n)*Q(whole, a.S)/8
            error += ex+ey+et
        roots.append(sr)
    return roots, error


def evaluate(coeff, box):
    dr, err = bounds(coeff, box)
    corner_roots, margins = [], []
    for bits in CORNERS:
        x, t, y, s = (interval[bit] for interval, bit in zip(box, bits))
        known = a.cadd(a.cadd(coeff[0], scaled(x, coeff[1])), scaled(y, coeff[2]))[0]
        roots = []
        for n in range(1, 8):
            for side, xx, yy, tt in ((False, x, y, t), (True, y, x, s)):
                z = factor(coeff[3][side][n-1], n, xx, yy, tt)
                if n == 1:
                    q = -z[0][0]
                elif n <= 6:
                    u = a.neg(z[0]), z[1]
                    q = max(p.p.support_corner(*RAYS[n], INNER[n], re, im)
                            for re in u[0] for im in u[1])
                else:
                    q = a.sqrt_witness(a.nsq(z))
                roots.append(q)
        low = a.sub(a.sub(known, (sum(roots), sum(roots))), a.rational(CAP+TAIL+err+EPS))[0]
        corner_roots.append(roots)
        margins.append(low)
    return dr, corner_roots, min(margins), err


def collect(tree):
    cursor = 0
    leaves = []

    def visit(box):
        nonlocal cursor
        entry = tree[cursor]
        cursor += 1
        if entry in range(4):
            lo, hi = box[entry]
            cut = (lo+hi)/2
            children = []
            for interval in ((lo, cut), (cut, hi)):
                child = list(box)
                child[entry] = interval
                children.append(visit(tuple(child)))
            return entry, cut, *children
        index = len(leaves)
        leaves.append((entry, box))
        return index

    result = visit(((M, R), (TL, TH), (M, R), (TL, TH)))
    assert cursor == len(tree)
    return result, leaves


def main():
    log_setup()
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('--limit', type=int, default=0)
    args = parser.parse_args()
    source = json.loads((ROOT/'references/original/source/anc/K-adjacent-pairs.json').read_text())
    _, leaves = collect(source['tree'])
    coeffs = {}
    minimum = None
    checked = 0
    for i, (entry, box) in enumerate(leaves):
        if entry < 4:
            continue
        ri = entry-4
        if ri not in coeffs:
            rows = source['weights'][ri]
            mm = {(g, n): b.moment(rows, g, n) for g in range(9) for n in range(-9, 10)}
            total = sum(r[1] for r in rows)
            sigma = [Q(sum(r[1] for r in rows if r[0] == g), total) for g in range(9)]
            coeffs[ri] = coefficients(mm, sigma)
            logging.debug('Prepared row %d (%d coefficients cached)', ri, len(coeffs))
        _, _, margin, error = evaluate(coeffs[ri], box)
        minimum = margin if minimum is None else min(minimum, margin)
        checked += 1
        logging.debug('Leaf %d: proposed margin=%s, interpolation=%s', i, float(Q(margin, a.S)), float(error))
        if margin < 0:
            raise RuntimeError(f'Leaf {i} failed witness proposal')
        if args.limit and checked >= args.limit:
            break
    logging.info('PROPOSED %d comparison leaves, %d row tables, minimum surplus=%s; Lean check required',
                 checked, len(coeffs), Q(minimum, a.S))


if __name__ == '__main__':
    main()
