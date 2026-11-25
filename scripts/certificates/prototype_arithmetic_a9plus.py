#!/usr/bin/env python3
"""Exact witness proposals for the shared A9--A11 checker; no proof claims."""
from fractions import Fraction as Q
from functools import lru_cache
from pathlib import Path
import argparse
import importlib.util
import json
import logging
import os
import sys

ROOT = Path(__file__).resolve().parents[2]
spec = importlib.util.spec_from_file_location(
    'a678', Path(__file__).with_name('prototype_arithmetic_a678.py'))
p = importlib.util.module_from_spec(spec)
spec.loader.exec_module(p)
a, b = p.a, p.b
CAP = Q(85459, 50000)


def degree(n):
    return n*(n+1)//2


def depth(g):
    return g if g <= 1 else (g+2)//2


def corrected(g):
    return g >= 3 and g % 2 == 1


def settings(stage, root):
    if stage == 'A9':
        return Q(31, 100), Q(19, 100), Q(31, 50), Q(18, 25), 3
    if stage == 'A10':
        return Q(31, 100), Q(43, 200), Q(79, 125), Q(7, 10), 4
    return Q(root[1]), Q(57, 250), Q(633, 1000), Q(87, 125), 4


@lru_cache(None)
def geometry(config):
    R, m, low, high, K = config
    rays, inner, directions = {}, {}, {}
    for n in range(2, K+6):
        D = degree(n-1)
        if any(b.cross(b.zpow(a.chiq(low), 2*j), b.zpow(a.chiq(high), 2*j)) <= 0
               for j in range(1, D+1)):
            break
        left, right = b.zpow(a.chiq(low), 2*D), b.zpow(a.chiq(high), 2*D)
        rays[n] = left, right
        inner[n] = (m/R)**D
        denominator = 1+b.dot(left, right)
        assert denominator > 0
        directions[n] = ((left[0]+right[0])/denominator, -(left[1]+right[1])/denominator)
    assert K in rays
    return rays, inner, directions


def evaluate(config, moments, masses, box):
    R, m, low, high, K = config
    N = K+5
    xl, xh, tl, th = box
    X = a.rational(xl)[0], a.rational(xh)[1]
    phase = a.phase_box(tl, th)
    rays, inner, directions = geometry(config)
    mean = a.CZ
    for g in range(2*K):
        mean = a.cadd(mean, a.smul(a.rational(R**degree(depth(g))), moments[g, 0]))
    known = a.add(mean[0], a.rational(CAP*sum(masses[g] for g in range(2*K) if corrected(g))))
    roots = []
    for n in range(1, N+1):
        negative, positive = a.CZ, a.CZ
        for g in range(2*K):
            d = depth(g)
            negative_scale = R**(degree(n-1)+degree(d))/R**(d*n)
            positive_scale = R**(degree(n-1)+degree(d)+d*n)
            negative = a.cadd(negative, a.smul(a.rational(negative_scale), moments[g, -n]))
            positive = a.cadd(positive, a.smul(a.rational(positive_scale), moments[g, n]))
        factor = a.cadd(negative, a.smul(a.powi(X, n), positive))
        if n == 1:
            known = a.add(known, a.cmul(phase, factor)[0])
            continue
        if n in rays:
            rotated = a.cmul(a.cpow(phase, n), factor)
            if n <= K:
                direction = directions[n]
                correction = a.smul(a.rational(CAP*masses[2*n-1]),
                                    (a.rational(direction[0]), a.rational(direction[1])))
                rotated = a.cadd(rotated, (a.neg(correction[0]), a.neg(correction[1])))
            adverse = a.neg(rotated[0]), rotated[1]
            q = max(p.support_corner(*rays[n], inner[n], re, im)
                    for re in adverse[0] for im in adverse[1])
        else:
            assert n > K
            q = a.sqrt_witness(a.nsq(factor))
        roots.append(q)
    known = a.sub(known, (sum(roots), sum(roots)))
    tail = 2*R**degree(N-K)/(1-R**(N+1-K))
    lower = a.sub(a.sub(known, a.rational(tail)), a.rational(CAP))[0]
    return lower, roots


def refine(config, moments, masses, box, recursion=0):
    lower, roots = evaluate(config, moments, masses, box)
    if lower > 0:
        return [(box, roots, lower, recursion)]
    if recursion >= 24:
        raise RuntimeError(f'Cannot certify proposed rectangle: {box}, lower={lower}')
    choices = []
    for axis in (0, 2):
        if box[axis] < box[axis+1]:
            left, right = p.split_box(box, axis)
            score = min(evaluate(config, moments, masses, left)[0],
                        evaluate(config, moments, masses, right)[0])
            choices.append((score, axis, left, right))
    _, axis, left, right = max(choices)
    return (refine(config, moments, masses, left, recursion+1)+
            refine(config, moments, masses, right, recursion+1))


def main():
    sys.stdout.reconfigure(line_buffering=True, write_through=True)
    sys.stderr.reconfigure(line_buffering=True, write_through=True)
    os.environ['PYTHONUNBUFFERED'] = '1'
    logging.basicConfig(level=logging.DEBUG, stream=sys.stdout,
                        format='%(asctime)s %(levelname)s %(message)s')
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('--stage', choices=['A9', 'A10', 'A11'], default='A9')
    args = parser.parse_args()
    source = json.loads((ROOT/'references/original/source/anc/A-arithmetic-windows.json').read_text())
    for partno, part in enumerate(source[args.stage]):
        config = settings(args.stage, part['root'])
        K = config[-1]
        logging.info('%s part %d settings=%s, sectorN=%d', args.stage, partno, config, max(geometry(config)[0]))
        moments, masses = [], []
        for rr in part['weights']:
            moments.append({(g, n): b.moment(rr, g, n) for g in range(2*K) for n in range(-9, 10)})
            total = sum(r[1] for r in rr)
            masses.append([Q(sum(r[1] for r in rr if r[0] == g), total) for g in range(2*K)])
        count, least, deepest = 0, None, 0
        for i, record in enumerate(part['covers']):
            root = tuple(map(Q, part['root']))
            box = (root[0], root[1], Q(record[0]), Q(record[1])) if len(record) == 3 else tuple(map(Q, record[:4]))
            leaves = refine(config, moments[record[-1]], masses[record[-1]], box)
            count += len(leaves)
            least_here = min(leaf[2] for leaf in leaves)
            least = least_here if least is None else min(least, least_here)
            deepest = max(deepest, max(leaf[3] for leaf in leaves))
            logging.debug('Rectangle %d/%d: %d proposals, cumulative=%d', i+1, len(part['covers']), len(leaves), count)
        logging.info('PROPOSED %s part %d: leaves=%d, depth=%d, minimum=%s; Lean verification still required',
                     args.stage, partno, count, deepest, Q(least, a.S))


if __name__ == '__main__':
    main()
