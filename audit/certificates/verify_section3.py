#!/usr/bin/env python3
"""Independent exact-integer check of Section 3 of hexagon:2611.00583v1.

No floating-point number participates in a pass/fail decision. The power-basis
polynomial and all Bernstein coefficients are reconstructed from the printed
recurrences. This verifies the finite numerical assertions, not the whole paper.
"""
from fractions import Fraction as F
from math import comb, lcm
from decimal import Decimal, localcontext
from pathlib import Path
import hashlib
import json


def gmul(a, b):
    return a[0] * b[0] - a[1] * b[1], a[0] * b[1] + a[1] * b[0]


def gpow(a, n):
    ans = (1, 0)
    while n:
        if n & 1:
            ans = gmul(ans, a)
        a = gmul(a, a)
        n //= 2
    return ans


def convolution(a, b):
    out = [0] * (len(a) + len(b) - 1)
    for i, x in enumerate(a):
        for j, y in enumerate(b):
            out[i + j] += x * y
    return out


def dec(x):
    with localcontext() as ctx:
        ctx.prec = 35
        return str(Decimal(x.numerator) / Decimal(x.denominator))


def verify():
    a, b = 200000000000000, 713637088446737
    u, v = 4346017547, 10000000000
    q, t, U = F(a, b), F(u, v), F(17091714299, 10**10)
    D = b * (u*u + v*v)
    W = (a * (u*u - v*v), 2*a*u*v)
    S = [[1], [-3, 4]]
    for n in range(1, 8):
        snext = convolution([-2, 4], S[n])
        for j, z in enumerate(S[n-1]):
            snext[j] -= z
        S.append(snext)
    assert len(S) == 9
    Lre, Lim = [0] * 9, [0] * 9
    for n in range(9):
        Tn = n * (n+1) // 2
        wr, wi = gpow(W, Tn)
        scale = D ** (36-Tn)
        for j, z in enumerate(S[n]):
            Lre[j] += wr * scale * z
            Lim[j] += wi * scale * z
    re2, im2 = convolution(Lre, Lre), convolution(Lim, Lim)
    C = [0] + [4*(x+y) for x, y in zip(re2, im2)]
    assert len(C) == 18
    cells = [(1,0),(2,3),(3,4),(4,11),(5,21),(6,41),
             (7,80),(8,162),(9,327),(10,652),(11,1306),(11,1307)]
    intervals = sorted((F(j,2**d),F(j+1,2**d)) for d,j in cells)
    assert intervals[0][0] == 0 and intervals[-1][1] == 1
    assert all(intervals[i][1] == intervals[i+1][0]
               for i in range(len(intervals)-1))
    L0 = lcm(*(comb(17,m) for m in range(18)))
    D72 = D**72
    records = []
    global_min = None
    for d,j in cells:
        common = L0 * 2**(17*d)
        target = common * D72 * 17091714299**2
        slacks = []
        for k in range(18):
            # The printed common-denominator version of formula (3.1).
            scaled_coeff = sum(
                comb(k,m) * (L0//comb(17,m)) * sum(
                    C[i] * comb(i,m) * j**(i-m) * 2**(d*(17-i))
                    for i in range(m,18))
                for m in range(k+1))
            difference = target - 10**20 * scaled_coeff
            assert difference >= 0, (d,j,k,"Bernstein inequality failed")
            slack = F(difference, 10**20*common*D72)
            slacks.append(slack)
        kmin = min(range(18),key=lambda k:slacks[k])
        if global_min is None or slacks[kmin] < global_min[0]:
            global_min = (slacks[kmin],d,j,kmin)
        records.append({"depth":d,"index":j,"coefficients_checked":18,
                        "minimum_slack_coefficient":kmin,
                        "minimum_slack_decimal_for_display":dec(slacks[kmin]),
                        "all_inequalities_exactly_verified":True})
    tail = 2*q**45/(1-q**10)
    assert q < F(3,10)
    assert tail < F(1,10**20), "Printed tail bound failed"
    assert U + F(1,10**20) < F(170917143,10**8)
    # Exact comparison also ensures the intermediate proof constant exists.
    digest = hashlib.sha256(json.dumps(C,separators=(',',':')).encode()).hexdigest()
    return {
        "source":"hexagon:2611.00583v1, Section 3",
        "method":"integer polynomial arithmetic; exact rational comparisons",
        "status":"PASS",
        "q":str(q),"t":str(t),"U":str(U),
        "interval_count":len(cells),"coefficients_verified":18*len(cells),
        "intervals_partition_unit_interval":True,
        "all_bernstein_inequalities_verified":True,
        "gaussian_polynomial_degree":8,"squared_polynomial_degree":17,
        "integer_coefficients_sha256":digest,
        "minimum_slack_decimal_for_display":dec(global_min[0]),
        "minimum_slack_at":{"depth":global_min[1],"index":global_min[2],
                            "coefficient":global_min[3]},
        "tail_decimal_for_display":dec(tail),
        "tail_lt_1e_minus_20_exact":True,
        "U_plus_1e_minus_20_lt_1_70917143_exact":True,
        "rows":records,
        "limitations":"Does not validate the paper's analytic reductions or global sharpness."
    }


if __name__ == '__main__':
    result = verify()
    path = Path(__file__).with_name('section3_result.json')
    path.write_text(json.dumps(result,indent=2)+'\n')
    print(json.dumps({k:v for k,v in result.items() if k!='rows'},indent=2))
