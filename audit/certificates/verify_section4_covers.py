#!/usr/bin/env python3
"""Independent rational replay of the three theta-minimax covers, Section 4.

Only selection of a rational angular witness uses ordinary floating point.
Every decision to reject a parameter rectangle is an exact Fraction inequality.
The sampler is not part of the proof: any returned rational witness is valid.
No code from the authors' certificate generator is imported.
"""
from fractions import Fraction as F
from functools import lru_cache
from decimal import Decimal, localcontext
import json
from pathlib import Path
import time


def cadd(a, b):
    return (a[0]+b[0], a[1]+b[1])


def cmul(a, b):
    return (a[0]*b[0]-a[1]*b[1], a[0]*b[1]+a[1]*b[0])


def cscale(a, s):
    return (a[0]*s, a[1]*s)


def dot(a, b):
    return a[0]*b[0]+a[1]*b[1]


def arc(t, which):
    d = 1+t*t
    a = ((1-t*t)/d, 2*t/d)
    ap = (-4*t/(d*d), 2*(1-t*t)/(d*d))
    return ((-a[0], a[1]), (-ap[0], ap[1])) if which else (a, ap)


T = tuple(n*(n+1)//2 for n in range(9))


@lru_cache(maxsize=10000, typed=True)
def coeffs(x):
    a, b = 1, x
    result = [2*x]
    for j in range(2, 18):
        a, b = b, 2*x*b-a
        if j % 2:
            result.append(2*b)
    return tuple(result)


def float_value(q, t, which, x):
    w = q*complex(float(arc(t, which)[0][0]), float(arc(t, which)[0][1]))
    return abs(sum(a*w**k for a, k in zip(coeffs(float(x)), T)))**2


def sampler(q, t, which, kind):
    # Floating point only proposes a witness. Its exact rational value is used
    # in all certificate inequalities below.
    q, t = float(q), float(t)
    if kind == 'coarse':
        samples = [F(j,80) for j in range(41,80)]
        samples += [F(x) for x in ('.794','.796','.798','.800','.802','.804')]
        return max(samples, key=lambda x: float_value(q,t,which,x))
    grid = list(range(350,451))
    best = max(grid, key=lambda j: float_value(q,t,which,j/500))
    left, right = max(best-1,350)/500, min(best+1,450)/500
    for _ in range(40):
        a, b = (2*left+right)/3, (left+2*right)/3
        if float_value(q,t,which,a) < float_value(q,t,which,b):
            left = a
        else:
            right = b
    return F(round((left+right)*5e9),10**10)


def exact_data(qc, tc, b, which, x):
    e, ep = arc(tc, which)
    w = cscale(e,qc)
    wp = [(F(1),F(0))]
    bp = [F(1)]
    for j in range(36):
        wp.append(cmul(wp[-1],w))
        bp.append(bp[-1]*b)
    p = (F(0),F(0))
    dp = (F(0),F(0))
    a0 = a1 = a2 = F(0)
    for a,k in zip(coeffs(x),T):
        p = cadd(p,cscale(wp[k],a))
        a0 += abs(a)*bp[k]
        if k:
            dp = cadd(dp,cscale(wp[k-1],k*a))
            a1 += abs(a)*k*bp[k-1]
        if k > 1:
            a2 += abs(a)*k*(k-1)*bp[k-2]
    v = dot(p,p)
    vq = 2*dot(cmul(dp,e),p)
    vt = 2*dot(cmul(dp,cscale(ep,qc)),p)
    jqq = 2*(a1*a1+a0*a2)
    jqt = 2*(2*b*a1*a1+a0*(2*b*a2+2*a1))
    jtt = 2*(4*b*b*a1*a1+a0*(4*b*b*a2+4*b*a1))
    return (v,vq,vt,jqq,jqt,jtt)


def lower(d,hq,ht):
    return d[0]-abs(d[1])*hq-abs(d[2])*ht-d[3]*hq*hq/2-d[4]*hq*ht-d[5]*ht*ht/2


def decimal(x):
    with localcontext() as c:
        c.prec = 28
        return str(Decimal(x.numerator)/Decimal(x.denominator))


def cert_box(box, which, c, kind):
    qa,qb,ta,tb = box
    qc,tc,hq,ht = (qa+qb)/2,(ta+tb)/2,(qb-qa)/2,(tb-ta)/2
    x = sampler(qc,tc,which,kind)
    d0 = exact_data(qc,tc,qb,which,F(1))
    d1 = exact_data(qc,tc,qb,which,x)
    tests = [(lower(d0,hq,ht),'endpoint'),(lower(d1,hq,ht),'interior')]
    for j in (1,2):
        denom = d0[j]-d1[j]
        if denom:
            alpha = -d1[j]/denom
            if 0 < alpha < 1:
                d = tuple(alpha*a+(1-alpha)*b for a,b in zip(d0,d1))
                tests.append((lower(d,hq,ht),'cancel_'+'qt'[j-1]))
    best,label = max(tests)
    rhs = (c+2*qb**45/(1-qb**10))**2
    return best-rhs,x,label


def contained(box, region):
    return region and region[0] <= box[0] and box[1] <= region[1] and region[2] <= box[2] and box[3] <= region[3]


def cover(name,starts,c,kind,keep=None,expected=None,margin=None):
    begin = time.monotonic()
    stack = [(which,box,0) for which,box in reversed(starts)]
    rejected = kept = maxdepth = visited = 0
    least = None
    witnesses = []
    keepboxes = []
    while stack:
        which,box,depth = stack.pop()
        visited += 1
        maxdepth = max(maxdepth,depth)
        if which == 1 and contained(box,keep):
            kept += 1
            keepboxes.append([str(t) for t in box])
            continue
        slack,x,label = cert_box(box,which,c,kind)
        if slack > 0:
            rejected += 1
            if least is None or slack < least:
                least = slack
            witnesses.append({'arc':which,'box':[str(t) for t in box],
                'x':str(x),'test':label,'margin_decimal':decimal(slack)})
            continue
        if depth >= 30:
            raise RuntimeError(f'No certificate at depth {depth}, box={box}, slack={decimal(slack)}')
        qa,qb,ta,tb = box
        if qb-qa >= 3*(tb-ta)/5:
            m = (qa+qb)/2
            children = [(qa,m,ta,tb),(m,qb,ta,tb)]
        else:
            m = (ta+tb)/2
            children = [(qa,qb,ta,m),(qa,qb,m,tb)]
        stack.extend((which,child,depth+1) for child in reversed(children))
        if visited % 50 == 0:
            print(name, 'visited',visited,'rejected',rejected,'pending',len(stack),flush=True)
    result = {'name':name,'exact_rational_decisions':True,'floating_witness_selection_only':True,
        'threshold':str(c),'rejected':rejected,'kept':kept,'max_depth':maxdepth,
        'visited':visited,'minimum_margin_decimal':decimal(least),
        'minimum_margin_numerator':str(least.numerator),
        'minimum_margin_denominator':str(least.denominator),
        'published_counts':expected,'counts_match':(rejected,kept,maxdepth)==tuple(expected),
        'published_margin':str(margin),'published_margin_pass':least>=margin,
        'kept_boxes':keepboxes,'witnesses':witnesses,'seconds':time.monotonic()-begin}
    print({k:v for k,v in result.items() if k not in ('witnesses','kept_boxes','minimum_margin_numerator','minimum_margin_denominator')},flush=True)
    return result


if __name__ == '__main__':
    b0 = tuple(map(F,['.125','.7','0','1']))
    b1 = tuple(map(F,['.27','.29','.429','.441']))
    b2 = tuple(map(F,['.28015','.28036','.43454','.43467']))
    results = []
    for args in [
        ('coarse',[(0,b0),(1,b0)],F('1.70919'),'coarse',b1,(149,2,15),F('.0000358')),
        ('lower',[(1,b1)],F('1.70917142'),'fine',None,(75,0,18),F('.00000000472')),
        ('upper',[(1,b1)],F('1.70917143'),'fine',b2,(73,6,19),F('.00000000606')),
    ]:
        results.append(cover(*args))
        Path(__file__).with_name('section4_cover_result.json').write_text(json.dumps(results,indent=2)+'\n')
    assert all(r['published_margin_pass'] for r in results)
