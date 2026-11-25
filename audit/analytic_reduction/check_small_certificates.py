"""Independent exact-arithmetic replay of Table P and Lemma 7.1.

Reads manuscript data only. Does not execute any supplied code.
The angular tables are generated with rational Taylor enclosures.
"""
from fractions import Fraction as F
from pathlib import Path
from math import isqrt, factorial
import json
import numpy as np

ROOT = Path(__file__).resolve().parents[1]
OUT = Path(__file__).resolve().parent


def sq(i):
    a, b = i
    return (F(0) if a <= 0 <= b else min(a*a, b*b), max(a*a, b*b))


def add(a, b):
    return a[0]+b[0], a[1]+b[1]


def scale(a, c):
    return (a[0]*c, a[1]*c) if c >= 0 else (a[1]*c, a[0]*c)


def table_p():
    rows = [[F(x) for x in row] for row in json.loads((ROOT/'source/anc/P-plateau.json').read_text())]
    C = F(171,100)
    A0 = 1/(C*C-1)
    L = C-1/C
    s0 = 1-1/(L*L)
    r0 = L*s0
    P = F(41,100)**2
    counts = [0]*4
    for index, (cl,ch,ul,uh) in enumerate(rows):
        assert -1 <= cl < ch <= 0 and -1 <= ul < uh <= 1
        xi = ((cl+A0)/r0, (ch+A0)/r0)
        J = sq(xi)
        c2 = add(scale((cl,ch),-2*A0), add((-A0*A0,-A0*A0),scale(J,-s0)))
        b = r0*(1-J[0])
        U = C*C-2-P-sq((cl,ch))[0]/P-sq((ul,uh))[0]/(P*P)
        l = F(1,20)-F(4,5)*uh
        tests = [J[0]>1, c2[1]+b<ul or c2[0]-b>uh, U<0, l>0 and P**3*U/(1-P)<l*l]
        if not any(tests):
            raise AssertionError(('Table P failed', index, rows[index]))
        counts[tests.index(True)] += 1
    for i,a in enumerate(rows):
        for b in rows[i+1:]:
            assert not (max(a[0],b[0])<min(a[1],b[1]) and max(a[2],b[2])<min(a[3],b[3]))
    area = sum((b-a)*(d-c) for a,b,c,d in rows)
    assert area == 2
    return dict(rectangles=len(rows), rejection_counts=counts, exact_area=str(area), coverage_and_rejections='pass')


def atan_bounds(inv, n):
    s = sum(((-1)**k)*F(1,(2*k+1)*inv**(2*k+1)) for k in range(n))
    tail = F(1,(2*n+1)*inv**(2*n+1))
    return (s,s+tail) if n%2==0 else (s-tail,s)


def pi_bounds():
    a,b = atan_bounds(5,24)
    c,d = atan_bounds(239,8)
    return 16*a-4*d,16*b-4*c


def lemma7_separated():
    unit = 2**32
    d = 8192
    d2, d6 = d*d, d**6
    prepared = []
    for j in range(4096):
        n=2*j+1
        h=d2+n*n
        prepared.append((n**6,h,h**3))
    pi_lo,_ = pi_bounds()
    worst = None
    for j in range(256):
        accum = 0
        for n6,h,h3 in prepared:
            den = 9*h3*256
            q1num = 64*d6*256+2*(j+1)*h3
            q2num = 64*n6*256+2*(j+1)*h3
            r1=isqrt(q1num*unit*unit//den)+1
            r2=isqrt(q2num*unit*unit//den)+1
            accum += ((r1+r2)*2*d2+h-1)//h
        mean = F(accum,4096*unit)+F(124,3*4*4096)
        I_upper = mean/pi_lo
        margin = 2+F(j,768)-F(43,25)*I_upper
        if worst is None or margin < worst[0]:
            worst = margin,j
    assert worst[0] > F(51476,10**7)
    return dict(cells=256, nodes=4096, minimum_margin_lower=str(worst[0]), minimum_margin_decimal=float(worst[0]), worst_cell=worst[1], exact_replay='pass')


def root_table_128():
    """Integer midpoints with rigorous complex-coordinate error <= 1/2**30."""
    pi_lo,pi_hi = pi_bounds()
    mid=(pi_lo+pi_hi)/2
    unit=2**30
    tab=[]
    for k in range(128):
        q,r=divmod(k,32)
        x=mid*F(r,64)
        delta=(pi_hi-pi_lo)*F(r,128)
        c=sum(((-1)**j)*x**(2*j)/factorial(2*j) for j in range(16))
        s=sum(((-1)**j)*x**(2*j+1)/factorial(2*j+1) for j in range(16))
        ec=x**32/factorial(32)+delta
        es=x**33/factorial(33)+delta
        coords=[(c,ec),(s,es)]
        rotations=[[(1,0),(1,1)],[(-1,1),(1,0)],[(-1,0),(-1,1)],[(1,1),(-1,0)]]
        ints=[]
        for sign,which in rotations[q]:
            v,e=coords[which]
            v*=sign
            z=(v*unit+F(1,2)).numerator//(v*unit+F(1,2)).denominator
            assert abs(v-F(z,unit))+e <= F(1,unit)
            ints.append(z)
        tab.append(ints)
    return np.array(tab,dtype=np.int64)


def lemma7_progression():
    cubes=[]
    vertices=set()
    for i in range(5):
        for j in range(-5,5):
            for k in range(5):
                if i*i+min(j*j,(j+1)*(j+1))+k*k<=25:
                    cubes.append((i,j,k))
                    for di in [0,1]:
                        for dj in [0,1]:
                            for dk in [0,1]: vertices.add((i+di,j+dj,k+dk))
    assert (len(cubes),len(vertices))==(192,333)
    roots=root_table_128()
    unit=2**30
    z=np.repeat(np.arange(128),64)
    w=np.tile(2*np.arange(64),128)
    # 15 T, with x=i/5 and gamma=(j+ik)/5.
    base=5*roots[(-z)%128]+15*roots[0]+15*roots[z]+5*roots[(2*z)%128]
    xp=roots[(-w)%128]-roots[w]
    gp=roots[(3*z-w)%128]
    gm=roots[(-z+w)%128]
    real_gamma=gp-gm
    imag_gamma=np.column_stack((-(gp[:,1]+gm[:,1]),gp[:,0]+gm[:,0]))
    worst=None
    for i,j,k in sorted(vertices):
        vals=base+i*xp+j*real_gamma+k*imag_gamma
        coordinate_error=25+2*abs(i)+2*(abs(j)+abs(k))
        # Constant 15*root(0) is exact; other five-root terms sum to 25.
        upper_sum=0
        for r,s in vals.tolist():
            a=abs(r)+coordinate_error
            b=abs(s)+coordinate_error
            upper_sum+=isqrt(a*a+b*b)+1
        sampled_upper=F(upper_sum,15*unit*128*64)
        gamma_up=F(isqrt((j*j+k*k)*unit*unit//25)+1,unit)
        curvature=F(10,3)*(F(1,128**2)*(8+10*gamma_up)/3+F(1,64**2)*2*(F(i,5)+gamma_up)/3)
        D_upper=sampled_upper+curvature
        margin=2+F(i*i+j*j+k*k,75)-F(12,7)*D_upper
        if worst is None or margin<worst[0]: worst=margin,(i,j,k)
    assert worst[0]>F(133108,10**7)
    interp=F(1,100)
    polygon=F(12,7)*F(2,2048)
    final=worst[0]-interp-polygon
    assert final>0
    return dict(cubes=len(cubes),vertices=len(vertices),grid=[128,64],minimum_vertex_margin_lower=str(worst[0]),minimum_vertex_margin_decimal=float(worst[0]),worst_vertex_fifths=worst[1],after_interpolation_and_polygon=float(final),exact_replay='pass')


if __name__=='__main__':
    report={}
    report['table_P']=table_p(); print('Table P:',report['table_P'],flush=True)
    report['lemma7_separated']=lemma7_separated(); print('Lemma 7 separated:',report['lemma7_separated'],flush=True)
    report['lemma7_progression']=lemma7_progression(); print('Lemma 7 progression:',report['lemma7_progression'],flush=True)
    (OUT/'small_certificate_results.json').write_text(json.dumps(report,indent=2)+'\n')
