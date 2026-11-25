#!/usr/bin/env python3
"""Exact proposed Newton data for the actual three-equation theta system.

High precision floating arithmetic chooses a rational inverse. It supplies no
proof: the residual, Jacobian error, and value tests use exact rational input
boxes and integer interval arithmetic, subsequently checked by Lean.
"""
from pathlib import Path
from fractions import Fraction as F
import importlib.util
import json
import mpmath as mp

ROOT=Path(__file__).resolve().parents[2]
DATA=ROOT/'data/theta_newton'
CENTER=[F('0.280254492427389197'),F('0.434601754699965735'),F('0.638040014212835629')]
RADIUS=F(1,10**10)
ETA=F(1,10**17)
KAPPA=F(1,10**4)
TAIL=F(1,10**24)


def load(name,path):
    spec=importlib.util.spec_from_file_location(name,path)
    m=importlib.util.module_from_spec(spec);spec.loader.exec_module(m)
    return m


def numerical_jacobian():
    mp.mp.dps=90
    c=[mp.mpf(x.numerator)/x.denominator for x in CENTER]
    def R(q,t,y):
        w=q*((t*t-1)+2j*t)/(1+t*t)
        a,b=mp.mpf(1),4*y-3
        total=a+w*b
        for n in range(2,22):
            a,b=b,(4*y-2)*b-a
            total+=w**(n*(n+1)//2)*b
        return 4*y*abs(total)**2
    def residual(q,t,y):
        dq=lambda a,b,c:mp.diff(lambda s:R(s,b,c),a)
        dt=lambda a,b,c:mp.diff(lambda s:R(a,s,c),b)
        return mp.matrix([mp.diff(lambda s:R(q,t,s),y),R(q,t,1)-R(q,t,y),
                          dq(q,t,1)*dt(q,t,y)-dt(q,t,1)*dq(q,t,y)])
    jac=mp.matrix(3)
    for i in range(3):
        for j in range(3):
            def coordinate(x):
                p=c.copy();p[j]=x
                return residual(*p)[i]
            jac[i,j]=mp.diff(coordinate,c[j])
    inv=jac**-1
    denom=10**12
    J=[[F(int(mp.nint(inv[i,j]*denom)),denom) for j in range(3)] for i in range(3)]
    print('Numerical residual:',[mp.nstr(v,16) for v in residual(*c)],flush=True)
    print('Numerical A:',mp.nstr(mp.sqrt(R(*c[:2],1)),24),flush=True)
    print('Rational J:',[[str(v)for v in row]for row in J],flush=True)
    return J


def main():
    J=numerical_jacobian()
    g=load('theta_newton_graph',ROOT/'scripts/certificates/generate_spectral_dag.py')
    evaluator=load('theta_newton_eval',ROOT/'scripts/certificates/generate_spectral_windows.py')
    g.E=120;g.SCALE=1<<120
    gr=g.Graph();gr.input_names=['q','t','y']
    q,t,y=[gr.add('input',i)for i in range(3)]
    one,zero=gr.const(1),gr.const(0)
    D=1+t.square()
    e=g.C((t.square()-1)/D,2*t/D)
    ep=g.C(4*t/D.square(),2*(1-t.square())/D.square())
    epp=g.C(4*(1-3*t.square())/D**3,4*t*(t.square()-3)/D**3)
    w=e*q
    powers=[g.C(one,zero)]
    for _ in range(66):powers.append(powers[-1]*w)
    metadata=[]
    def jet(y,label):
        s,sy,syy=[one,4*y-3],[zero,gr.const(4)],[zero,zero]
        for n in range(10):
            s.append((4*y-2)*s[-1]-s[-2])
            sy.append(4*s[n+1]+(4*y-2)*sy[-1]-sy[-2])
            syy.append(8*sy[n+1]+(4*y-2)*syy[-1]-syy[-2])
        polys=[s,sy,syy]
        raws=[];finites=[]
        for name,loss,order in [('S',0,0),('Sw',1,0),('Sy',0,1),('Sww',2,0),('Swy',1,1),('Syy',0,2)]:
            total=g.C(zero,zero)
            for n in range(12):
                T=g.tri(n)
                coeff=[1,T,T*max(T-1,0)][loss]
                total=total+powers[max(T-loss,0)]*(coeff*polys[order][n])
            finites.append([total.re.id,total.im.id])
            raws.append(total.widen(label+'.'+name))
        S,Sw,Sy,Sww,Swy,Syy=raws
        Sq,St=Sw*e,Sw*ep*q
        Sqq=Sww*e*e
        Sqt=Sww*e*ep*q+Sw*ep
        Stt=Sww*ep*ep*q.square()+Sw*epp*q
        Sqy,Sty=Swy*e,Swy*ep*q
        r=4*y*S.norm2()
        rq,rt=8*y*(Sq*S.conj()).re,8*y*(St*S.conj()).re
        ry=4*S.norm2()+8*y*(Sy*S.conj()).re
        rqq=8*y*((Sqq*S.conj()).re+Sq.norm2())
        rqt=8*y*(Sqt*S.conj()+Sq*St.conj()).re
        rtt=8*y*((Stt*S.conj()).re+St.norm2())
        rqy=8*(Sq*S.conj()).re+8*y*(Sqy*S.conj()+Sq*Sy.conj()).re
        rty=8*(St*S.conj()).re+8*y*(Sty*S.conj()+St*Sy.conj()).re
        ryy=16*(Sy*S.conj()).re+8*y*((Syy*S.conj()).re+Sy.norm2())
        result=dict(R=r,Rq=rq,Rt=rt,Ry=ry,Rqq=rqq,Rqt=rqt,Rtt=rtt,Rqy=rqy,Rty=rty,Ryy=ryy)
        metadata.append(dict(label=label,polynomials=[[v.id for v in row]for row in polys],
                             finite=finites,raw=[[v.re.id,v.im.id]for v in raws],
                             partials={key:val.id for key,val in result.items()}))
        return result
    a,b=jet(one,'zero'),jet(y,'interior')
    f=[b['Ry'],a['R']-b['R'],a['Rq']*b['Rt']-a['Rt']*b['Rq']]
    df=[[b['Rqy'],b['Rty'],b['Ryy']],
        [a['Rq']-b['Rq'],a['Rt']-b['Rt'],-b['Ry']],
        [a['Rqq']*b['Rt']+a['Rq']*b['Rqt']-a['Rqt']*b['Rq']-a['Rt']*b['Rqq'],
         a['Rqt']*b['Rt']+a['Rq']*b['Rtt']-a['Rtt']*b['Rq']-a['Rt']*b['Rqt'],
         a['Rq']*b['Rty']-a['Rt']*b['Rqy']]]
    jf=[sum(J[i][j]*f[j] for j in range(3))for i in range(3)]
    err=[[int(i==j)-sum(J[i][k]*df[k][j]for k in range(3))for j in range(3)]for i in range(3)]
    center_tests=[z for v in jf for z in [ETA-v,ETA+v]]
    box_tests=[z for row in err for v in row for z in [KAPPA/3-v,KAPPA/3+v]]
    value_tests=[a['R']-F(170917142,10**8)**2,F(170917143,10**8)**2-a['R']]
    graph=dict(scale_exponent=120,input_names=gr.input_names,witness_count=gr.witness_count,nodes=gr.nodes,
               outputs=[z.id for z in center_tests+box_tests+value_tests],
               center_outputs=[z.id for z in center_tests],box_outputs=[z.id for z in box_tests+value_tests],
               value_outputs=[z.id for z in value_tests],
               e=[e.re.id,e.im.id],ep=[ep.re.id,ep.im.id],epp=[epp.re.id,epp.im.id],
               w=[w.re.id,w.im.id],powers=[[z.re.id,z.im.id]for z in powers],jets=metadata,
               residual=[v.id for v in f],jacobian=[[v.id for v in row]for row in df],
               preconditioned=[v.id for v in jf],newton_error=[[v.id for v in row]for row in err])
    leaves=[]
    for kind,radius in [('center',F(0)),('box',RADIUS)]:
        inputs=[g.enclosure(c-radius,c+radius)for c in CENTER]+[g.enclosure(-TAIL,TAIL)]*24
        proof=evaluator.evaluate(g,graph,inputs)
        selected=graph[kind+'_outputs']
        min_lower=min(g.bounds(proof['values'][i])[0]for i in selected)
        if min_lower<=0:raise RuntimeError((kind,'failed outputs',[(i,float(F(g.bounds(proof['values'][i])[0],g.SCALE)))for i in selected if g.bounds(proof['values'][i])[0]<=0]))
        proof['minimum_lower']=min_lower
        leaves.append(dict(kind=kind,ranges=[[str(c-radius),str(c+radius)]for c in CENTER],**proof))
    DATA.mkdir(exist_ok=True)
    (DATA/'graph.json').write_text(json.dumps(graph,indent=2)+'\n')
    constants=dict(center=list(map(str,CENTER)),radius=str(RADIUS),eta=str(ETA),kappa=str(KAPPA),
                   tail=str(TAIL),J=[[str(v)for v in row]for row in J])
    (DATA/'cover.json').write_text(json.dumps(dict(scale_exponent=120,constants=constants,leaves=leaves),indent=2)+'\n')
    print(json.dumps(dict(nodes=len(gr.nodes),inputs=len(gr.input_names),witnesses=gr.witness_count,
                         center_margin=leaves[0]['minimum_lower']/g.SCALE,
                         box_margin=leaves[1]['minimum_lower']/g.SCALE,
                         center_outputs=graph['center_outputs'],box_outputs=graph['box_outputs'],
                         constants=constants),indent=2))


if __name__=='__main__':main()
