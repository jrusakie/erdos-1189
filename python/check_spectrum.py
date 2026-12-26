"""Exact recovery of all D(12) covers from a shallow binary matrix.

This example stops at multiplier degree 1. Completeness that early is
checked using the ranks of the selected graphs and the covers obtained.
The last test is a separate comparison with a direct calculation.
"""
from fractions import Fraction as F
from itertools import product
from math import lcm
import json
import sys

A = 2,3,4,6,12
L = lcm(*A)
N = len(A)


def need(p,message):
    if not p:
        raise ValueError(message)


def add(b,c):
    return tuple(i+j for i,j in zip(b,c))


def charge(b):
    return sum(i*(L//d) for i,d in zip(b,A))%L


def eliminate(rows):
    """Echelon form with highest column as pivot. Input maps use exact fractions."""
    piv={}
    for v in rows:
        t=dict(v)
        while t:
            x=max(t)
            a=t[x]
            if x not in piv:
                piv[x]={i:b/a for i,b in t.items()}
                break
            for i,b in piv[x].items():
                t[i]=t.get(i,F(0))-a*b
                if not t[i]:
                    del t[i]
    return piv


def quotient():
    V=list(product(range(2),repeat=N))
    W=[c for c in product(range(3),repeat=N) if not charge(c)]
    piv=eliminate({add(b,c):F(1) for c in V if not charge(add(b,c))} for b in V)
    free=[b for b in W if b not in piv]
    need(len(free)==2,"unexpected invariant rank")
    E={}
    for b in W:
        if b not in piv:
            E[b]=tuple(F(c==b) for c in free)
        else:
            E[b]=tuple(-sum(v*E[c][i] for c,v in piv[b].items() if c!=b) for i in range(2))
    return E,{"rows":len(W),"columns":len(V),"rank":len(piv),"free":free}


def ladders():
    """Find the offsets from square-free subsets alone."""
    for k,i in enumerate(A):
        Z={charge(s):s for s in reversed(list(product(range(2),repeat=N))) if s[k]==0}
        a=min(beta for beta in Z if all((beta+j*(L//i))%L in Z for j in range(i)))
        yield [Z[(a+j*(L//i))%L] for j in range(i+1)]


def graph(E,b,c):
    need(charge(b)==charge(c),"unequal frequencies")
    H=product(*(range(3-max(i,j)) for i,j in zip(b,c)))
    pairs=[E[add(t,c)]+E[add(t,b)] for t in H if add(t,c) in E]
    Z=eliminate({i:x for i,x in enumerate(reversed(v)) if x} for v in pairs)
    need(set(Z)=={2,3},"failed domain or graph rank")
    # Pivot 3 gives the image of the first unit after clearing pivot 2.
    return tuple(tuple(Z[x].get(y,F(0))-(Z[3].get(2,F(0))*Z[2].get(y,F(0))
                       if x==3 else F(0)) for x in (3,2)) for y in (1,0))


I=((F(1),F(0)),(F(0),F(1)))


def scale(t,M):
    return tuple(tuple(t*b for b in a) for a in M)


def times(A,B):
    return tuple(tuple(sum(x*y for x,y in zip(a,b)) for b in zip(*B)) for a in A)


def inverse(M):
    (a,b),(c,d)=M
    return scale(1/(a*d-b*c),((d,-b),(-c,a)))


def recover():
    E,report=quotient()
    T=list(ladders())
    calls={}

    def ratio(b,c):
        if (b,c) not in calls:
            calls[b,c]=graph(E,b,c)
        return calls[b,c]

    def edge(k,m):
        r=I
        t=T[k]
        one=tuple(int(n==k) for n in range(N))
        for j in range(m):
            r=times(r,ratio(t[j+1],add(t[j],one)))
        return r

    out={}
    for k,d in enumerate(A[:-1]):
        p,q=T[k],T[-1]
        m=L//d
        h=ratio(add(p[1],q[0]),add(p[0],q[m]))
        # Read r_12-r_d and invert to give r_d when r_12=0.
        h=scale((-1)**(1+m),times(times(h,edge(N-1,m)),inverse(edge(k,1))))
        out[d]=inverse(h)
    report["pairs"]=len(calls)
    report["shifts"]=out
    return out,report


def labels(M):
    minus=scale(-1,I)
    need(M[2]==M[4]==minus,"wrong diagonal shift")
    C=M[3]
    need(C==M[6],"cube-root mismatch")
    (a,b),(c,d)=C
    need(a+d==-1 and a*d-b*c==1,"wrong characteristic polynomial")
    # x^2+x+1 has precisely the two primitive cube roots as eigenvalues.
    return {(1,t,2,2*t,0) for t in (1,2)}


def covers(t):
    return all(any(z%d==r for d,r in zip(A,t)) for z in range(L))


def main():
    M,R=recover()
    got=labels(M)
    need(all(map(covers,got)),"decoded noncover")
    # Only this last cross-check loops over possible assignments.
    truth={s+(0,) for s in product(*map(range,A[:-1])) if covers(s+(0,))}
    need(got==truth,"missing orbit")
    need(R["rank"]==21 and R["rows"]==23 and R["columns"]==32 and R["pairs"]==11,
         "unexpected shape")
    R["solutions"]=sorted(got)
    bad=M.copy()
    bad[6]=inverse(bad[6])
    try:
        labels(bad)
    except ValueError as exc:
        need(str(exc)=="cube-root mismatch","unexpected failure")
        print("DETECTED reversal on the modulus 6 shift.")
    else:
        raise ValueError("missed reversal")
    if len(sys.argv)>1:
        with open(sys.argv[1],"x") as f:
            json.dump(R,f,default=str,indent=2)
    print("B has 23 rows and rank 21. Orbits",sorted(got))
    print("PASS exact recovery from eleven graphs.")


if __name__=="__main__":
    main()
