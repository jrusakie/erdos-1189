"""Recover marks from a fixed support using finite-field quotients.

Python 3.10+. Indices are in increasing order of label. A failed
shallow read is inconclusive. The caller verifies any positive result.
"""
from collections import Counter
from functools import lru_cache
from itertools import product
from math import lcm,isqrt
from verify_signed import covering


class Incomplete(Exception):
    """The degree does not yet suffice for this test."""


def factors(n):
    p=2
    while p*p<=n:
        q=1
        while n%p==0:
            n//=p
            q*=p
        if q>1:
            yield p,q
        p+=1
    if n>1:
        yield n,n


def prime(n):
    return n>=2 and all(n%d for d in range(2,isqrt(n)+1))


@lru_cache(maxsize=32)
def split(L):
    """Small split prime and certified order-L element. Only used in decoding."""
    p=L+1
    while not prime(p):
        p+=L
    tests=[L//a for a,_ in factors(L)]
    for b in range(1,p):
        w=pow(b,(p-1)//L,p)
        if pow(w,L,p)==1 and all(pow(w,i,p)!=1 for i in tests):
            return p,w
    raise ArithmeticError("no root in the split field")


def reduce_column(p,base,column):
    """Reduce against earlier pivots and add an independent column if present."""
    while column:
        i=max(column)
        a=column[i]
        if i not in base:
            s=pow(a,-1,p)
            base[i]={j:b*s%p for j,b in column.items()}
            return i
        for j,b in base[i].items():
            c=(column.get(j,0)-a*b)%p
            if c:
                column[j]=c
            else:
                column.pop(j,None)
    return None


def reduce_rows(p,rows,n):
    """Yield pivots on the first n columns, carrying any remaining columns."""
    pivots={}
    for v in rows:
        a=list(v)
        for i in range(n):
            if a[i]:
                t=a[i]
                if i not in pivots:
                    q=pow(t,-1,p)
                    pivots[i]=tuple(x*q%p for x in a)
                    break
                a=[(x-t*y)%p for x,y in zip(a,pivots[i])]
        if len(pivots)==n:
            break
    for i in sorted(pivots,reverse=True):
        for j in range(i):
            if j in pivots and pivots[j][i]:
                t=pivots[j][i]
                pivots[j]=tuple((a-t*b)%p for a,b in zip(pivots[j],pivots[i]))
    return pivots


def nullspace(p,rows,n):
    piv=reduce_rows(p,rows,n)
    for h in range(n):
        if h not in piv:
            yield tuple((-piv[j][h])%p if j in piv else int(j==h) for j in range(n))


def identity(n):
    return tuple(tuple(int(i==j) for j in range(n)) for i in range(n))


def dot(v,w,p):
    return sum(a*b for a,b in zip(v,w))%p


def times(A,B,p):
    cols=tuple(zip(*B))
    return tuple(tuple(dot(row,col,p) for col in cols) for row in A)


def add(A,B):
    return tuple(x+y for x,y in zip(A,B))


def difference(A,B):
    return tuple(x-y for x,y in zip(A,B))


def over(p,A,B,q):
    return tuple(tuple((a-q*b)%p for a,b in zip(u,v)) for u,v in zip(A,B))


def quotient(A,r,p,stats):
    n=len(A)
    L=lcm(*A)
    cost=tuple(L//d for d in A)
    vertices=[(dot(a,cost,L),a) for a in product(range(2),repeat=n)]
    V={}
    for s,a in vertices:
        V.setdefault(s,[]).append(a)
    piv={}
    for b in product(range(r+1),repeat=n):
        s=(-dot(b,cost,L))%L
        reduce_column(p,piv,{add(b,u):1 for u in V.get(s,())})
    rows=[e for e in product(range(r+2),repeat=n) if not dot(e,cost,L)]
    free=[e for e in rows if e not in piv]
    stats.update(prime=p,rank=len(piv),rows=len(rows),columns=(r+1)**n,dimension=len(free))
    if (0,)*n in piv:
        raise Incomplete("the constant is a pivot")
    E={}
    basis=iter(identity(len(free)))
    for e in rows:
        if e not in piv:
            E[e]=next(basis)
        else:
            lower=[(a,E[b]) for b,a in piv[e].items() if b!=e]
            E[e]=tuple((-sum(a*u[i] for a,u in lower))%p for i in range(len(free)))
    return E


def power(A,e,p):
    R=identity(len(A))
    while e:
        if e%2:
            R=times(R,A,p)
        e//=2
        if e:
            A=times(A,A,p)
    return R


def pivots(A,L,p,E,stats):
    """Select shifts spanning every visible prime direction.

    Quotient vectors are written as rows. An evaluation is a column v
    with values E[e] v. For a selected shift, fit E[e] R = E[e+shift]
    on a basis of denominators. Other pairs need not form a graph.
    """
    n=stats["dimension"]
    arith=[dict(factors(d)) for d in A]
    tests=[]
    for q,Q in factors(L):
        anchor=max(range(len(A)),key=lambda i:(arith[i].get(q,1),A[i]))
        I=tuple(j for j in range(len(A)) if j!=anchor and q in arith[j])
        tests.append((q,Q,anchor,I,{},[]))
    # One orientation per shift suffices at the proved depth. At a
    # shallow depth both are useful, since the maps can be singular.
    freq=Counter(difference(y,x) for x in E for y in E)
    actions={}
    choices=sorted((s for s,c in freq.items() if c>=n and any(s)),
                   key=lambda s:(sum(abs(b) for b in s),-freq[s],s))
    stats.update(checked=0,maps=0)
    for shift in choices:
        wants=[]
        for q,Q,h,I,span,selected in tests:
            if len(span)<len(I):
                trial=span.copy()
                v={i:shift[j]%q for i,j in enumerate(I) if shift[j]%q}
                if reduce_column(q,trial,v) is not None:
                    wants.append((span,trial,selected))
        if not wants:
            continue
        stats["checked"]+=1
        pairs=(value+E[y] for e,value in E.items() if (y:=add(e,shift)) in E)
        piv=reduce_rows(p,pairs,n)
        if len(piv)!=n:
            continue
        sign=-1 if sum(shift)%2 else 1
        actions[shift]=tuple(tuple(sign*x%p for x in piv[i][n:]) for i in range(n))
        stats["maps"]+=1
        for span,trial,selected in wants:
            span.update(trial)
            selected.append(shift)
        if all(len(space)==len(I) for _,_,_,I,space,_ in tests):
            break
    stats["prime ranks"]=[(q,len(space),len(I)) for q,_,_,I,space,_ in tests]
    if any(len(space)<len(I) for _,_,_,I,space,_ in tests):
        raise Incomplete(f"no spanning shifts at ranks {stats['prime ranks']}")
    return tests,actions


def lift_inverse(M,q,Q):
    # The rows already have full rank modulo q. Pivot on units modulo q^a.
    n=len(M)
    H=[[(x%Q) for x in r]+list(e) for r,e in zip(M,identity(n))]
    for i in range(n):
        k=next(j for j in range(i,n) if H[j][i]%q)
        H[i],H[k]=H[k],H[i]
        t=pow(H[i][i],-1,Q)
        H[i]=[x*t%Q for x in H[i]]
        for j in range(n):
            if j!=i:
                H[j]=[(x-H[j][i]*y)%Q for x,y in zip(H[j],H[i])]
    return tuple(tuple(r[n:]) for r in H)


def residue_identity(A,L,anchor,j,d,shifts,weights):
    """Integer certificate corresponding to Spectral.realizes in Lean."""
    if len(shifts)!=len(weights):
        raise ArithmeticError("truncated recipe")
    for i,m in enumerate(A):
        coeff=-(L//m)*sum(s[i]*t for s,t in zip(shifts,weights))
        target=(L//d)*(int(i==j)-int(i==anchor))
        if (coeff-target)%L:
            raise ArithmeticError("incorrect residue identity")


def operators(A,L,p,E,stats):
    # Each non-anchor j will be read modulo d, the q-part of A[j].
    tests,actions=pivots(A,L,p,E,stats)
    for q,Q,anchor,I,_,selected in tests:
        yield anchor,Q,None
        matrix=tuple(tuple(s[j] for j in I) for s in selected)
        inverse=lift_inverse(matrix,q,Q)
        if times(inverse,matrix,Q)!=identity(len(I)):
            raise ArithmeticError("invalid inverse over a prime power")
        for j,row in zip(I,inverse):
            d=dict(factors(A[j]))[q]
            unit=(L//A[j])//(Q//d)
            a=-pow(unit,-1,Q)
            weights=tuple((b*a%Q)*(L//Q) for b in row)
            residue_identity(A,L,anchor,j,d,selected,weights)
            H=identity(stats["dimension"])
            for t,s in zip(weights,selected):
                # Signed normalization has already removed the powers of -1.
                if t:
                    H=times(H,power(actions[s],t,p),p)
            yield j,d,H


def read(A,r,stats,limit=None):
    """Every normalized placement once the prime ranks succeed, possibly none."""
    L=lcm(*A)
    p,w=split(L)
    E=quotient(A,r,p,stats)
    n=stats["dimension"]
    if limit is not None and len(E)**2>limit:
        raise Incomplete("too many shift pairs at the requested limit")
    spaces=[(identity(n),[0]*len(A))]
    mod=[1]*len(A)
    stats["layers"]=[]
    for j,d,B in operators(A,L,p,E,stats):
        if B is not None:
            parts=[]
            for Z,current in spaces:
                # Columns of Z span the currently possible evaluation vectors.
                left=times(B,Z,p)
                for a in range(d):
                    H=over(p,left,Z,pow(w,(L//d)*a,p))
                    W=tuple(nullspace(p,H,len(Z[0])))
                    if W:
                        F=times(Z,tuple(zip(*W)),p)
                        if not any(F[0]):
                            continue
                        delta=(a-current[j])*pow(mod[j],-1,d)%d
                        y=current.copy()
                        y[j]+=delta*mod[j]
                        parts.append((F,y))
            spaces=parts
            if sum(len(H[0]) for H,_ in spaces)>n:
                raise ArithmeticError("eigenspaces failed directness")
            stats["layers"].append((A[j],d,len(spaces),sum(len(H[0]) for H,_ in spaces)))
        mod[j]*=d
    if tuple(mod)!=tuple(A):
        raise ArithmeticError("incomplete CRT prescription")
    answers=[]
    for _,x in spaces:
        try:
            covering(A,x)
        except ValueError:
            continue
        answers.append(tuple(x))
    stats.update(parts=len(spaces),classes=len(answers))
    return sorted(answers)

