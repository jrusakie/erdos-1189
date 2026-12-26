"""Read the three weighted, layered programs of a Tape certificate.

This file stands alone. It uses no solver, table over the period,
power set, list of placements, or list of words of a product alphabet.
It is a Python implementation of the mathematical checker. Trust in
the Lean theorems does not require trusting this file.
"""
from collections import defaultdict
from math import isqrt, lcm
from pathlib import Path
import json
import sys


def require(q,why):
    if not q:
        raise ValueError(why)


def nat(x):
    return type(x) is int and x>=0


def prime(n):
    return n>=2 and all(n%d for d in range(2,isqrt(n)+1))


def ground(k,x):
    ps=[j for j in range(2,x+1) if prime(j)]
    U=[]
    for i in range(2,x+1):
        for p in ps:
            if i%p:
                continue
            t=p
            while i%(t*p)==0:
                t*=p
            if p>k or t*p>x:
                break
        else:
            U.append(i)
    return U


def components(U,L,k):
    for p in range(2,k+1):
        if prime(p) and L%p==0:
            t=p
            while L%(t*p)==0:
                t*=p
            require(any(i%t==0 for i in U),"nonlocal component")
            yield t


def add(v,i,c,p):
    z=(v.get(i,0)+c)%p
    if z:
        v[i]=z
    elif i in v:
        del v[i]


class Program:
    """One finite state space per cut, with zero padding understood.
    A layer stores arcs [source, letter(s)..., destination, weight].
    The lists at each boundary are sparse [state, weight] vectors.
    Nonnegative state names are local. Allocation uses only live states.
    """
    def __init__(self,data,U,cap,p,triple=False):
        require(type(data) is dict and set(data)=={"left","right","arcs"},
                "malformed program")
        def vector(v):
            out={}
            for i,c in v:
                require(nat(i) and nat(c) and 0<c<p and i not in out,"bad boundary vector")
                out[i]=c
            return out
        self.left=vector(data["left"])
        self.right=vector(data["right"])
        self.arcs=[]
        require(len(data["arcs"])==len(U),"wrong layer count")
        self.states=[set() for _ in range(len(U)+1)]
        self.states[0].update(self.left)
        self.states[-1].update(self.right)
        self.edge_count=0
        for i,(d,L) in enumerate(zip(U,data["arcs"])):
            B={}
            for t in L:
                require(len(t)==(6 if triple else 4) and all(map(nat,t)),"malformed transition")
                a,e=t[:2]
                b,c=t[-2:]
                require(e<=cap and 0<c<p,"bad letter or weight")
                if triple:
                    m,z=t[2:4]
                    require(m<=d and z<d,"bad token or digit")
                    h=(e,m,z)
                else:
                    h=e
                T=B.setdefault(a,{}).setdefault(h,{})
                require(b not in T,"duplicate transition")
                T[b]=c
                self.states[i].add(a)
                self.states[i+1].add(b)
                self.edge_count+=1
            self.arcs.append(B)

    def desc(self):
        return {"width":max(map(len,self.states)),
                "ranks":list(map(len,self.states)),"arcs":self.edge_count}


def admit(space,v,p):
    """Echelonize reachable prefix rows. Keep independent rows only."""
    while v:
        a=min(v)
        if a not in space:
            q=pow(v[a],-1,p)
            space[a]={b:c*q%p for b,c in v.items()}
            return
        q=v[a]
        for b,c in space[a].items():
            add(v,b,-q*c,p)


def all_zero(U,v,step,end,p,why):
    levels=[1]
    space={None:v}
    transitions=0
    for i in range(len(U)):
        active={}
        for w in space.values():
            nxt=defaultdict(dict)
            step(i,w,nxt)
            transitions+=len(nxt)
            for u in nxt.values():
                admit(active,u,p)
        levels.append(len(active))
        space=active
    for w in space.values():
        require(end(w)%p==0,why)
    return {"ranks":levels,"linear tests":transitions}


def verify(data):
    require(set(data)=={"k","x","depth","prime","support","word","W","Q","R"},
            "unexpected fields")
    k,x,p,r=(data[a] for a in ("k","x","prime","depth"))
    require(nat(k) and k>=5 and nat(x) and x>=k+1 and nat(r) and r<=k+1,
            "invalid parameters")
    require(nat(p) and k<p<=2*k and prime(p) and not any(prime(i) for i in range(k+1,p)),
            "wrong checking field")
    U=ground(k,x)
    L=lcm(*U)
    powers=list(components(U,L,k))
    A=data["support"]
    require(len(A)==k and all(nat(a) and a in U for a in A) and
            len(set(A))==k and x in U,"invalid target")
    w=data["word"]
    require(len(w)==len(U) and all(nat(v) and v<=r+1 and (v==0 or i in A)
                                   for i,v in zip(U,w)),"invalid word")
    W=Program(data["W"],U,r,p)
    Q=Program(data["Q"],U,r+1,p)
    R=Program(data["R"],U,r+1,p,True)
    unit=[1]
    for d in U:
        unit.append(unit[-1]*d)

    # Each nonzero path tracks the number of chosen marks, whether
    # one was outside A and whether x was marked. Ignore invalid paths.
    def gate(n,b,t):
        return (n<k and b) or (n==k and t)

    # First identity. The hit count is the sum of |U| machines.
    # Label j remembers the partial mixed-radix value mod j. Exactly
    # at j subtract the mark. A missing mark there kills this summand.
    a1={(s,l,0,False,False,j,0):(-c if s else c)%p
        for s in (0,1) for l,c in R.left.items() for j in U}

    def first(i,v,y):
        d=U[i]
        for (f,l,n,b,t,j,u),val in v.items():
            for (e,m,z),edges in R.arcs[i].get(l,{}).items():
                if (f and z) or (m and (not e or n==k)) or (d==j and not m):
                    continue
                a=n+int(m>0)
                o=b or (m>0 and d not in A)
                h=t or (m>0 and d==x)
                rem=(u+unit[i]*z-(m-1 if d==j else 0))%j
                # On the frozen side read z=0 for every input digit.
                for digit in (range(d) if f else (z,)):
                    y0=y[e,m,digit]
                    for rgt,c in edges.items():
                        add(y0,(f,rgt,a,o,h,j,rem),val*c,p)

    def last1(v):
        return sum(c*R.right.get(l,0) for (f,l,n,b,t,j,u),c in v.items()
                   if not u and gate(n,b,t))

    h1=all_zero(U,a1,first,last1,p,"digit identity fails")

    # Second identity, left side minus right side. Track the number
    # of zero marks for the hit count at z=0. One counter for excess
    # support and one remainder automaton per prime power are ADDED.
    cost={(1,l,0,False,False,0):c for l,c in R.left.items()}
    a2={(0,l):c for l,c in W.left.items()}
    a2.update(cost)
    for l,c in Q.left.items():
        a2[2,l,0]=c
        for m in powers:
            a2[3,l,m,0]=c
    a2[(4,)]=p-1

    def second(i,v,y):
        d=U[i]
        for state,val in v.items():
            f=state[0]
            if f==4:
                add(y[0],state,val,p)
                continue
            l=state[1]
            if f==0:
                for a,edges in W.arcs[i].get(l,{}).items():
                    for j,c in edges.items():
                        add(y[a],(0,j),c*val,p)
                        add(y[a+1],(0,j),c*val,p)
            elif f==1:
                n,b,t,u=state[2:]
                for (e,m,z),edges in R.arcs[i].get(l,{}).items():
                    if z or (m and (not e or n==k)):
                        continue
                    a=n+int(m>0)
                    o=b or (m>0 and d not in A)
                    h=t or (m>0 and d==x)
                    for j,c in edges.items():
                        add(y[e],(1,j,a,o,h,u+int(m==1)),c*val,p)
            else:
                for e,edges in Q.arcs[i].get(l,{}).items():
                    if f==2:
                        end=(min(k+1,state[2]+int(e>0)),)
                    else:
                        m=state[2]
                        end=(m,(state[3]+e*(L//d))%m)
                    for j,c in edges.items():
                        add(y[e],(f,j,*end),c*val,p)

    def last2(v):
        z=0
        for t,c in v.items():
            if t[0]==4:
                z+=c
            elif t[0]==0:
                z+=c*W.right.get(t[1],0)
            elif t[0]==1:
                if gate(*t[2:5]):
                    z+=t[5]*c*R.right.get(t[1],0)
            elif (t[0]==2 and t[2]>k) or (t[0]==3 and t[3]):
                z+=c*Q.right.get(t[1],0)
        return z

    h2=all_zero(U,a2,second,last2,p,"balance identity fails")
    for i,e in enumerate(w):
        nxt=defaultdict(dict)
        second(i,cost,nxt)
        cost=nxt[e]
    value=last2(cost)%p
    require(value!=0,"zero response")
    return {"k":k,"m":x,"entry":value,"layers":len(U),"W":W.desc(),"Q":Q.desc(),
            "R":R.desc(),"first":h1,"second":h2}


if __name__=="__main__":
    print("PASS weighted program certificate.",verify(json.loads(Path(sys.argv[1]).read_text())))
