"""Arithmetic descent for Erdos 1189. Python 3.10+, standard library.

Default method: compress the generator transfer using periods. The option
--whole instead takes the whole pool at each doubling, exactly as in
Transport.top. Both methods have the same divisibility basis.
"""
from argparse import ArgumentParser
from collections import Counter
import json
from math import lcm
from rule import Transfer, factorization, parameters, periods

def matching(A,B):
    """Match each modulus a of A to a distinct divisor taken from B."""
    if len(A)>len(B):
        return None
    common=set(A).intersection(B)
    targets=[b for b in B if b not in common]
    needs={a:[b for b in targets if a%b==0] for a in A if a not in common}
    owner={}
    def reach(a,visited):
        for b in needs[a]:
            if b in visited:
                continue
            visited.add(b)
            if b not in owner or reach(owner[b],visited):
                owner[b]=a
                return True
        return False
    if not all(reach(a,set()) for a in sorted(needs,key=lambda a:len(needs[a]))):
        return None
    return {a:a for a in common}|{a:b for b,a in owner.items()}

def basis(data):
    """At equal length, domination strictly raises the sum unless identical."""
    keep={}
    for A in sorted(data,key=lambda S:(len(S),-sum(S),S)):
        if not any(matching(B,A) is not None for B in keep):
            keep[A]=data[A]
    return keep

def boxes(k,x,whole):
    if whole:
        yield tuple(d for d in range(2,x+1) if all(p*p<=x for p,_ in factorization(d)))
        return
    # Include every potentially irreducible size, also strictly below k.
    # A maximal candidate pool subsumes any contained pool.
    seen=[]
    for U in sorted({U for _,U in periods(k,x,5)},key=lambda U:(-len(U),U)):
        curr=frozenset(U)
        if not any(curr<=s for s in seen):
            seen.append(curr)
            yield U

def initial(k,x,stats,whole=False):
    data={}
    for U in boxes(k,x,whole):
        stats["pools"]+=1
        table=Transfer(lcm(*U),U,k)
        for mask,path in table.generate(*parameters(k)).items():
            data.setdefault(table.labels(mask),table.decode(mask,path))
        stats.update(table.stats)
    stats["terminal supports"]+=len(data)
    F=basis(data)
    stats["initial generators"]+=len(F)
    return F

def free(A,x):
    return [d for d in range(2,x) if x%d==0 and d not in A]

def roll(F,x):
    """All marks travel with their slots, and a moved mark is reduced modulo d."""
    data={}
    for A,w in F.items():
        if x not in A:
            data[A]=w
            continue
        r=dict(zip(A,w))
        move=r.pop(x)
        for d in free(A,x):
            new=r|{d:move%d}
            B=tuple(sorted(new))
            data.setdefault(B,tuple(new[b] for b in B))
    return basis(data)

def reservations(F,k,B):
    slots={}
    for C in F:
        if len(C)>=k:
            continue
        for q in C:
            if q in slots:
                continue
            g=matching(tuple(c for c in C if c!=q),B)
            if g is not None:
                slots[q]=(C,g)
    return slots

def endpoint(F,k,x):
    tips=[]
    for A,marks in F.items():
        if len(A)!=k:
            continue
        if x not in A:
            return None
        B=tuple(d for d in A if d!=x)
        slots=reservations(F,k,B)
        blocked=[]
        for d in free(A,x):
            q=next((q for q in slots if q%d==0),None)
            if q is None:
                return None
            C,g=slots[q]
            blocked.append({"free":d,"slot":q,"shorter":C,"route":tuple((g|{q:d})[c] for c in C)})
        tips.append({"terms":A,"marks":marks,"blocks":blocked})
    return tips or None

def solve(k,whole=False):
    if k<5:
        return None
    x=k+1
    stats=Counter()
    for _ in range(k+1):
        stats["doublings tested"]+=1
        F=initial(k,x,stats,whole)
        if any(len(A)==k for A in F):
            break
        x*=2
    else:
        raise AssertionError("exhausted proven bound")
    start=x
    while x>0:
        tips=endpoint(F,k,x)
        if tips:
            return {"k":k,"m":x,"ceiling":start,"tips":tips,
                    "basis":[(A,w) for A,w in F.items()],"stats":dict(stats)}
        if not any(len(A)==k for A in F):
            raise AssertionError("unexplained loss of a size")
        F=roll(F,x)
        x-=1
    raise AssertionError("descent reached zero")

if __name__=="__main__":
    cli=ArgumentParser(description=__doc__)
    cli.add_argument("k",type=int)
    cli.add_argument("--whole",action="store_true",help="omit the period sieve")
    cli.add_argument("--json",action="store_true",help="include the full basis and all obstructions")
    a=cli.parse_args()
    if a.k<0:
        cli.error("k must be a natural number")
    obj=solve(a.k,a.whole)
    if a.json or not obj:
        print(json.dumps(obj,indent=2))
    else:
        print("m(%d) = %d, first successful cutoff %d" % (a.k,obj["m"],obj["ceiling"]))
        print("Moduli",*obj["tips"][0]["terms"])
        print("Marks ",*obj["tips"][0]["marks"])
        print(len(obj["tips"]), "peak generators and", len(obj["basis"]), "generators in total.")
        print("Use --json for divisor obstructions and marks.")

