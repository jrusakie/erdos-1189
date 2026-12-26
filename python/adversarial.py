"""Small falsification tests for the mathematical predicates. Python 3.10+."""
from functools import lru_cache
from itertools import product
from math import factorial
from independent import classify, direct, enumerate_small, erase, holes, legal, require

def counterexample():
    A = (2,3,6,5,10,15,9,20,60,45,90,36)
    old = (1,1,2,2,8,9,6,0,36,36,0,30)
    new = (1,1,2,2,8,9,6,0,30,36,66)
    require(not holes(A,old),"original placement must cover")
    private = []
    for i,d in enumerate(A):
        z = holes(erase(A,i),erase(old,i))
        require(z, f"no private point for {d}")
        private.append(z[0])
    require(not holes(A[:-1],new), "fresh placement must cover the deletion")
    require([d for d,r,s in zip(A,old,new) if r!=s]==[60,90],"wrong change")
    print("DETECTED fixed residues. Each row has a private point", private,
          "but deleting 36 and changing 60,90 succeeds.")

def prefix():
    U = (2,3,4,6,12)
    cases = []
    for t in (1,2):
        H = tuple(holes((4,12),(0,t)))
        extensions = [(x,y,0,z,t) for x,y,z in product(range(2), range(3), range(6))
                      if not holes(U,(x,y,0,z,t))]
        cases.append((H,extensions))
    require(len(cases[0][0])==len(cases[1][0])==8 and not cases[0][1] and cases[1][1],
            "coherence mutation escaped")
    print("DETECTED merging equal counts and sizes.", cases)

def scalar_relaxation(A):
    # The binary positions may be picked independently in different leaves.
    h = 8 - sum(8//d for d in A if d in (4,8))
    base = [(8//(d//3)) for d in A if d%3==0 and d%9]
    deep = tuple(8//(d//9) for d in A if d%9==0)
    @lru_cache(None)
    def retire(caps, weights):
        if not weights:
            return sum(caps)
        return min(retire(tuple(sorted(caps[:i]+(max(0,t-weights[0]),)+caps[i+1:])),
                          weights[1:]) for i,t in enumerate(caps))
    best=72
    for target in product(range(3),repeat=len(base)):
        t=[h]*3
        for b,w in zip(target,base):
            t[b]=max(0,t[b]-w)
        best=min(best,retire(tuple(sorted(3*t)),deep))
    return best

def obstruction():
    B=(3,4,6,8,9,12,18,24,36,72)
    s=(1,1,0,3,8,3,14,23,20,2)
    require(holes(B,s)==[38],"one-hole witness changed")
    require(direct(72)(B) is None,"false cover of B")
    require(scalar_relaxation(B)==0,"relaxation should cover")
    require(all(scalar_relaxation(erase(B,i))>0 for i in range(len(B))),
            "a deletion passes the relaxed test")
    print("DETECTED loss of the common binary position. Relaxed critical, true minimum holes = 1.")

def least_holes(p,dx,dy,a,b):
    # Profile of the X,Y rectangle at each of the p letters, after the unaries.
    # (counts of X-lines and Y-lines used, holes)
    dp={(0,0):0}
    for _ in range(p):
        nxt={}
        for (i,j),val in dp.items():
            for x in range(min(dx,a-i)+1):
                for y in range(min(dy,b-j)+1):
                    pt=i+x,j+y
                    cost=val+(dx-x)*(dy-y)
                    if pt not in nxt or cost<nxt[pt]:
                        nxt[pt]=cost
        dp=nxt
    return dp[a,b]

def oscillation():
    for d,s,p in ((4,2,3),(4,2,6)):
        a,b=s*p,(d-s)*p
        r=a%d
        H=least_holes(p,d,d,a,b)
        zz=[least_holes(p,d,d,a-1,b),least_holes(p,d,d,a,b-1),
            least_holes(p,d+1,d,a,b),least_holes(p,d,d+1,a,b)]
        require(H==r*(d-r) and ((H==0 and min(zz)>0)==(p==6)),
                "failed the congruence test")
        require((H==0 and min(zz)>0)==(s*p%d==0),
                "wrong criticality")
        print(f"Layer test d={d} s={s} p={p}, holes={H} after one deletion={zz}.")
    require(6%4 != 0 and 2*6%4==0,"missed d divides sp but not p")

def run(families):
    S=(2,3,4,6,12)
    test12=direct(12)
    require(classify(S,test12) is not None, "divisors of 12")
    require(set(families[5])=={S},"the least case")
    require(test12((2,)) is None and all(any(z%2==a for a in range(2)) for z in range(2)),
            "swapped quantifiers did not change truth")
    require(not any(all((z-a)%3 for a in range(3)) for z in range(3)),
            "one escape cannot be shared across all reassignments")
    print("DETECTED choosing residues per point and demanding a uniform escape.")
    require(not legal((2,2)) and all(any(z%2==a for a in (0,1)) for z in (0,1)),
            "duplicates should be illegal")
    require(len(families[5])==1 and factorial(5)!=1,"counting ordered lists")
    print("DETECTED duplicate label and ordered counting (120 vs 1).")
    # Reading only two of the three base-two digits of module 8 changes it to 4.
    require(direct(24)((2,3,6,8,12)) is None and test12(S) is not None,
            "loss of last level was not detected")
    print("DETECTED dropping the last bit of 8.")
    G = set(map(max,families[7]))
    require(35 not in G and all(35<=g for g in G) and 48 in G and min(G)<48,
            "either half of IsLeast should be insufficient")
    print("DETECTED IsLeast missing attainment at 35 or missing optimality at 48.")
    counterexample()
    prefix()
    obstruction()
    oscillation()

if __name__=="__main__":
    run(enumerate_small(False))
