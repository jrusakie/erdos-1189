"""Cross-check the exact rule, fixed examples, searches and fresh-deletion oracle."""
from collections import Counter
from math import lcm
import adversarial
import check_slide
from independent import cost, direct, enumerate_small, holes, require
from rule import Transfer, factorization, layer, periods, value

def small_cycles(k,x):
    for n in range(1,2**(k-1)+1):
        U=tuple(i for i in range(2,min(n,x)+1) if n%i==0)
        if cost(n)<k<=len(U) and all(p**(e+1)<=x for p,e in factorization(n)):
            yield n,U

def verify(save=None):
    families=enumerate_small()
    adversarial.run(families)
    for k in range(5):
        require(value(k) is None,"empty class got an extremum")
    for k,fam in families.items():
        stats=Counter()
        m,A,r=value(k,stats)
        require(m==min(map(max,fam)) and A in fam and not holes(A,r),"wrong optimal witness")
        require(not layer(k,m-1),"missed a smaller solution")
        x=3*2**(k-3)
        require(sorted(periods(k,x))==list(small_cycles(k,x)),"wrong cycle sieve")
        full=layer(k,x)
        require(full.keys()==fam.keys(),f"support mismatch for k={k}")
        for S,marks in full.items():
            require(not holes(S,marks),"bad construction")
        print(f"PASS k={k} all {len(full)} supports agree. Minimum {m}. First-gap counts {dict(stats)}")
    # Exercise a concentrated-only success and a complement with more than one digit.
    U=(2,3,4,6,12)
    cases=[((),1),(((2,0),),5),(((3,1),),1),(((2,1),(3,2)),2)]
    for cuts,t in cases:
        test=Transfer(12,U,5)
        ret=test.run(cuts,t)
        require(len(ret)==1 and 31 in ret and not holes(U,test.decode(31, ret[31])),"split tests")
        if t==5:
            require(test.stats['oriented outputs']>0 and not test.stats['split outputs'],"wrong branch")
    check_slide.regress(families,save)
    print("PASS all arithmetic and transfer regressions.")

if __name__=="__main__":
    import sys
    verify(sys.argv[1] if len(sys.argv)>1 else None)
