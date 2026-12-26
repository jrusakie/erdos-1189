"""Independent check of the Hall decomposition on all four small families."""
from collections import Counter
from itertools import combinations
from independent import enumerate_small, holes, require
from check_slide import intrinsic, ranks
from minimax import bottleneck,components,describe,learn,mass,minimax,project

def slice_test(F,j,target,x=96):
    full=set()
    trimmed=set()
    representatives=[]
    count=0
    for trim in (False,True):
        for G,D,A,route in components(F,x,j,trim):
            require(not holes(A,project(G,F[G],route)), "bad projected cover")
            score,T=bottleneck(G,D)
            require(score==max(A) and set(T)<=set(G),"bad bottleneck")
            require(sum(1 for d in D if d<score and any(g%d==0 for g in T))<len(T),
                    "no shortfall immediately below")
            family={B for B in combinations(D,j) if ranks(G,B)}
            require(A in family and family<=target.keys(),"bad cell")
            require(all(all(a<=b for a,b in zip(A,B)) for B in family),"worse coordinate")
            require({d for d in D if d>=score}=={max(B) for B in family},"bad final segment")
            if trim:
                representatives.append(A)
                trimmed.update(family)
            else:
                full.update(family)
                count+=1
    require(all(any(all(a<=b for a,b in zip(A,B)) for A in representatives)
                for B in target),"frontier lost an optimum")
    require(full==target.keys(),"support mismatch")
    r=describe(F,x,j)
    require(set(r['heights'])=={max(B) for B in target} and
            r['first']==min(map(max,target)) and r['last']==max(map(max,target))
            and r['reciprocal']==str(max(map(mass,target))),"output mismatch")
    print(f"k={j} full={len(full)} cells={count} retained={len(trimmed)} "
          f"spectrum={r['heights']} R={r['reciprocal']}")
    return full-trimmed

def run():
    data=enumerate_small(False)
    F={A:data[len(A)][A] for A in intrinsic(8,96,data)}
    for j,fam in data.items():
        missing=slice_test(F,j,fam)
        if j==6:
            require((2,3,6,8,12,24) in missing,"missed invalid support pruning")
    for k,x in ((6,28),(8,36)):
        stats=Counter()
        B=learn(k,x,stats)
        require(B.keys()==intrinsic(k,x,data),"incomplete learned basis")
        require(all(not holes(G,w) for G,w in B.items()),"wrong generator marks")
        print(f"learn({k},{x}) generators={len(B)} transfers={stats['scalar transfers']}"
              f" peak={stats['peak scalar layer']}")
    require(minimax(4) is None and minimax(6)['m']==24,"admissibility or endpoint failure")
    print("Minimax, spectra and simultaneous minima OK")

if __name__=="__main__":
    run()
