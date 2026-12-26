"""A hand-count regression for the inner charge at size five. No imported search code."""
from itertools import combinations
even=frozenset((2,4,6,12))
def side(rows):
    # Number of visited nodes in a product of the available parity classes.
    prod=nodes=1
    for d in sorted(rows):
        prod*=d//2
        nodes+=prod
    return nodes+13*(len(rows)+2)**2*prod

def meets(rows):
    # Projection to six points. The exterior 3 is present; if the unary
    # 2 is absent we need every one of the three remaining labels.
    return (2 in rows or len(rows)==3)

def at_five():
    central=1+1+2+2*(1+1+3+6+18+72 + 48*13*6**2)
    routed=1+2+31
    for r in range(1,4):
        for P in combinations(sorted(even),r):
            routed+=1+3*(1+1+side(P)+(side(even.difference(P)) if meets(P) else 0))
    vote=1+central+routed
    full=1+2*vote
    single=1+1+(1+2*(1+1+1+3*2**2))+(1+1+3)
    J=12+2+3
    return dict(front=single,center=central,split=routed,full=full,J=J,E=0,T=single+full)
if __name__=="__main__":
    print(at_five())
