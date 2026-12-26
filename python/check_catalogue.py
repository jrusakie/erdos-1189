"""Independent finite tests for the code, including the tail and the pivot filter."""
from itertools import product
from math import lcm
from independent import cost,holes,require,direct,classify
from catalogue import listing,menu,periods,price,large,allowances,decode,pivot

# Smallest nonempty output, with prices compared to a definition using
# direct factor tests and all divisors. No asymptotics used.
data=listing(5)
D12=(2,3,4,6,12)
require(data["count"]==1 and data["spectrum"]==[12] and
        data["reciprocal"]=="4/3","statistics")
A,w=data["catalogue"][0]
require(A==D12 and not holes(A,w),"wrong support or marks")
Ns=[n for n in range(1,33) if cost(n)<5]
divs=lambda n:tuple(d for d in range(1,n+1) if n%d==0)
require(set(periods(5))=={divs(n) for n in Ns},"missing period")
# With M>=6 and K>=6 there is just one description per period.
# The unique large digit for the other choices is 5 on period 5.
base=sum(len(divs(n))**5 for n in Ns)
require((data["volume"],data["M_cut"],data["K"])==(base,6,6),"wrong minimum bill")
for M,K in menu(5):
    raw=words=0
    for N in Ns:
        if M>5 or N!=5:
            r=1+(K<=5)
            raw+=r
            words+=r*len(divs(N))**5
            continue
        # The only optional round consists of one optional entry.
        # None, an empty round, or a digit with multiplicity 0..5.
        for tail in (False,True):
            for entry in ([-2,-1,*range(6)] if K<=5 else [-2]):
                raw+=1
                if entry in (0,5):continue # anchor weight 5 > 4 at t=0, or too many positions
                if entry==-2:
                    words+=2**(5*tail)
                elif entry==-1:
                    words+=2**(4*tail)
                else:
                    words+=2**(entry+1+(4-entry)*tail)
    require(price(5,M,K)==(max(raw,words),raw,words),"price or padding")
print("Prices for all layouts at 5 OK",data["volume"])

# First drop. A specified valid description with an active large digit.
v=(5,0)
prescribed=(5,10,15,20,30,2,3,4,6)
slots=allowances(9,5,3,(((v,4),None),None,None),frozenset())
require(slots==({v},)*5+(set(),)*4,"bad optional entry")
require(all(large(d,5)<=s for d,s in zip(prescribed,slots)),"encoded row missed")
require(not all(large(d,5)<=s for d,s in zip(prescribed[1:]+prescribed[:1],slots)),
        "failed to detect a wrong tail")
require(allowances(9,5,3,(((v,9),None),None,None),frozenset()) is None,"missing anchor")
require(allowances(9,5,3,(None,)*3,frozenset({(101,0)})) is None,"overweight tail")
# The pivot tree finds an early proper output when fresh marks are permitted.
for A in ((),D12, D12+(24,),(2,3,4,6,8),(2,3,6,8,12,24)):
    f=direct(lcm(*A))
    expected=classify(A,f) if A else None
    f.release()
    result=pivot(A)
    require((result is None)==(expected is None),"pivot disagreement")
    if result is not None:require(not holes(A,result),"pivot marks")
slots=((1,2,3),(1,3,6),(1,2,3))
reference={tuple(sorted(w)) for w in product(*slots) if 1 not in w and len(set(w))==3}
require(set(decode(slots))==reference,"equal-slot order")
print("Catalogue and single-tree rejection OK")
