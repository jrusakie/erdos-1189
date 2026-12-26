"""Test deletion, ties and the multiplicity in a contraction directly."""
from itertools import product,combinations
from independent import require,holes
from peel import digits,peel

def subsets(L):
    for n in range(len(L)+1):
        yield from combinations(range(len(L)),n)

def win(cols,rows):
    # Independently try one tuple of letters per row. Rows are indexed.
    words = tuple(product(*(range(q) for q in cols)))
    def mask(s):
        return {sum(1<<l for l,w in enumerate(words) if all(w[j]==v[j] for j in s))
                for v in words}
    states={0}
    for s in rows:
        states={u|v for v in mask(s) for u in states}
    return (1<<len(words))-1 in states

D12=(2,3,4,6,12)
for A in (D12,(2,4,6,8,12,24),(2,3,4,6,9,18,36),
          (2,3,4,8,9,18,24,36),(2,3,4,5,6,10,15,20,30)):
    for pick in min,max:
        z=peel(A,pick)
        require(z['tight'] and z['accepted'] and not holes(A,z['residues']),"bad merge or lift")
    for d in A:
        require(not peel(tuple(t for t in A if t!=d))['accepted'],"impossible subfamily")
require(not peel((3,4,6,8,12,24))['accepted'] and
        peel((3,4,6,8,12,24))['tight'],"equality alone is insufficient")
# The high binary digit belongs to rows 4,12. Contract to a *second* {u,v}.
rows = ((0,),(1,),(0,2),(0,1),(0,1,2))
block = {2,4}
for B in subsets(rows):
    out=[rows[i] for i in B if i not in block]
    if block.issubset(B):
        out.append((0,1))
    require(win((2,3,2),[rows[i] for i in B])==win((2,3),out),"partial block error")
require(win((2,3),out) and not win((2,3),set(out)),"duplicate support lost")
print("DETECTED loss of the duplicate trace.")
# Keeping the new row after a partial deletion gives a false cover.
require(not win((2,3,2),rows[:-1]) and win((2,3),out),"fragment error")
print("DETECTED keeping the new row after just one deletion in its block.")
# Outside the tight regime a rectangle with four equal supports is critical.
R=[(0,1)]*4
require(win((2,2),R) and not win((2,2),R[1:]),"non-tight critical family lost")
print("PASS incidences, lifts and all 32 subfamilies of D12.")
