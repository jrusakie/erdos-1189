"""Positive and adversarial checks for the height-35 identities."""
import json
from pathlib import Path
import sys
import folded
from verify_folded import verify


def reject(t,msg):
    try:
        verify(t)
    except ValueError as e:
        if str(e)!=msg:
            raise
        print("DETECTED",msg)
    else:
        raise ValueError("missed "+msg)


def check(p):
    p.write_text(json.dumps(folded.example(),separators=(",",":"))+"\n")
    def fresh():
        return json.loads(p.read_bytes())
    print(verify(fresh()))
    t=fresh()
    dict(t["passes"])["coeff/1/1"][-1]=0
    reject(t,"bad product 1/1")
    t=fresh()
    g=dict(t["passes"])
    t["passes"]=[[n,g["win/3"] if n=="needed/3" else d] for n,d in t["passes"]]
    reject(t,"failed identity needed/3")
    t=fresh()
    M=t["all_masks"][2][-1]
    M[1]=M[0]
    reject(t,"failed identity complete pattern")
    print("PASS folded height 35, all sizes and minimum at nine.")


if __name__=="__main__":
    check(Path(sys.argv[1]))
