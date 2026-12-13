"""A profile-only isolating polynomial for two-point comparability components."""

from itertools import combinations
from math import prod
import sys


def certificate(classes):
    # A strict comparison increases past degree and decreases future degree.
    # This superset of admissible cells depends only on the joint profile.
    cells={(f,e) for d,f in classes for e,g in classes if d<e and f>g}
    if (1,1) not in cells:
        return None
    required={x for x,y in cells if y==1 and x!=1}
    rows=sorted({x for x,y in cells if x!=1}-required)
    for size in range(8-len(required)):
        for choose in combinations(rows,size):
            selected=required|set(choose)
            cols={y for x,y in cells if (x,y)!=(1,1) and x not in selected}
            if 1 not in cols and len(selected)+len(cols)<=7:
                return sorted(selected),sorted(cols)
    return None


def inspect(down):
    for i,d in enumerate(down):
        assert 0<=d<1<<i
        assert all(not (down[j]&~d) for j in range(i) if d&(1<<j))
    n=len(down)
    before=[row.bit_count() for row in down]
    after=[sum((row>>i)&1 for row in down) for i in range(n)]
    classes=set(zip(before,after))
    cert=certificate(classes)
    if cert is None:
        print("No degree-seven row/column certificate for this profile.")
        return
    rows,cols=cert
    def mark(f,d):
        return prod(f-a for a in rows)*prod(d-b for b in cols)
    score=sum(mark(after[i],before[j]) for j in range(n) for i in range(j) if down[j]&(1<<i))
    marked=mark(1,1)
    assert marked and score%marked==0
    isolated=sum(after[i]==before[j]==1 for j in range(n) for i in range(j) if down[j]&(1<<i))
    assert score//marked==isolated
    print(f"{len(classes)} joint colors, rows {rows}, columns {cols}, "
          f"support {2+len(rows)+len(cols)}, isolated two-chains {isolated}.")


if __name__=="__main__":
    # Strict past masks of a connected thirteen-point remainder, plus C2.
    fixed=[0,1,0,0,1,9,4,57,3,68,93,68,2124,0,1<<13]
    inspect([int(v,0) for v in sys.argv[1:]] if len(sys.argv)>1 else fixed)
